/-
  LeanPcs.Zk.Games.Budget

  The call budget of the real zero-knowledge game, the calls and tree calls of the adversary and
  of the honest prover.
-/

module

public import LeanPcs.Zk.Games.Experiment
public import LeanPcs.Parameters.Budget
public import LeanPcs.Bridge.Verifier
public import LeanVM.Protocol.WithHashBridge
import LeanPcs.ToVCVio.QueryCost
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.OpenPruned
import LeanVM.Protocol.OpenWithHash
import LeanVM.Protocol.Verifier.Cost

/-!
# The call budget

The coupling (`prEvent_realGame_idealGame_le`) asks a bound on the calls and tree calls of
`realZkGame` on every path (`QueryCostAtMost` with `EdgeOp.cost`).

* The moves. An absorption and a squeeze make at most one call, a grind over `fuel` nonces
  `2 fuel + 2`, a hash of `b` bytes `b / rate + 1`, a tree of `2^h` leaves of at most `w` words
  `2^h (8 w / rate + 2)`. The moves and the replay (`queryCostAtMost_runWithHash`) hold over any
  hash `H` and permutation `F` at weights where a hash of `b` bytes weighs at most `b / rate + 1`
  and a call of `F` at most one.
* `Calls` is leanVM's `Costs` with the weights of a run (`Weights`), and `PcsCalls` its form on the
  programs of leanPCS, with a bound on the completion of each opened leaf.
* `queryCostAtMost_zkRunFrom` and `queryCostAtMost_run` give the calls of the run of the honest
  program and of the replay from the weight of the verifier's program (`calls_whirLevels`).
* `queryCostAtMost_realZkGame` adds the adversary's `Q` calls and at most `2^34` calls of
  `zkCommit` and `zkOpen` together at each shape in scope (`budgetOK_of`).
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.RpmVcv OracleComp OracleSpec Common

@[expose] public section

/-! ## The calls of the moves -/

section Moves

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}
  (H : Bytes → OracleComp spec Digest256) (F : KeccakState → OracleComp spec KeccakState)
  (hH : ∀ d, QueryCostAtMost (H d) w (d.length / rate + 1))
  (hF : ∀ x, QueryCostAtMost (F x) w 1)

section Permutation

include hF

theorem queryCostAtMost_absorb (sp : Sponge) (x : E) (tag : ℕ) :
    QueryCostAtMost (Compile.absorb F sp x tag) w 1 := by
  unfold Compile.absorb duplex
  split
  · exact ((hF _).bind fun _ ↦ isWeightBound_pure _ _ 0).bind fun _ ↦ isWeightBound_pure _ _ 0
  · exact isWeightBound_pure _ _ _

theorem queryCostAtMost_squeeze (sp : Sponge) : QueryCostAtMost (squeeze F sp) w 1 := by
  unfold squeeze duplex
  split
  · exact isWeightBound_pure _ _ _
  · exact ((hF _).bind fun _ ↦ isWeightBound_pure _ _ 0).bind fun _ ↦ isWeightBound_pure _ _ 0

theorem queryCostAtMost_absorbNonce (sp : Sponge) (n : E) :
    QueryCostAtMost (absorbNonce F sp n) w 2 :=
  (queryCostAtMost_absorb F hF _ _ _).bind fun _ ↦
    ((hF _).bind fun _ ↦ isWeightBound_pure _ _ 0).bind fun _ ↦ isWeightBound_pure _ _ 0

theorem queryCostAtMost_findNonceM (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    QueryCostAtMost (findNonceM F bits sp fuel) w (2 * fuel) := by
  unfold findNonceM
  generalize 0 = n
  induction fuel generalizing n with
  | zero => exact isWeightBound_pure _ _ _
  | succ count ih =>
    simp only [searchM]
    refine ((queryCostAtMost_absorbNonce F hF sp _).bind (b := 2 * count) fun _ ↦ ?_).mono
      (by omega)
    split
    · exact isWeightBound_pure _ _ _
    · exact ih _

theorem queryCostAtMost_absorbWith :
    ∀ (n : ℕ) (s : KeccakState) (d : List UInt8), QueryCostAtMost (absorbWith F n s d) w (n + 1)
  | 0, _, _ => hF _
  | n + 1, _, _ => ((hF _).bind fun _ ↦ queryCostAtMost_absorbWith n _ _).mono (by omega)

theorem queryCostAtMost_keccak256With (d : List UInt8) :
    QueryCostAtMost (KeccakHash.keccak256With F d) w (d.length / rate + 1) :=
  (queryCostAtMost_absorbWith F hF _ _ _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ 0

end Permutation

include hH in
theorem queryCostAtMost_levelsWithHash :
    ∀ (k : ℕ) (level : Array Digest256), QueryCostAtMost (levelsWithHash H k level) w (2 ^ k)
  | 0, _ => isWeightBound_pure _ _ _
  | k + 1, level => by
    have hp : QueryCostAtMost (parentsWithHash H level (2 ^ k)) w (2 ^ k * 1) := by
      unfold parentsWithHash
      rw [Array.mapM_eq_mapM_toList, Array.toList_range]
      have := mapM_cost (w := w) (fun j : ℕ ↦ H (digestBytes (level.getD (2 * j) default) ++
        digestBytes (level.getD (2 * j + 1) default))) 1 (fun _ ↦ (hH _).mono
          (by simp [digestBytes_length, rate])) (List.range (2 ^ k))
      rw [List.length_range] at this
      exact isWeightBound_map _ this
    exact ((hp.bind fun up ↦ (queryCostAtMost_levelsWithHash k up).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono (by rw [pow_succ]; omega))

end Moves

private theorem queryCostAtMost_zkCall (x : KeccakState) :
    QueryCostAtMost (zkCall x) EdgeOp.cost 1 :=
  isWeightBound_query _ _

/-- **A tree of `2^h` leaves of at most `w` words** makes at most `8 w / rate + 1` tree calls for
a leaf and one call for a parent. -/
theorem queryCostAtMost_reservedTree (h w : ℕ) (word : Word) (hw : ∀ i, (word i).length ≤ w) :
    QueryCostAtMost (reservedTree h word) EdgeOp.cost (2 ^ h * (8 * w / rate + 2)) := by
  have hstep : ∀ x l, QueryCostAtMost ((reserveLogged x).run l) EdgeOp.cost 1 := fun x l ↦ by
    simp only [reserveLogged, StateT.run_bind, StateT.run_modify, StateT.run_pure]
    exact ((isWeightBound_query _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).bind fun _ ↦
      isWeightBound_pure _ _ 0
  have habsorb : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8) l,
      QueryCostAtMost ((absorbWith reserveLogged n s d).run l) EdgeOp.cost (n + 1) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ ↦ hstep _ _
    | succ n ih =>
      intro _ _ l
      simp only [absorbWith, StateT.run_bind]
      exact ((hstep _ l).bind fun z ↦ ih _ _ z.2).mono (by omega)
  have hleaf : ∀ i, QueryCostAtMost
      ((KeccakHash.keccak256With reserveLogged ((word i).flatMap K.toBytes)).run [])
      EdgeOp.cost (8 * w / rate + 1) := fun i ↦ by
    simp only [KeccakHash.keccak256With, StateT.run_bind, StateT.run_pure]
    refine ((habsorb _ _ _ _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ 0).mono ?_
    rw [length_flatMap_toBytes]
    have := Nat.div_le_div_right (c := rate) (Nat.mul_le_mul_left 8 (hw i))
    omega
  unfold reservedTree
  have hl := mapM_cost _ _ hleaf (List.range (2 ^ h))
  rw [List.length_range] at hl
  simp only [levelsM_eq_withHash]
  exact ((hl.bind fun _ ↦ (queryCostAtMost_levelsWithHash _
    (queryCostAtMost_keccak256With _ queryCostAtMost_zkCall) h _).bind
    fun _ ↦ isWeightBound_pure _ _ 0).mono (by rw [Nat.mul_add, Nat.mul_add]; omega))

/-! ## The weight of a program -/

section Calls

variable {α β : Type} (w : Weights) (height width : ℕ)

/-- **The weight of a program** (leanVM's `VerifierProgram.Costs` with the weights `w`). With
`Calls w height width p n Q` every commitment of `p` has height at most `height` and rows of at
most `width` words, every run of `p` weighs at most `n`, and every value that `p` returns
satisfies `Q`. -/
def Calls : VerifierProgram α → ℕ → (α → Prop) → Prop
  | .ret a, _, Q => Q a
  | .fail, _, _ => True
  | .read k, n, Q => 1 ≤ n ∧ ∀ x, Calls (k x) (n - 1) Q
  | .sample k, n, Q => 1 ≤ n ∧ ∀ c, Calls (k c) (n - 1) Q
  | .grind _ k, n, Q => w.grind ≤ n ∧ Calls k (n - w.grind) Q
  | .commit h v r k, n, Q =>
    h ≤ height ∧ v ≤ width ∧ r ≤ width ∧ w.commit h ≤ n ∧ Calls k (n - w.commit h) Q
  | .query _ ps k, n, Q =>
    w.query * ps.length ≤ n ∧ ∀ rows, Calls (k rows) (n - w.query * ps.length) Q

variable {w height width}

namespace Calls

private theorem mono {p : VerifierProgram α} {n m : ℕ} {Q R : α → Prop}
    (h : Calls w height width p n Q) (hnm : n ≤ m) (hQR : ∀ a, Q a → R a) :
    Calls w height width p m R := by
  induction p generalizing n m with
  | ret a => exact hQR a h
  | fail => trivial
  | read k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | sample k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | grind b k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | commit ht v r k ih =>
    exact ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2.1; omega, ih h.2.2.2.2 (by omega)⟩
  | query i ps k ih => exact ⟨by have := h.1; omega, fun r ↦ ih r (h.2 r) (by omega)⟩

/-- **Sequencing.** The weights add, the continuation charged only at the values that the first
part returns. -/
theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} {n m : ℕ} {Q : α → Prop}
    {R : β → Prop} (hp : Calls w height width p n Q)
    (hf : ∀ a, Q a → Calls w height width (f a) m R) :
    Calls w height width (p.bind f) (n + m) R := by
  induction p generalizing n with
  | ret a => exact (hf a hp).mono (by omega) fun _ h ↦ h
  | fail => trivial
  | read k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 1 + m = n + m - 1 by have := hp.1; omega] at this
  | sample k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 1 + m = n + m - 1 by have := hp.1; omega] at this
  | grind b k ih =>
    refine ⟨by have := hp.1; omega, ?_⟩
    have := ih hp.2
    rwa [show n - w.grind + m = n + m - w.grind by have := hp.1; omega] at this
  | commit ht v r k ih =>
    refine ⟨hp.1, hp.2.1, hp.2.2.1, by have := hp.2.2.2.1; omega, ?_⟩
    have := ih hp.2.2.2.2
    rwa [show n - w.commit ht + m = n + m - w.commit ht by have := hp.2.2.2.1; omega] at this
  | query i ps k ih =>
    refine ⟨by have := hp.1; omega, fun r ↦ ?_⟩
    have := ih r (hp.2 r)
    rwa [show n - w.query * ps.length + m = n + m - w.query * ps.length by
      have := hp.1; omega] at this

/-- Sequencing against a fixed budget. The first part spends `a` of `n`, the continuation the
rest. -/
private theorem seq {p : VerifierProgram α} {f : α → VerifierProgram β} {a n : ℕ} {Q : α → Prop}
    {R : β → Prop} (hp : Calls w height width p a Q)
    (hf : ∀ x, Q x → Calls w height width (f x) (n - a) R) (ha : a ≤ n) :
    Calls w height width (p >>= f) n R :=
  (bind hp hf).mono (by omega) fun _ h ↦ h

theorem readE : Calls w height width VerifierProgram.readScalar 1 fun _ ↦ True :=
  ⟨le_rfl, fun _ ↦ trivial⟩

theorem sampleE : Calls w height width VerifierProgram.sampleChallenge 1 fun _ ↦ True :=
  ⟨le_rfl, fun _ ↦ trivial⟩

private theorem readN : ∀ n, Calls w height width (VerifierProgram.readScalars n) n fun _ ↦ True
  | 0 => trivial
  | n + 1 => seq readE (fun _ _ ↦ seq (readN n) (fun _ _ ↦ trivial) (by omega)) (by omega)

private theorem sampleN :
    ∀ n, Calls w height width (VerifierProgram.sampleChallenges n) n fun _ ↦ True
  | 0 => trivial
  | n + 1 => seq sampleE (fun _ _ ↦ seq (sampleN n) (fun _ _ ↦ trivial) (by omega)) (by omega)

private theorem grindP (bits : ℕ) :
    Calls w height width (VerifierProgram.grindProofOfWork bits) w.grind fun _ ↦ True := by
  rw [grindProofOfWork_eq]
  split
  · trivial
  · exact ⟨le_rfl, trivial⟩

private theorem require (c : Prop) [Decidable c] {n : ℕ} :
    Calls w height width (VerifierProgram.require c) n fun _ ↦ True := by
  unfold VerifierProgram.require
  split <;> trivial

/-- A plain sumcheck of three coefficients weighs three a round, two reads and a sample. -/
private theorem sumcheck3 : ∀ (k : ℕ) (claim : E),
    Calls w height width (sumcheck claim 3 (List.replicate k none)) (3 * k) fun _ ↦ True
  | 0, _ => trivial
  | k + 1, claim => by
    have hround : ∀ c : E, Calls w height width (sumcheckRoundPoly 3 c none) 2 fun _ ↦ True :=
      fun c ↦ seq readE (fun _ _ ↦ seq (readN _) (fun _ _ ↦ trivial) (by omega)) (by omega)
    exact seq (hround claim) (fun _ _ ↦ seq sampleE (fun _ _ ↦
      seq (sumcheck3 k _) (fun _ _ ↦ trivial) (by omega)) (by omega)) (by omega)

/-- The query sampling weighs at most one a round of its fuel. -/
private theorem sampleQueriesAux (depth : ℕ) : ∀ (fuel remaining : ℕ),
    Calls w height width (sampleQueriesAux depth fuel remaining) fuel
      fun qs ↦ qs.length ≤ remaining
  | 0, _ => Nat.zero_le _
  | fuel + 1, remaining => by
    unfold LeanVM.Protocol.Verifier.sampleQueriesAux
    split
    · exact Nat.zero_le _
    · refine seq sampleE (fun _ _ ↦ seq (sampleQueriesAux depth fuel _) (fun qs hqs ↦ ?_)
        (by omega)) (by omega)
      show (List.map _ (List.range (min (192 / depth) remaining)) ++ qs).length ≤ remaining
      simp only [List.length_append, List.length_map, List.length_range]
      omega

end Calls

end Calls

/-! ## The weight of a program of leanPCS -/

section PcsCalls

variable {α β : Type} (w : Weights) (height width : ℕ)

/-- **The weight of a program of leanPCS**, `Calls` with the completions of the openings. Every
completion maps a leaf of at most `width` words to at most `width + 3` words. -/
def PcsCalls : PcsProgram α → ℕ → (α → Prop) → Prop
  | .ret a, _, Q => Q a
  | .fail, _, _ => True
  | .read k, n, Q => 1 ≤ n ∧ ∀ x, PcsCalls (k x) (n - 1) Q
  | .sample k, n, Q => 1 ≤ n ∧ ∀ c, PcsCalls (k c) (n - 1) Q
  | .grind _ k, n, Q => w.grind ≤ n ∧ PcsCalls k (n - w.grind) Q
  | .commit h v r k, n, Q =>
    h ≤ height ∧ v ≤ width ∧ r ≤ width ∧ w.commit h ≤ n ∧ PcsCalls k (n - w.commit h) Q
  | .query _ ps c k, n, Q =>
    (∀ q leaf, leaf.length ≤ width → (c q leaf).length ≤ width + 3) ∧
      w.query * ps.length ≤ n ∧ ∀ rows, PcsCalls (k rows) (n - w.query * ps.length) Q

variable {w height width}

namespace PcsCalls

private theorem mono {p : PcsProgram α} {n m : ℕ} {Q R : α → Prop}
    (h : PcsCalls w height width p n Q) (hnm : n ≤ m) (hQR : ∀ a, Q a → R a) :
    PcsCalls w height width p m R := by
  induction p generalizing n m with
  | ret a => exact hQR a h
  | fail => trivial
  | read k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | sample k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | grind b k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | commit ht v r k ih =>
    exact ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2.1; omega, ih h.2.2.2.2 (by omega)⟩
  | query i ps c k ih =>
    exact ⟨h.1, by have := h.2.1; omega, fun r ↦ ih r (h.2.2 r) (by omega)⟩

/-- **Sequencing against a fixed budget.** The first part spends `a` of `n`, the continuation the
rest, charged only at the values that the first part returns. -/
theorem seq {p : PcsProgram α} {f : α → PcsProgram β} {a n : ℕ} {Q : α → Prop}
    {R : β → Prop} (hp : PcsCalls w height width p a Q)
    (hf : ∀ x, Q x → PcsCalls w height width (f x) (n - a) R) (ha : a ≤ n) :
    PcsCalls w height width (p >>= f) n R := by
  show PcsCalls w height width (p.bind f) n R
  induction p generalizing a n with
  | ret x => exact (hf x hp).mono (by omega) fun _ h ↦ h
  | fail => trivial
  | read k ih =>
    exact ⟨by have := hp.1; omega, fun x ↦ ih x (hp.2 x)
      (fun y hy ↦ (hf y hy).mono (by have := hp.1; omega) fun _ h ↦ h) (by have := hp.1; omega)⟩
  | sample k ih =>
    exact ⟨by have := hp.1; omega, fun x ↦ ih x (hp.2 x)
      (fun y hy ↦ (hf y hy).mono (by have := hp.1; omega) fun _ h ↦ h) (by have := hp.1; omega)⟩
  | grind b k ih =>
    exact ⟨by have := hp.1; omega, ih hp.2
      (fun y hy ↦ (hf y hy).mono (by have := hp.1; omega) fun _ h ↦ h) (by have := hp.1; omega)⟩
  | commit ht v r k ih =>
    exact ⟨hp.1, hp.2.1, hp.2.2.1, by have := hp.2.2.2.1; omega, ih hp.2.2.2.2
      (fun y hy ↦ (hf y hy).mono (by have := hp.2.2.2.1; omega) fun _ h ↦ h)
      (by have := hp.2.2.2.1; omega)⟩
  | query i ps c k ih =>
    exact ⟨hp.1, by have := hp.2.1; omega, fun r ↦ ih r (hp.2.2 r)
      (fun y hy ↦ (hf y hy).mono (by have := hp.2.1; omega) fun _ h ↦ h) (by have := hp.2.1; omega)⟩

/-- A stock program weighs as much lifted: its openings complete nothing. -/
theorem lift {p : VerifierProgram α} {n : ℕ} {Q : α → Prop}
    (h : Calls w height width p n Q) : PcsCalls w height width (PcsProgram.lift p) n Q := by
  induction p generalizing n with
  | ret a => exact h
  | fail => trivial
  | read k ih => exact ⟨h.1, fun x ↦ ih x (h.2 x)⟩
  | sample k ih => exact ⟨h.1, fun x ↦ ih x (h.2 x)⟩
  | grind b k ih => exact ⟨h.1, ih h.2⟩
  | commit ht v r k ih => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
  | query i ps k ih => exact ⟨fun _ _ hl ↦ Nat.le_add_right_of_le hl, h.1, fun r ↦ ih r (h.2 r)⟩

end PcsCalls

private theorem calls_rounds (level : Level) (claimOf : E → Model.Claim) :
    PcsCalls w height width (Model.rounds level claimOf) (2 + 3 * level.fold) fun _ ↦ True :=
  PcsCalls.seq (PcsCalls.lift Calls.readE) (fun _ _ ↦ PcsCalls.seq (PcsCalls.lift Calls.sampleE)
    (fun _ _ ↦ PcsCalls.seq (PcsCalls.lift (Calls.sumcheck3 _ _)) (fun _ _ ↦ trivial)
      (by omega)) (by omega)) (by omega)

/-- **The levels weigh at most `levelsCalls`** if their commitments fit
`levelsFit height width`. -/
theorem calls_whirLevels :
    ∀ (index : ℕ) (levels : List Level) (claimOf : E → Model.Claim),
    levelsFit height width levels = true →
      PcsCalls w height width (Model.whirLevels index levels claimOf)
        (levelsCalls w levels) fun _ ↦ True
  | _, [], _, _ => by unfold Model.whirLevels; trivial
  | index, [level], claimOf, _ => by
    unfold Model.whirLevels
    simp only [levelsCalls]
    refine PcsCalls.seq (calls_rounds level claimOf) (fun folded _ ↦ ?_) (by omega)
    refine PcsCalls.seq (a := 2 + level.laneLen + w.grind + level.queries +
      w.query * level.queries + 3 * level.mainVars) (Q := fun _ ↦ True) ?_ (fun _ _ ↦ trivial)
      (by omega)
    unfold LeanPcs.Model.baseCase
    refine PcsCalls.seq (PcsCalls.lift Calls.readE) (fun _ _ ↦ PcsCalls.seq
      (PcsCalls.lift Calls.sampleE) (fun _ _ ↦ PcsCalls.seq (PcsCalls.lift (Calls.readN _))
      (fun _ _ ↦ PcsCalls.seq (PcsCalls.lift (Calls.grindP _)) (fun _ _ ↦ PcsCalls.seq
      (PcsCalls.lift (Calls.sampleQueriesAux _ _ _)) (fun queries hq ↦ ?_) (by omega))
      (by omega)) (by omega)) (by omega)) (by omega)
    have := Nat.mul_le_mul_left w.query hq
    refine PcsCalls.seq (PcsCalls.lift (Calls.sumcheck3 _ _)) (fun r _ ↦ ?_) (by omega)
    obtain ⟨r, claim⟩ := r
    refine PcsCalls.seq (a := 0) (PcsCalls.lift (Calls.require _)) (fun _ _ ↦ ?_) (by omega)
    exact PcsCalls.seq (Q := fun _ ↦ True) ⟨fun _ leaf hl ↦ by simp; omega, le_rfl,
      fun _ ↦ trivial⟩ (fun _ _ ↦ trivial) (by omega)
  | index, level :: next :: rest, claimOf, hfit => by
    simp only [levelsFit, Bool.and_eq_true, decide_eq_true_eq] at hfit
    unfold Model.whirLevels
    simp only [levelsCalls]
    refine PcsCalls.seq (calls_rounds level claimOf) (fun folded _ ↦ ?_) (by omega)
    refine PcsCalls.seq (a := w.commit next.logDomain + level.logDomain + level.padLen + 1 +
      w.grind + level.queries + 1 + w.query * level.queries) (Q := fun _ ↦ True) ?_
      (fun _ _ ↦ PcsCalls.seq (calls_whirLevels (index + 1) (next :: rest) _
        hfit.2) (fun _ _ ↦ trivial) (by omega)) (by omega)
    unfold LeanPcs.Model.codeSwitch
    refine PcsCalls.seq (Q := fun _ ↦ True) (PcsCalls.lift ⟨hfit.1.2.1, hfit.1.2.2, hfit.1.2.2,
      le_rfl, trivial⟩) (fun _ _ ↦ PcsCalls.seq (PcsCalls.lift ((Calls.sampleN _).mono
      (log2Ceil_le hfit.1.1) fun _ h ↦ h)) (fun _ _ ↦
      PcsCalls.seq (PcsCalls.lift (Calls.sampleN _)) (fun _ _ ↦ PcsCalls.seq
      (PcsCalls.lift Calls.readE) (fun _ _ ↦ PcsCalls.seq (PcsCalls.lift (Calls.grindP _))
      (fun _ _ ↦ PcsCalls.seq (PcsCalls.lift (Calls.sampleQueriesAux _ _ _)) (fun queries hq ↦ ?_)
      (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    have := Nat.mul_le_mul_left w.query hq
    refine PcsCalls.seq (PcsCalls.lift Calls.sampleE) (fun _ _ ↦ PcsCalls.seq (Q := fun _ ↦ True)
      ⟨fun q leaf hl ↦ ?_, le_rfl, fun _ ↦ trivial⟩ (fun _ _ ↦ trivial) (by omega)) (by omega)
    simpa using Nat.le_add_right_of_le hl

end PcsCalls

/-! ## The rows of the honest program -/

section Words

variable {α β : Type} (width : ℕ)

/-- **Every commitment of a prover's program has rows of at most `width` words**, on every path. -/
def WordsLE : Script α → Prop
  | .ret _ => True
  | .send _ k => WordsLE k
  | .sample k => ∀ c, WordsLE (k c)
  | .grind k => WordsLE k
  | .commit word k => (∀ v, (word v).length ≤ width) ∧ WordsLE k
  | .query k => ∀ rows, WordsLE (k rows)

variable {width}

private theorem WordsLE.bind {f : α → Script β} (hf : ∀ a, WordsLE width (f a)) :
    ∀ {S : Script α}, WordsLE width S → WordsLE width (S.bind f)
  | .ret a, _ => hf a
  | .send _ k, hS => WordsLE.bind hf (S := k) hS
  | .sample _, hS => fun c ↦ WordsLE.bind hf (hS c)
  | .grind k, hS => WordsLE.bind hf (S := k) hS
  | .commit _ k, hS => ⟨hS.1, WordsLE.bind hf (S := k) hS.2⟩
  | .query _, hS => fun rows ↦ WordsLE.bind hf (hS rows)

private theorem wordsLE_sendList : ∀ xs : List E, WordsLE width (Script.sendList xs)
  | [] => trivial
  | _ :: xs => wordsLE_sendList xs

private theorem wordsLE_sampleN : ∀ n, WordsLE width (Script.sampleN n)
  | 0 => trivial
  | n + 1 => WordsLE.bind (fun _ ↦ WordsLE.bind (fun _ ↦ by trivial) (wordsLE_sampleN n))
    fun _ ↦ by trivial

private theorem wordsLE_grindBits (bits : ℕ) : WordsLE width (Script.grindBits bits) := by
  unfold Script.grindBits
  split <;> trivial

private theorem wordsLE_follow [Inhabited α] :
    ∀ P : VerifierProgram α, WordsLE width (Script.follow P)
  | .ret _ => trivial
  | .fail => trivial
  | .read _ => trivial
  | .sample k => fun c ↦ wordsLE_follow (k c)
  | .grind _ k => wordsLE_follow k
  | .commit _ _ _ _ => trivial
  | .query _ _ _ => trivial

private theorem wordsLE_sumcheckBy {σ : Type} (round : σ → List E) (fold : σ → E → σ) :
    ∀ (modes : List (Option E)) (st : σ), WordsLE width (sumcheckBy round fold modes st)
  | [], _ => trivial
  | _ :: modes, st => by
    unfold sumcheckBy
    refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_sendList _)
    exact WordsLE.bind (fun _ ↦ WordsLE.bind (fun _ ↦ by trivial)
      (wordsLE_sumcheckBy round fold modes _)) fun _ ↦ by trivial

private theorem wordsLE_foldRoundsA (k : ℕ) (W M : Array E) :
    WordsLE width (foldRoundsA k W M) :=
  WordsLE.bind (fun _ ↦ by trivial) (wordsLE_sumcheckBy _ _ _ _)

private theorem wordsLE_rounds (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) :
    WordsLE width (Prover.sumcheckRounds level lanes weightsOf) := by
  unfold Prover.sumcheckRounds
  refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_sendList [_])
  exact WordsLE.bind (fun _ ↦ wordsLE_foldRoundsA _ _ _) fun _ ↦ by trivial

private theorem wordsLE_baseCase (level : Level) (folded : Array E × Array E) (g : List E) :
    WordsLE width (Prover.baseCase level folded g) := by
  unfold Prover.baseCase
  refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_sendList [_])
  refine WordsLE.bind (fun _ ↦ ?_) fun _ ↦ by trivial
  refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_sendList _)
  refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_grindBits _)
  refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_follow _)
  refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_foldRoundsA _ _ _)
  exact WordsLE.bind (fun _ ↦ by trivial) fun _ ↦ by trivial

/-- **The honest levels commit rows of at most `width` words** when `3 (2^k + 1) ≤ width` for each
level after the first, `k` its fold. -/
theorem wordsLE_whirLevels : ∀ (levels : List Level)
    (coins : List SwitchRandomness) (lanes : List (List E)) (g : List E)
    (weightsOf : E → List (List E)),
    (∀ level ∈ levels.tail, 3 * (2 ^ level.fold + 1) ≤ width) →
      WordsLE width (Model.Prover.whirLevels levels coins lanes g weightsOf)
  | [], _, _, _, _, _ => by unfold Model.Prover.whirLevels; trivial
  | [_], _, _, _, _, _ => by
    unfold Model.Prover.whirLevels
    exact WordsLE.bind (fun _ ↦ wordsLE_baseCase _ _ _) (wordsLE_rounds _ _ _)
  | level :: next :: more, r :: coins, lanes, _, weightsOf, hw => by
    unfold Model.Prover.whirLevels
    refine WordsLE.bind (fun folded ↦ ?_) (wordsLE_rounds _ _ _)
    refine WordsLE.bind (fun _ ↦ wordsLE_whirLevels (next :: more) coins _ _ _
      fun l hl ↦ hw l (List.mem_cons_of_mem _ hl)) ?_
    unfold Model.Prover.codeSwitch
    refine WordsLE.bind (fun _ ↦ ?_) ⟨fun v ↦ ?_, trivial⟩
    · refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_sampleN _)
      refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_sampleN _)
      refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_sendList [_])
      refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_grindBits _)
      refine WordsLE.bind (fun _ ↦ ?_) (wordsLE_follow _)
      refine WordsLE.bind (fun _ ↦ ?_) fun _ ↦ by trivial
      exact WordsLE.bind (fun _ ↦ by trivial) fun _ ↦ by trivial
    have := hw next List.mem_cons_self
    simp only [Model.Prover.levelWord, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_map, List.length_append,
      Model.Prover.levelLanes, List.length_range]
    split <;> simp <;> omega
  | _ :: _ :: _, [], _, _, _, _ => by unfold Model.Prover.whirLevels; trivial

/-- **The honest program of an opening commits rows of at most `width` words.** -/
theorem wordsLE_proveWhir (levels : List Level) (lanes : List (List K))
    (claims : List (List E × E)) (coins : List SwitchRandomness)
    (hw : ∀ level ∈ levels.tail, 3 * (2 ^ level.fold + 1) ≤ width) :
    WordsLE width (Model.Prover.proveWhir levels lanes claims coins) := by
  unfold Model.Prover.proveWhir
  split
  · trivial
  · exact wordsLE_whirLevels _ _ _ _ _ hw

end Words

/-! ## The calls of the run and of the replay -/

private theorem queryCostAtMost_forM {γ : Type} (f : γ → ZkComp Unit)
    (hf : ∀ a, QueryCostAtMost (f a) EdgeOp.cost 0) :
    ∀ l : List γ, QueryCostAtMost (l.forM f) EdgeOp.cost 0
  | [] => isWeightBound_pure _ _ _
  | a :: l => (hf a).bind (b := 0) fun _ ↦ queryCostAtMost_forM f hf l

/-- The installations cost nothing. -/
private theorem queryCostAtMost_zkInstall (h : ℕ) (edges : List (List (KeccakState × KeccakState)))
    (positions : List ℕ) : QueryCostAtMost (zkInstall h edges positions) EdgeOp.cost 0 :=
  queryCostAtMost_forM _ (fun _ ↦ queryCostAtMost_forM _ (fun _ ↦
    isWeightBound_map _ (isWeightBound_query _ _)) _) _

theorem wordsLE_after {β : Type} {W : ℕ} {S : Option (Script β)}
    (hS : ∀ s ∈ S, WordsLE W s) :
    (∀ s ∈ Script.afterSend S, WordsLE W s) ∧ (∀ c, ∀ s ∈ Script.afterSample c S, WordsLE W s) ∧
      (∀ s ∈ Script.afterGrind S, WordsLE W s) ∧ (∀ s ∈ Script.afterCommit S, WordsLE W s) ∧
      (∀ rows, ∀ s ∈ Script.afterQuery rows S, WordsLE W s) ∧
      ∀ v, (Script.wordOf S v).length ≤ W := by
  rcases S with _ | (_ | _ | _ | _ | _ | _) <;>
    simp_all [Script.afterSend, Script.afterSample, Script.afterGrind, Script.afterCommit,
      Script.afterQuery, Script.wordOf, WordsLE]

/-- **The calls of the run of the honest program** (`zkRunFrom`) are at most the program's weight at
`runWeights`, against a prover's program whose commitments have rows of at most `W` words. -/
theorem queryCostAtMost_zkRunFrom (stop : List E → Bool) (fuel height width W : ℕ) {α β : Type} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (n : ℕ) (Q : α → Prop),
      PcsCalls (runWeights fuel W) height width P n Q → (∀ s ∈ S, WordsLE W s) →
      QueryCostAtMost (zkRunFrom stop fuel P S sp samples cs) EdgeOp.cost n
  | .ret _, _, _, _, _, _, _, _, _ => isWeightBound_pure _ _ _
  | .fail, _, _, _, _, _, _, _, _ => isWeightBound_pure _ _ _
  | .read k, S, sp, samples, cs, n, Q, hp, hS =>
    ((queryCostAtMost_absorb _ queryCostAtMost_zkCall _ _ _).bind fun _ ↦
      (queryCostAtMost_zkRunFrom stop fuel height width W _ _ _ _ _ _ Q (hp.2 _)
        (wordsLE_after hS).1).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono
      (by have := hp.1; omega)
  | .sample k, S, sp, samples, cs, n, Q, hp, hS => by
    refine ((queryCostAtMost_squeeze _ queryCostAtMost_zkCall _).bind (b := n - 1) fun r ↦ ?_).mono
      (by have := hp.1; omega)
    split
    · exact isWeightBound_pure _ _ _
    · exact queryCostAtMost_zkRunFrom stop fuel height width W _ _ _ _ _ _ Q (hp.2 _)
        ((wordsLE_after hS).2.1 _)
  | .grind bits k, S, sp, samples, cs, n, Q, hp, hS => by
    have h1 := hp.1
    simp only [runWeights] at h1
    refine ((queryCostAtMost_findNonceM _ queryCostAtMost_zkCall _ _ _).bind
      (b := 2 + (n - (2 * fuel + 2))) fun o ↦ ?_).mono (by omega)
    rcases o with _ | m
    · exact isWeightBound_pure _ _ _
    · exact (queryCostAtMost_absorbNonce _ queryCostAtMost_zkCall _ _).bind fun _ ↦
        (queryCostAtMost_zkRunFrom stop fuel height width W _ _ _ _ _ _ Q hp.2
          (wordsLE_after hS).2.2.1).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _
  | .commit ht _ row k, S, sp, samples, cs, n, Q, hp, hS => by
    have h1 := hp.2.2.2.1
    simp only [runWeights] at h1
    exact ((queryCostAtMost_reservedTree ht W _ (wordsLE_after hS).2.2.2.2.2).bind fun _ ↦
      (queryCostAtMost_absorb _ queryCostAtMost_zkCall _ _ _).bind fun _ ↦
      (queryCostAtMost_absorb _ queryCostAtMost_zkCall _ _ _).bind fun _ ↦
      (queryCostAtMost_zkRunFrom stop fuel height width W _ _ _ _ _ _ Q hp.2.2.2.2
        (wordsLE_after hS).2.2.2.1).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono
      (by simp only [runWeights]; omega)
  | .query i ps c k, S, sp, samples, cs, n, Q, hp, hS => by
    simp only [zkRunFrom]
    split
    · exact isWeightBound_pure _ _ _
    · refine ((queryCostAtMost_zkInstall _ _ _).bind fun _ ↦ (queryCostAtMost_zkRunFrom stop fuel
        height width W _ _ _ _ _ _ Q (hp.2.2 _) ((wordsLE_after hS).2.2.2.2.1 _)).bind (b := 0)
          fun _ ↦ isWeightBound_pure _ _ _).mono ?_
      simp [runWeights]

section Hash

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}
  (H : Bytes → OracleComp spec Digest256) (F : KeccakState → OracleComp spec KeccakState)
  (hH : ∀ d, QueryCostAtMost (H d) w (d.length / rate + 1))
  (hF : ∀ x, QueryCostAtMost (F x) w 1)

include hH

omit hH in
/-- A list mapped by computations of at most `b` calls each, then a continuation of `n` calls on
every list of its length. -/
theorem queryCostAtMost_mapM_bind {γ δ ε : Type} (f : γ → OracleComp spec δ) (b n : ℕ) :
    ∀ (l : List γ) (k : List δ → OracleComp spec ε), (∀ x ∈ l, QueryCostAtMost (f x) w b) →
      (∀ ds : List δ, ds.length = l.length → QueryCostAtMost (k ds) w n) →
      QueryCostAtMost (l.mapM f >>= k) w (l.length * b + n)
  | [], k, _, hk => by simpa using hk [] rfl
  | a :: l, k, hf, hk => by
    simp only [List.mapM_cons, bind_assoc, pure_bind, List.length_cons]
    exact ((hf a List.mem_cons_self).bind fun d ↦ queryCostAtMost_mapM_bind f b n l _
      (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)) fun ds hds ↦
        hk (d :: ds) (by simp [hds])).mono (by rw [Nat.succ_mul]; omega)

/-- **The climb of a Merkle path** of `height` levels from at most `N` nodes hashes at most
`height N` pairs of digests, one call each. -/
theorem queryCostAtMost_climbLevelsWithHash (N : ℕ) :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes), nodes.length ≤ N →
      QueryCostAtMost (climbLevelsWithHash H height nodes bytes) w (height * N)
  | 0, _, _, _ => isWeightBound_pure _ _ _
  | height + 1, nodes, bytes, hN => by
    rw [climbLevelsWithHash]
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · exact isWeightBound_pure _ _ _
    · have hlen := (pairUp_prefix nodes bytes hpu).1
      dsimp only
      refine (queryCostAtMost_mapM_bind _ 1 (height * N + 0) pairs _ (fun ⟨_, _, _⟩ _ ↦
        ((hH _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono
          (by simp [digestBytes_length, rate]))
        fun up hup ↦ (queryCostAtMost_climbLevelsWithHash N height up b0 (by omega)).bind
          (b := 0) fun r ↦ ?_).mono ?_
      · split <;> exact isWeightBound_pure _ _ _
      · rw [Nat.add_mul, Nat.one_mul]
        omega

/-- **An opening** of a tree of height `height` whose completed leaves have at most `W` words makes
at most `8 W / rate + 1` calls for each leaf hash, one for each node hash, and at most one leaf
and `height` nodes for each position. -/
theorem queryCostAtMost_openWithHash (root : Digest256) (height width row W : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes)
    (hc : ∀ q leaf, leaf.length = width - row + row → (complete q leaf).length ≤ W) :
    QueryCostAtMost (PcsProgram.openWithHash H root height width row complete ps bytes) w
      (ps.length * (1 + height) * (8 * W / rate + 1)) := by
  unfold PcsProgram.openWithHash
  split
  · exact isWeightBound_pure _ _ _
  · rename_i leaves b hcl
    obtain ⟨hpos, hshape⟩ := PcsProgram.completedLeaves_some hcl
    have hlen : leaves.length ≤ ps.length := by
      rw [← List.length_map (f := (·.1)), hpos]
      exact length_distinctPositions_le ps
    unfold PcsProgram.afterLeaves
    refine (queryCostAtMost_mapM_bind _ (8 * W / rate + 1) (height * leaves.length + 0)
      leaves _ (fun x hx ↦ ?_) fun nodes hnodes ↦ (queryCostAtMost_climbLevelsWithHash H hH
        leaves.length height nodes b (by omega)).bind (b := 0) fun r ↦ ?_).mono ?_
    · obtain ⟨q, leaf⟩ := x
      obtain ⟨words, hw, hleaf⟩ := hshape _ hx
      dsimp only at hleaf
      refine ((hH _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono ?_
      have := hc q (List.replicate (width - row) 0 ++ words) (by simp [hw])
      rw [← hleaf] at this
      rw [length_flatMap_toBytes]
      have := Nat.div_le_div_right (c := rate) (Nat.mul_le_mul_left 8 this)
      omega
    · split
      · exact isWeightBound_pure _ _ _
      · split <;> exact isWeightBound_pure _ _ _
    · have h1 := Nat.mul_le_mul_right (8 * W / rate + 1) (Nat.mul_le_mul_right (1 + height) hlen)
      have h2 : height * leaves.length ≤ height * leaves.length * (8 * W / rate + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h3 : leaves.length * (1 + height) * (8 * W / rate + 1) =
          leaves.length * (8 * W / rate + 1) + height * leaves.length * (8 * W / rate + 1) := by
        ring
      omega

include hF in
/-- **The calls of the replay** (`PcsProgram.runWithHash`) are at
most the program's weight at `replayWeights`, from roots of height at most `height` and rows of at
most `width` words. -/
theorem queryCostAtMost_runWithHash (height width : ℕ) {α : Type} :
    ∀ (P : PcsProgram α) (s : VerifierProgramState) (n : ℕ) (Q : α → Prop),
      PcsCalls (replayWeights height width) height width P n Q →
      (∀ r ∈ s.roots, r.2.1 ≤ height ∧ r.2.2.1 ≤ width ∧ r.2.2.2 ≤ width) →
      QueryCostAtMost (PcsProgram.runWithHash H F P s) w n
  | .ret _, _, _, _, _, _ => isWeightBound_pure _ _ _
  | .fail, _, _, _, _, _ => isWeightBound_pure _ _ _
  | .read k, s, n, Q, hp, hs => by
    simp only [PcsProgram.runWithHash]
    split
    · refine ((queryCostAtMost_absorb F hF _ _ _).bind fun _ ↦
        queryCostAtMost_runWithHash height width _ _ (n - 1) Q (hp.2 _) ?_).mono ?_
      · exact hs
      · have := hp.1
        omega
    · exact isWeightBound_pure _ _ _
  | .sample k, s, n, Q, hp, hs => by
    simp only [PcsProgram.runWithHash]
    refine ((queryCostAtMost_squeeze F hF _).bind fun _ ↦
      queryCostAtMost_runWithHash height width _ _ (n - 1) Q (hp.2 _) ?_).mono ?_
    · exact hs
    · have := hp.1
      omega
  | .grind bits k, s, n, Q, hp, hs => by
    simp only [PcsProgram.runWithHash]
    split
    · refine ((queryCostAtMost_absorbNonce F hF _ _).bind (b := n - 2)
        fun _ ↦ ?_).mono (by have := hp.1; simp only [replayWeights] at this; omega)
      split
      · exact queryCostAtMost_runWithHash height width _ _ _ Q hp.2 hs
      · exact isWeightBound_pure _ _ _
    · exact isWeightBound_pure _ _ _
  | .commit ht v r k, s, n, Q, hp, hs => by
    simp only [PcsProgram.runWithHash]
    split
    · refine ((queryCostAtMost_absorb F hF _ _ _).bind fun _ ↦
        (queryCostAtMost_absorb F hF _ _ _).bind (b := n - 2) fun _ ↦
        queryCostAtMost_runWithHash height width _ _ _ Q hp.2.2.2.2 ?_).mono
        (by have := hp.2.2.2.1; simp only [replayWeights] at this; omega)
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hs x hx
      · rw [List.mem_singleton.mp hx]
        exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    · exact isWeightBound_pure _ _ _
  | .query i ps c k, s, n, Q, hp, hs => by
    simp only [PcsProgram.runWithHash]
    split
    · next root ht v r hi =>
      have hr := hs _ (List.mem_of_getElem? hi)
      dsimp only at hr
      refine ((queryCostAtMost_openWithHash H hH root ht v r (width + 3) c ps s.proof
        fun q leaf hl ↦ hp.1 q leaf (by omega)).bind
        (b := n - (replayWeights height width).query * ps.length) fun o ↦ ?_).mono ?_
      · split
        · exact queryCostAtMost_runWithHash height width _ _ _ Q (hp.2.2 _) hs
        · exact isWeightBound_pure _ _ _
      · have h1 := hp.2.1
        have h2 : ps.length * (1 + ht) * (8 * (width + 3) / rate + 1) ≤
            (replayWeights height width).query * ps.length := by
          rw [Nat.mul_assoc, Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := hr.1; omega))
        omega
    · exact isWeightBound_pure _ _ _

end Hash

/-- **The calls of the replay** (`LeanPcs.run`) are at most the program's weight at
`replayWeights`, from roots of height at most `height` and rows of at most `width` words. -/
theorem queryCostAtMost_run (height width : ℕ) {α : Type} (P : PcsProgram α)
    (s : VerifierProgramState) (n : ℕ) (Q : α → Prop)
    (hp : PcsCalls (replayWeights height width) height width P n Q)
    (hs : ∀ r ∈ s.roots, r.2.1 ≤ height ∧ r.2.2.1 ≤ width ∧ r.2.2.2 ≤ width) :
    QueryCostAtMost (LeanPcs.run zkCall P s) EdgeOp.cost n := by
  rw [PcsProgram.run_eq_withHash]
  exact queryCostAtMost_runWithHash _ _ (queryCostAtMost_keccak256With _ queryCostAtMost_zkCall)
    queryCostAtMost_zkCall height width P s n Q hp hs

/-! ## The calls of the prover -/

/-- The out-of-domain points make `2 n` calls, one for each hash. -/
private theorem queryCostAtMost_oodPointsWith (shape : Shape)
    (root : Digest256) :
    QueryCostAtMost (oodPointsWith zkCall shape root) EdgeOp.cost (2 * shape.n) := by
  have hs : ∀ k j : ℕ, QueryCostAtMost (do
      let digest ← KeccakHash.keccak256With zkCall ("leanPCS-ood".toUTF8.toList ++
        [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [k.toUInt8, j.toUInt8])
      pure (elementOfBytes ((digestBytes digest).drop (32 - 24)))) EdgeOp.cost 1 := fun k j ↦ by
    have hlabel : ("leanPCS-ood".toUTF8.toList).length = 11 := by decide +kernel
    refine ((queryCostAtMost_keccak256With _ queryCostAtMost_zkCall _).bind (b := 0) fun _ ↦
      isWeightBound_pure _ _ _).mono ?_
    simp only [List.length_append, hlabel, List.length_cons, List.length_nil, digestBytes_length,
      rate]
    omega
  have h0 := mapM_cost _ 1 (hs 0) (List.range shape.n)
  have h1 := mapM_cost _ 1 (hs 1) (List.range shape.n)
  rw [List.length_range, Nat.mul_one] at h0 h1
  exact (h0.bind fun _ ↦ h1.bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono (by omega)

private theorem length_elementBytes (x : E) : (elementBytes x).length = 24 := by
  simp [elementBytes, E.toBytes, kBytes_length]

/-- The seed hashes the bytes of the claim, at most `106 + 24 n`, and makes one more call. -/
private theorem queryCostAtMost_claimSeedWith (shape : Shape)
    (commitment : Commitment) (claim : PcsClaim shape.n) :
    QueryCostAtMost (claimSeedWith zkCall shape commitment claim) EdgeOp.cost
      ((106 + 24 * shape.n) / rate + 2) := by
  refine ((queryCostAtMost_keccak256With _ queryCostAtMost_zkCall _).bind fun _ ↦
    queryCostAtMost_zkCall _).mono ?_
  have hl : ∀ l : List E, (l.flatMap elementBytes).length = 24 * l.length := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, length_elementBytes, ih]; ring
  simp only [claimBytes, Commitment.bytes, List.length_append, hl, length_elementBytes,
    digestBytes_length, Vector.length_toList, List.length_cons, List.length_nil, rate]
  omega

private theorem queryCostAtMost_zkCommit (shape : Shape)
    (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K) :
    QueryCostAtMost (zkCommit shape words r) EdgeOp.cost
      (commitCalls shape.n shape.logInvRate) := by
  unfold zkCommit commitCalls
  split
  · rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
    · exact isWeightBound_pure _ _ _
    · refine (queryCostAtMost_reservedTree _ (2 ^ firstFold shape.n) _ (fun v ↦ ?_)).bind
        fun _ ↦ (queryCostAtMost_oodPointsWith _ _).bind (b := 0) fun _ ↦
          isWeightBound_pure _ _ _
      simp only [Model.Prover.firstWord, Model.Prover.levelLanes, List.length_map,
        List.length_range, fold_of_zkLevels hl, le_refl]
  · exact isWeightBound_pure _ _ _

private theorem queryCostAtMost_zkOpen {shape : Shape} (s : Committed shape)
    (edges : List (List (KeccakState × KeccakState))) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : ℕ) (hfits : openFits shape.n shape.logInvRate = true) :
    QueryCostAtMost (zkOpen s edges point coins fuel) EdgeOp.cost
      (openCalls shape.n shape.logInvRate fuel) := by
  unfold zkOpen openCalls
  unfold openFits at hfits
  split
  swap
  · exact isWeightBound_pure _ _ _
  rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
  · exact isWeightBound_pure _ _ _
  rw [hl] at hfits
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfits
  dsimp only
  have hlanes : shape.lanes ≤ openWidth shape.n (first :: rest) := le_max_left _ _
  have hcalls : ∀ (w : Weights) (z : List E × List E), PcsCalls w first.logDomain
      (openWidth shape.n (first :: rest))
      (Model.verifyWhir shape s.commitment (s.claimAt point) z)
      (levelsCalls w (first :: rest)) fun _ ↦ True := fun w z ↦ by
    unfold Model.verifyWhir
    rw [hl]
    exact calls_whirLevels 0 (first :: rest) _ hfits.1
  refine QueryCostAtMost.mono ?_ (Nat.add_assoc _ _ _).ge
  refine QueryCostAtMost.mono ?_ (Nat.add_assoc _ _ _).ge
  refine (queryCostAtMost_oodPointsWith _ _).bind fun z ↦ ?_
  obtain ⟨z0, z1⟩ := z
  refine (queryCostAtMost_claimSeedWith _ _ _).bind fun seed ↦ ?_
  refine (queryCostAtMost_zkRunFrom (badBetas (first :: rest)) fuel _ _ _ _ _ _ _ _ _ _
    (hcalls _ _) ?_).bind fun o ↦ ?_
  · rintro _ ⟨⟩
    exact wordsLE_proveWhir _ _ _ _ hfits.2
  rcases o with _ | proof
  · exact isWeightBound_pure _ _ _
  refine ((queryCostAtMost_run _ _ _ _ _ _ (hcalls _ _) ?_).bind (b := 0)
    fun o ↦ ?_).mono le_rfl
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨le_rfl, hlanes, hlanes⟩
  · rcases o with _ | ⟨_, _⟩ <;> exact isWeightBound_pure _ _ _

/-! ## The budget of the real game -/

/-- A computation of the model makes its calls of `π` and `π⁻¹` as a game, its coins free. -/
private theorem queryCostAtMost_toZkComp {γ : Type} :
    ∀ (c : Rpm.Comp γ) {Q : ℕ}, c.QueryCostAtMost Rpm.permutationCallCost Q →
      QueryCostAtMost (toZkComp c) EdgeOp.cost Q
  | .pure _, _, _ => isWeightBound_pure _ _ _
  | .query q k, Q, h => by
    refine ((?_ : QueryCostAtMost (zkOfQuery q) EdgeOp.cost (Rpm.permutationCallCost q)).bind
      fun r ↦ queryCostAtMost_toZkComp (k r) (h.2 r)).mono (by have := h.1; omega)
    rcases q with _ | (_ | _) <;> exact isWeightBound_query _ _

/-- The coins of the prover cost nothing. -/
private theorem queryCostAtMost_toZkComp_toComp {γ : Type} (c : Rpm.Coins γ) :
    QueryCostAtMost (toZkComp c.toComp) EdgeOp.cost 0 := by
  refine queryCostAtMost_toZkComp _ ?_
  induction c with
  | pure _ => trivial
  | query n k ih => exact ⟨le_rfl, ih⟩

/-- **The cost of a game with two stages between the three parts of an adversary.** The adversary
reads a view of the first stage's output and the second stage's output. If the adversary makes at
most `Q` calls whatever it reads and the stages after its output `a` at most `B₁ a + B₂ a ≤ B`,
the whole makes at most `Q + B`. -/
private theorem queryCostAtMost_stages {γ ε η β : Type} {δ ζ : γ → Type} [Inhabited ε]
    [Inhabited η] (first : ZkComp γ) (commit : (a : γ) → ZkComp (δ a)) (view : (a : γ) → δ a → ε)
    (second : (a : γ) → ε → ZkComp (ζ a)) («open» : (a : γ) → δ a → ζ a → ZkComp η)
    (third : (a : γ) → ζ a → η → ZkComp β) {Q B : ℕ} {B₁ B₂ : γ → ℕ}
    (hB : ∀ a, B₁ a + B₂ a ≤ B)
    (hA : ∀ e p, QueryCostAtMost (first >>= fun a ↦ second a e >>= fun z ↦ third a z p)
      EdgeOp.cost Q)
    (h₁ : ∀ a, QueryCostAtMost (commit a) EdgeOp.cost (B₁ a))
    (h₂ : ∀ a d z, QueryCostAtMost («open» a d z) EdgeOp.cost (B₂ a)) :
    QueryCostAtMost (first >>= fun a ↦ commit a >>= fun d ↦ second a (view a d) >>= fun z ↦
      «open» a d z >>= third a z) EdgeOp.cost (Q + B) := by
  induction first using OracleComp.inductionOn generalizing Q with
  | pure a =>
    simp only [pure_bind] at hA ⊢
    refine ((h₁ a).bind fun d ↦ QueryCostAtMost.bind_stage (second a (view a d)) («open» a d)
      (third a) (h₂ a d) fun p ↦ hA _ p).mono (by have := hB a; omega)
  | query_bind t k ih =>
    have hd := (isWeightBound_query_bind_iff EdgeOp.cost t _ Q).1 (by
      simpa only [bind_assoc] using hA default default)
    simp only [bind_assoc] at hA ⊢
    rw [isWeightBound_query_bind_iff]
    refine ⟨by omega, fun u ↦ (ih u (Q := Q - t.cost) fun e p ↦ ?_).mono (by omega)⟩
    exact ((isWeightBound_query_bind_iff EdgeOp.cost t _ Q).1 (hA e p)).2 u

/-- **The budget of the real game**, the adversary's `Q` calls and at most `2^34` calls and tree
calls of the honest prover at each shape in scope, with the replay and `2^25` nonces per grind. -/
theorem queryCostAtMost_realZkGame {adversary : ZeroKnowledgeAdversary}
    {Q : ℕ} (hQ : adversary.QueriesAtMost Q) :
    QueryCostAtMost (realZkGame adversary) EdgeOp.cost (Q + 2 ^ 34) := by
  have h := queryCostAtMost_stages (δ := fun a ↦ Option (Committed a.1.1.shape ×
      List (List (KeccakState × KeccakState)))) (ζ := fun a ↦ Vector E a.1.1.shape.n ×
      adversary.State)
    (toZkComp adversary.chooseWords)
    (fun a ↦ toZkComp (Model.Prover.sampleCommitRandomness a.1.1.shape).toComp >>=
      zkCommit a.1.1.shape a.1.1.words)
    (fun _ d ↦ d.map (·.1.commitment)) (fun a e ↦ toZkComp (adversary.choosePoint a.1.1 a.2 e))
    (fun a d z ↦ match d with
      | none => pure none
      | some (committed, edges) => do
        let coins ← toZkComp (Model.Prover.sampleProveRandomness a.1.1.shape).toComp
        zkOpen committed edges z.1 coins (2 ^ 25))
    (fun _ z p ↦ toZkComp (adversary.distinguish z.2 p))
    (B₁ := fun a ↦ commitCalls a.1.1.shape.n a.1.1.shape.logInvRate)
    (B₂ := fun a ↦ openCalls a.1.1.shape.n a.1.1.shape.logInvRate (2 ^ 25))
    (fun a ↦ show _ ≤ 2 ^ 34 by have := (budgetOK_of a.1.2).2; omega)
    (fun e p ↦ by
      refine queryCostAtMost_toZkComp _ (hQ e p) |> (congrArg (QueryCostAtMost · _ _) ?_).mp
      rw [toZkComp_bind]
      refine bind_congr fun a ↦ ?_
      obtain ⟨⟨choice, hv⟩, state⟩ := a
      rw [toZkComp_bind])
    (fun a ↦ ((queryCostAtMost_toZkComp_toComp _).bind fun r ↦
      queryCostAtMost_zkCommit _ _ r).mono (Nat.zero_add _).le)
    (fun a d z ↦ by
      rcases d with _ | ⟨committed, edges⟩
      · exact isWeightBound_pure _ _ _
      · exact ((queryCostAtMost_toZkComp_toComp _).bind fun coins ↦ queryCostAtMost_zkOpen
          committed edges z.1 coins _ (budgetOK_of a.1.2).1).mono
          (Nat.zero_add _).le)
  refine (congrArg (QueryCostAtMost · _ _) ?_).mp h
  unfold realZkGame
  refine bind_congr fun a ↦ ?_
  obtain ⟨⟨choice, hv⟩, state⟩ := a
  simp only [bind_assoc]
  refine bind_congr fun _ ↦ bind_congr fun d ↦ bind_congr fun _ ↦ ?_
  rcases d with _ | ⟨_, _⟩ <;> simp

end

end LeanPcs.Zk
