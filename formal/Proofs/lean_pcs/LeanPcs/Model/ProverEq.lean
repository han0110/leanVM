module

public import LeanPcs.Model.Ladder
public import LeanPcs.Model.Weights
import LeanPcs.Parameters.Layout
import Common.Log2Ceil
import Common.Probability
public import LeanVM.Prover.Assemble
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.ToMathlib.List

/-!
# The prover of the statement against the whole-vector prover

The honest prover of the statement (`Spec/Schemes/LeanPcsProver.lean`) and the whole-vector prover
(`LeanPcs/Model/Prover.lean`) give the same computations on the coins that their samplers draw.

* The lanes and the weights are the same lists (`levelLanes_eq`, `laneWeights_eq`,
  `inputWeights_eq`).
* The code of a lane of `laneLen` cells is the same (`encode_eq`): the statement evaluates the
  lane in the coefficient order on the novel basis, the model sums each cell times
  `X_(position c)`. `encodeFirst_eq` and `encodeNext_eq` give the leaves.
* The coins fit the levels (`RandomnessFits`): the samplers return only such coins
  (`allRet_sampleLaneRandomness`).
* `messageWeight_eq`: the weight of the next message is the same for a weight of `laneLen` cells
  and an out-of-domain point of `⌈log₂ laneLen⌉` coordinates.
* The steps of a level and the prover's program of the opening are the same scripts
  (`codeSwitch_eq`, `whirLevels_eq`, `proveWhir_eq`): the rounds leave a weight of `laneLen` cells
  (`allRet_sumcheckRounds`), and the code switch gives lane weights that fit the next level
  (`allRet_codeSwitch`).
* `commit_eq` and `prove_eq`: the commitment and the opening are the same for coins that fit the
  levels. `prove_eq` takes the equality of the verifier's programs of the opening (`WhirAgrees`).
* `honestCommit_eq`, `honestOpen_eq`: the honest commitment and opening of the statement are
  those of the model. The coins come from the samplers and the out-of-domain points from
  `oodPointsWith`. `LeanPcs/Model/VerifierEq.lean` proves `WhirAgrees` and from it the equality
  of the experiments.

A computation of the random-permutation model is a tree of queries (`Rpm.Free`). `Rpm.Free.AllRet`
states that each value that it can return has a property, and two continuations that agree on
these values give the same computation (`Rpm.Free.AllRet.bind_congr`), as the stock
`VerifierProgram.AllRet`. The stock `Script.AllRet` does the same for the prover's scripts
(`Script.AllRet.bind_congr`).
-/

@[expose] public section

namespace Rpm.Free

variable {Q : Type} {A : Q → Type} {α β : Type}

/-- Every value that `c` can return satisfies `P`. -/
def AllRet : Free Q A α → (α → Prop) → Prop
  | .pure a, P => P a
  | .query _ k, P => ∀ r, AllRet (k r) P

/-- `pure a` returns only `a`. -/
private theorem allRet_pure {P : α → Prop} {a : α} (h : P a) : AllRet (pure a : Free Q A α) P := h

/-- Every computation returns values with the property `True`. -/
theorem allRet_true (c : Free Q A α) : c.AllRet fun _ ↦ True := by
  induction c with
  | pure a => trivial
  | query q k ih => exact ih

/-- A weaker property holds of the values. -/
theorem AllRet.mono {P R : α → Prop} {c : Free Q A α} (hc : c.AllRet P) (h : ∀ a, P a → R a) :
    c.AllRet R := by
  induction c with
  | pure a => exact h a hc
  | query q k ih => exact fun r ↦ ih r (hc r)

/-- A computation that returns values with `P`, then a continuation that returns values with `R`
after each of them, returns values with `R`. -/
theorem AllRet.bind {P : α → Prop} {R : β → Prop} {c : Free Q A α} (hc : c.AllRet P)
    {k : α → Free Q A β} (hk : ∀ a, P a → (k a).AllRet R) : (c >>= k).AllRet R := by
  induction c with
  | pure a => exact hk a hc
  | query q k' ih => exact fun r ↦ ih r (hc r)

/-- **Two continuations that agree on every value that `c` can return** give one computation. -/
theorem AllRet.bind_congr {P : α → Prop} {c : Free Q A α} (hc : c.AllRet P)
    {f g : α → Free Q A β} (h : ∀ a, P a → f a = g a) : c >>= f = c >>= g := by
  induction c with
  | pure a => exact h a hc
  | query q k ih => exact congrArg (Free.query q) (funext fun r ↦ ih r (hc r))

end Rpm.Free

/-- The coins as a computation of the model return the values of the coins. -/
theorem Rpm.Free.AllRet.toComp {α : Type} {P : α → Prop} {c : Rpm.Coins α} (hc : c.AllRet P) :
    c.toComp.AllRet P := by
  induction c with
  | pure a => exact hc
  | query n k ih => exact fun r ↦ ih r (hc r)

namespace LeanVM.Prover.Script

open LeanVM.Parameters

variable {α β : Type}

/-- Every script returns values with the property `True`. -/
theorem allRet_true : ∀ H : Script α, Script.AllRet (fun _ ↦ True) H
  | .ret _ => trivial
  | .send _ k => allRet_true k
  | .sample k => fun c ↦ allRet_true (k c)
  | .grind k => allRet_true k
  | .commit _ k => allRet_true k
  | .query k => fun rows ↦ allRet_true (k rows)

/-- A script, then a continuation whose results all have `Q`, returns only results with `Q`. -/
private theorem allRet_bind_of_forall {Q : β → Prop} {f : α → Script β} (hf : ∀ a, Script.AllRet Q
    (f a))
    (H : Script α) : Script.AllRet Q (H >>= f) :=
  Script.AllRet.bind (fun a _ ↦ hf a) H (allRet_true H)

/-- **Two continuations that agree on every value that a script can return** give one script. -/
theorem AllRet.bind_congr {P : α → Prop} {f g : α → Script β} (h : ∀ a, P a → f a = g a) :
    ∀ H : Script α, Script.AllRet P H → H >>= f = H >>= g
  | .ret a, hH => h a hH
  | .send x k, hH => congrArg (Script.send x) (AllRet.bind_congr h k hH)
  | .sample k, hH => congrArg Script.sample (funext fun c ↦ AllRet.bind_congr h (k c) (hH c))
  | .grind k, hH => congrArg Script.grind (AllRet.bind_congr h k hH)
  | .commit w k, hH => congrArg (Script.commit w) (AllRet.bind_congr h k hH)
  | .query k, hH => congrArg Script.query (funext fun rows ↦ AllRet.bind_congr h (k rows) (hH rows))

/-- Sending scalars, then a continuation whose results all have `P`, returns only results with
`P`. -/
private theorem allRet_sendList_bind {P : β → Prop} {f : Unit → Script β}
    (hf : ∀ u, Script.AllRet P (f u)) :
    ∀ xs : List E, Script.AllRet P ((Script.sendList xs).bind f)
  | [] => hf ()
  | _ :: xs => allRet_sendList_bind hf xs

end LeanVM.Prover.Script

namespace LeanPcs.Model

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Semantics
open Finset
open LeanVM.Protocol.Whir.Sound (sumE_eq_sum)
open LeanVM.Protocol.KeccakGkr (sum_map_range)

/-! ## The lanes and the weights -/

/-- **The lanes of a level** of the statement are those of the model. -/
theorem levelLanes_eq {A : Type} [Zero A] [Add A] (level : Level) (message : Array A)
    (randomness : LeanPcs.Prover.LaneRandomness A) :
    LeanPcs.Prover.levelLanes level message randomness =
      Model.Prover.levelLanes level message randomness := by
  simp only [LeanPcs.Prover.levelLanes, LeanPcs.Prover.messageLanes, Model.Prover.levelLanes,
    List.append_assoc]

/-- **The lane weights of a level** of the statement are those of the model. -/
private theorem laneWeights_eq (level : Level) (message : List E) :
    LeanPcs.Prover.laneWeights level message = Model.laneWeights level message := rfl

/-- **The claim weights of level `0`** of the statement are those of the model's claim. -/
private theorem inputWeights_eq (level : Level) (claims : List (List E × E)) (epsilon : E) :
    LeanPcs.Prover.inputWeights level claims epsilon =
      (Model.inputClaim level claims epsilon).weights := rfl

/-! ## The lengths of the lanes -/

/-- **The seeds and the mask coefficients fit a level**: `2^ℓ` seeds of `ω + 1` cells and
`ℓ + 1` vectors `σ_t` of `p` cells. -/
def RandomnessFits {A : Type} (level : Level)
    (randomness : LeanPcs.Prover.LaneRandomness A) :
    Prop :=
  randomness.seeds.length = 2 ^ level.fold ∧
    (∀ seed ∈ randomness.seeds, seed.length = level.seedLen) ∧
    randomness.sigma.length = level.fold + 1 ∧
    ∀ sigma ∈ randomness.sigma, sigma.length = level.maskLen

private theorem foldl_zipWith_length {A : Type} [Add A] (vectors : Nat → List A) (m : Nat) :
    ∀ (ts : List Nat) (init : List A), init.length = m → (∀ t ∈ ts, (vectors t).length = m) →
      (ts.foldl (fun acc t ↦ List.zipWith (· + ·) acc (vectors t)) init).length = m
  | [], _, h, _ => h
  | t :: ts, init, h, hv =>
    foldl_zipWith_length vectors m ts _ (by simp [h, hv t (by simp)])
      fun t' ht' ↦ hv t' (by simp [ht'])

/-- The mask of a lane has `p` cells when each `σ_t` has `p` cells. -/
private theorem laneMask_length {A : Type} [Add A] (fold u : Nat) (sigma : List (List A)) (m : Nat)
    (hlen : sigma.length = fold + 1) (hsigma : ∀ s ∈ sigma, s.length = m) :
    (LeanPcs.Prover.laneMask fold u sigma).length = m := by
  have hget : ∀ t ≤ fold, (sigma.getD t []).length = m := fun t ht ↦
    hsigma _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  exact foldl_zipWith_length (fun t ↦ sigma.getD t []) m _ _ (hget fold le_rfl)
    fun t ht ↦ hget t (by simp at ht; omega)

/-- **Each lane of a level has `laneLen` cells** when the seeds and the masks fit the level. -/
private theorem levelLanes_length {A : Type} [Zero A] [Add A] (level : Level) (message : Array A)
    {randomness : LeanPcs.Prover.LaneRandomness A} (hfits : RandomnessFits level randomness) :
    ∀ lane ∈ Model.Prover.levelLanes level message randomness, lane.length = level.laneLen := by
  obtain ⟨hseeds, hseed, hsigma, hmask⟩ := hfits
  intro lane hl
  simp only [Model.Prover.levelLanes, List.mem_map, List.mem_range] at hl
  obtain ⟨u, hu, rfl⟩ := hl
  have hs : (randomness.seeds.getD u []).length = level.seedLen :=
    hseed _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  simp only [List.length_append, List.length_map, List.length_range, hs,
    laneMask_length level.fold u randomness.sigma level.maskLen hsigma hmask, Level.laneLen,
    Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

/-! ## The code of a lane -/

/-- The sum of the products of two lists of `n` cells, as a `Finset` sum. -/
theorem sumE_zipWith {B : Type} (f : E → B → E) (d : B) {a : List E} {b : List B}
    {n : Nat} (ha : a.length = n) (hb : b.length = n) :
    sumE (List.zipWith f a b) = ∑ j ∈ range n, f (a.getD j 0) (b.getD j d) := by
  rw [sumE_eq_sum, ← sum_map_range]
  congr 1
  refine List.ext_getElem (by simp [ha, hb]) fun j h1 _ ↦ ?_
  have hj : j < n := by simp [ha, hb] at h1; omega
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ (show j < a.length by omega),
    List.getD_eq_getElem _ _ (show j < b.length by omega)]

/-- A sum over the cells of a list with their indices, as a `Finset` sum. -/
private theorem sumE_zipIdx (lane : List E) (g : E × Nat → E) :
    sumE (lane.zipIdx.map g) = ∑ c ∈ range lane.length, g (lane.getD c 0, c) := by
  rw [sumE_eq_sum, ← sum_map_range]
  congr 1
  refine List.ext_getElem (by simp) fun j h1 _ ↦ ?_
  have hj : j < lane.length := by simpa using h1
  simp [List.getElem?_eq_getElem hj]

/-- **`position` permutes the cells of a lane**: a sum over the coefficients is the sum over the
cells at their coefficients. -/
private theorem sum_position (level : Level) (f : Nat → E) :
    ∑ c ∈ range level.laneLen, f (position level c) = ∑ j ∈ range level.laneLen, f j := by
  refine Finset.sum_nbij' (position level) (fun j ↦ if j < level.seedMaskLen then
      2 ^ level.mainVars + j else if j < level.seedMaskLen + 2 ^ level.mainVars then
      j - level.seedMaskLen else j) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;>
  · intro a ha
    simp only [Finset.mem_range, Level.laneLen, Level.seedMaskAuxLen, position] at ha ⊢
    split_ifs <;> (generalize 2 ^ level.mainVars = P at *; omega)

/-- **A lane in the coefficient order** holds cell `c` at coefficient `position c`. -/
private theorem getD_toCoefficientOrder {A : Type} (level : Level) (lane : List A) (d : A)
    (hlane : lane.length = level.laneLen) (c : Nat) :
    (toCoefficientOrder level lane).getD (position level c) d = lane.getD c d := by
  have hS : 2 ^ level.mainVars + level.seedMaskLen ≤ lane.length := by
    rw [hlane]; unfold Level.laneLen Level.seedMaskAuxLen; omega
  have hA : ((lane.drop (2 ^ level.mainVars)).take level.seedMaskLen).length =
      level.seedMaskLen := by simp; omega
  have hB : (lane.take (2 ^ level.mainVars)).length = 2 ^ level.mainVars := by simp; omega
  simp only [toCoefficientOrder, position, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), hA,
      List.getElem?_take_of_lt (by omega)]
    congr 2
    omega
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    congr 2
    omega
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop, List.length_append, hA,
      hB]
    congr 2
    omega

/-- A lane has at most `2^⌈log₂ laneLen⌉` cells. -/
theorem laneLen_le (level : Level) : level.laneLen ≤ 2 ^ level.logLaneLen := by
  rw [Level.logLaneLen, log2Ceil_eq_clog]
  exact Nat.le_pow_clog one_lt_two _

/-- **The value of the lane polynomial** at a leaf: the lane in the coefficient order on the novel
basis at the values `subspaceAtLeaf` is the model's `lanePoly` at the values `whatAt`, for a lane
of `laneLen` cells. -/
theorem novelEval_toCoefficientOrder (level : Level) (lane : List E)
    (hlane : lane.length = level.laneLen) (hlog : level.logLaneLen ≤ level.logDomain) (x : Nat) :
    novelEval (toCoefficientOrder level lane) (subspaceAtLeaf level x) =
      lanePoly level lane (whatAt level x) := by
  have hlen : (subspaceAtLeaf level x).length = level.logLaneLen - 1 + 1 := by
    simp [subspaceAtLeaf, subspaceAt_eq]
  have hwhat : level.laneLen ≤ 2 ^ (subspaceAtLeaf level x).length :=
    (laneLen_le level).trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨hblen, hbget⟩ := getD_novelBasis hwhat
  have hcoef : (toCoefficientOrder level lane).length = level.laneLen := by
    simp only [toCoefficientOrder, List.length_append, List.length_take, List.length_drop, hlane,
      Level.laneLen, Level.seedMaskAuxLen]
    omega
  rw [novelEval, hcoef, sumE_zipWith _ 0 hcoef hblen, ← sum_position level, lanePoly,
    sumE_zipIdx, hlane]
  refine sum_congr rfl fun c hc ↦ ?_
  have hc := Finset.mem_range.1 hc
  have hp := position_lt level hc
  rw [getD_toCoefficientOrder level lane 0 hlane c, hbget _ hp,
    novel_subspaceAtLeaf level x _ (lt_of_lt_of_le hp (laneLen_le level)) hlog]

/-- **The code of a lane of `laneLen` cells** of the statement is that of the model: the lane in
the coefficient order on the novel basis at `K(x)` is `Σ_c lane[c] X_(position c)(K(x))`. -/
private theorem encode_eq (level : Level) (lane : List E) (hlane : lane.length = level.laneLen)
    (hlog : level.logLaneLen ≤ level.logDomain) :
    LeanPcs.Prover.encode level lane = Model.Prover.encode level lane := by
  unfold LeanPcs.Prover.encode Model.Prover.encode
  congr 1
  funext x
  exact novelEval_toCoefficientOrder level lane hlane hlog x

/-- **The leaves of level `0`** of the statement are those of the model, for lanes of `laneLen`
cells. -/
private theorem encodeFirst_eq (level : Level) (lanes : List (List K))
    (hlanes : ∀ lane ∈ lanes, lane.length = level.laneLen)
    (hlog : level.logLaneLen ≤ level.logDomain) :
    LeanPcs.Prover.encodeFirst level lanes =
      Model.Prover.firstWord (lanes.map fun lane ↦ Model.Prover.encode level (lane.map ofK)) := by
  funext x
  simp only [LeanPcs.Prover.encodeFirst, LeanPcs.Prover.encodeFirst.leavesOf,
    Model.Prover.firstWord, List.map_map]
  refine List.map_congr_left fun lane hl ↦ ?_
  simp only [Function.comp, encode_eq level (lane.map ofK) (by simpa using hlanes lane hl) hlog]

/-- **The leaves of a later level** of the statement are those of the model, for lanes and a mask
lane `g` of `laneLen` cells. -/
private theorem encodeNext_eq (level : Level) (lanes : List (List E)) (g : List E)
    (hlanes : ∀ lane ∈ lanes ++ (if g = [] then [] else [g]), lane.length = level.laneLen)
    (hlog : level.logLaneLen ≤ level.logDomain) :
    LeanPcs.Prover.encodeNext level lanes g =
      Model.Prover.levelWord
        ((lanes ++ if g = [] then [] else [g]).map (Model.Prover.encode level)) := by
  funext x
  simp only [LeanPcs.Prover.encodeNext, LeanPcs.Prover.encodeNext.leavesOf,
    Model.Prover.levelWord, List.flatMap_map]
  refine List.flatMap_congr fun lane hl ↦ ?_
  rw [encode_eq level lane (hlanes lane hl) hlog]

/-! ## `commit` -/

/-- **The commitment** of the statement is that of the model, for coins that fit the first
level. -/
private theorem commit_eq {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)
    (shape : Shape)
    (words : Vector K (2 ^ shape.n)) (randomness : LeanPcs.Prover.LaneRandomness K)
    (hfits : ∀ first rest, zkLevels shape.n shape.logInvRate = first :: rest →
      RandomnessFits first randomness) :
    LeanPcs.Prover.commit π shape words randomness =
      Model.Prover.commit π shape words randomness := by
  have hladder := ladder_eq shape.n shape.logInvRate
  unfold LeanPcs.Prover.commit Model.Prover.commit
  by_cases hv : shape.Valid
  · have hv' : Shape.Valid ⟨shape.n, shape.logInvRate⟩ := hv
    simp only [hv', ↓reduceIte] at hladder
    simp only [hv, ↓reduceIte, hladder]
    rcases hz : zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
    · rfl
    · have hlog := ((ladder_room (hladder.trans (congrArg some hz))).2.mem
        (List.mem_cons_self ..)).2.2
      simp only [levelLanes_eq, encodeFirst_eq first _
        (levelLanes_length first words.toArray (hfits first rest hz)) hlog]
  · have hv' : ¬ Shape.Valid ⟨shape.n, shape.logInvRate⟩ := hv
    simp only [hv', ↓reduceIte] at hladder
    simp only [hv, ↓reduceIte, hladder]

/-! ## The coins -/

/-- **The coins of the code switches fit the levels**: the seeds and the masks of each next level,
and a mask lane `g` that is empty or of a lane of the next level. -/
def CoinsFit : List Level → List LeanPcs.Prover.SwitchRandomness → Prop
  | _ :: next :: rest, randomness :: coins =>
    RandomnessFits next randomness.nextRandomness ∧
      (randomness.baseCaseMask = [] ∨ randomness.baseCaseMask.length = next.laneLen) ∧
      CoinsFit (next :: rest) coins
  | _, _ => True

private theorem allRet_mapM_forall₂ {Q : Type} {A : Q → Type} {α γ : Type}
    (f : α → Rpm.Free Q A γ) (R : α → γ → Prop) :
    ∀ l : List α, (∀ a ∈ l, (f a).AllRet (R a)) → (l.mapM f).AllRet (List.Forall₂ R l)
  | [], _ => by
    simp only [List.mapM_nil]
    exact Rpm.Free.allRet_pure .nil
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun b hb ↦
      (allRet_mapM_forall₂ f R l fun a' ha' ↦ h a' (by simp [ha'])).bind fun bs hbs ↦
        Rpm.Free.allRet_pure (.cons hb hbs)

private theorem allRet_mapM_length {Q : Type} {A : Q → Type} {α γ : Type}
    (f : α → Rpm.Free Q A γ) (l : List α) :
    (l.mapM f).AllRet fun ys ↦ ys.length = l.length :=
  (allRet_mapM_forall₂ f (fun _ _ ↦ True) l fun _ _ ↦ Rpm.Free.allRet_true _).mono
    fun _ h ↦ h.length_eq.symm

/-- `count` draws return `count` values, each a value of a draw. -/
private theorem allRet_draws {X : Type} {P : X → Prop} (draw : Rpm.Coins X) (h : draw.AllRet P) :
    ∀ count : Nat, (LeanPcs.Prover.draws count draw).AllRet
      fun xs ↦ xs.length = count ∧ ∀ x ∈ xs, P x
  | 0 => Rpm.Free.allRet_pure ⟨rfl, by simp⟩
  | count + 1 => by
    simp only [LeanPcs.Prover.draws, List.replicate_succ, List.mapM_cons, id]
    exact h.bind fun x hx ↦ (allRet_draws draw h count).bind fun xs hxs ↦
      Rpm.Free.allRet_pure ⟨by simp [hxs.1], List.forall_mem_cons.2 ⟨hx, hxs.2⟩⟩

private theorem length_filterMap_getElem? {X : Type} (u : Nat) :
    ∀ cells : List (List X), (∀ cell ∈ cells, u < cell.length) →
      (cells.filterMap (·[u]?)).length = cells.length
  | [], _ => rfl
  | cell :: cells, h => by
    rw [List.filterMap_cons, List.getElem?_eq_getElem (h cell (by simp))]
    simp [length_filterMap_getElem? u cells fun c hc ↦ h c (by simp [hc])]

/-- **The seeds and the masks that the sampler draws fit the level.** -/
private theorem allRet_sampleLaneRandomness {X : Type} (level : Level) (draw : Rpm.Coins X) :
    (LeanPcs.Prover.sampleLaneRandomness level draw).AllRet (RandomnessFits level) := by
  unfold LeanPcs.Prover.sampleLaneRandomness
  refine (allRet_draws _ (allRet_draws draw (Rpm.Free.allRet_true _) _) _).bind
    fun cells hcells ↦ (allRet_draws _ (allRet_draws draw (Rpm.Free.allRet_true _) _) _).bind
      fun sigma hsigma ↦ Rpm.Free.allRet_pure ⟨by simp, ?_, hsigma.1, fun s hs ↦ (hsigma.2 s hs).1⟩
  intro seed hseed
  simp only [List.mem_map, List.mem_range] at hseed
  obtain ⟨u, hu, rfl⟩ := hseed
  rw [length_filterMap_getElem? u cells fun cell hcell ↦ by rw [(hcells.2 cell hcell).1]; exact hu,
    hcells.1]

/-- The coins of `commit` fit the first level. -/
private theorem allRet_sampleCommitRandomness (shape : Shape) :
    (Model.Prover.sampleCommitRandomness shape).AllRet fun randomness ↦
      ∀ first rest, zkLevels shape.n shape.logInvRate = first :: rest →
        RandomnessFits first randomness := by
  unfold Model.Prover.sampleCommitRandomness
  split
  · rename_i first rest hz
    refine (allRet_sampleLaneRandomness first _).mono fun randomness h first' rest' hz' ↦ ?_
    rw [hz, List.cons.injEq] at hz'
    exact hz'.1 ▸ h
  · rename_i hz
    exact Rpm.Free.allRet_pure fun first rest h ↦ by simp [hz] at h

private theorem coinsFit_of_forall₂
    (R : (Level × Level) × Nat → LeanPcs.Prover.SwitchRandomness → Prop)
    (hR : ∀ level next i randomness, R ((level, next), i) randomness →
      RandomnessFits next randomness.nextRandomness ∧
        (randomness.baseCaseMask = [] ∨ randomness.baseCaseMask.length = next.laneLen)) :
    ∀ (levels : List Level) (coins : List LeanPcs.Prover.SwitchRandomness) (k : Nat),
      List.Forall₂ R ((levels.zip levels.tail).zipIdx k) coins → CoinsFit levels coins
  | [], _, _, _ => by simp only [CoinsFit]
  | [_], _, _, _ => by simp only [CoinsFit]
  | level :: next :: rest, coins, k, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.zipIdx_cons] at h
    cases h with
    | cons hr hrest =>
      simp only [CoinsFit]
      exact ⟨(hR _ _ _ _ hr).1, (hR _ _ _ _ hr).2,
        coinsFit_of_forall₂ R hR (next :: rest) _ (k + 1) hrest⟩

/-- **The coins of `prove` fit the levels.** -/
private theorem allRet_sampleProveRandomness (shape : Shape) :
    (Model.Prover.sampleProveRandomness shape).AllRet
      (CoinsFit (zkLevels shape.n shape.logInvRate)) := by
  unfold Model.Prover.sampleProveRandomness
  refine (allRet_mapM_forall₂ _ (fun p randomness ↦ RandomnessFits p.1.2 randomness.nextRandomness ∧
      (randomness.baseCaseMask = [] ∨ randomness.baseCaseMask.length = p.1.2.laneLen)) _ ?_).mono
    fun coins h ↦ coinsFit_of_forall₂ _ (fun _ _ _ _ h ↦ h) _ coins 0 h
  rintro ⟨⟨level, next⟩, i⟩ -
  refine (Rpm.Free.allRet_true _).bind fun _ _ ↦
    (allRet_sampleLaneRandomness next _).bind fun nextRandomness hnext ↦ ?_
  split
  · exact (allRet_draws _ (Rpm.Free.allRet_true _) _).bind fun g hg ↦
      Rpm.Free.allRet_pure ⟨hnext, Or.inr hg.1⟩
  · exact Rpm.Free.allRet_pure ⟨hnext, Or.inl rfl⟩

/-- The out-of-domain points have `n` coordinates each. -/
private theorem allRet_oodPointsWith {Q : Type} {A : Q → Type}
    (π : KeccakState → Rpm.Free Q A KeccakState) (shape : Shape) (root : Digest256) :
    (oodPointsWith π shape root).AllRet fun points ↦
      points.1.length = shape.n ∧ points.2.length = shape.n := by
  unfold oodPointsWith
  exact (allRet_mapM_length _ _).bind fun first h1 ↦ (allRet_mapM_length _ _).bind
    fun second h2 ↦ Rpm.Free.allRet_pure ⟨by simpa using h1, by simpa using h2⟩

/-! ## The weight of the next message -/

private theorem sumE_cons (a : E) (values : List E) : sumE (a :: values) = a + sumE values := by
  rw [sumE_eq_sum, sumE_eq_sum, List.sum_cons]

private theorem getD_zipWith {B : Type} (f : E → B → E) {a : List E} {b : List B} {d : B} {e : Nat}
    (ha : e < a.length) (hb : e < b.length) :
    (List.zipWith f a b).getD e 0 = f (a.getD e 0) (b.getD e d) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]

/-- A fold that adds `term p e` to cell `e` at each step adds `Σ_p term p e`. -/
private theorem foldl_getD {L : Nat} (step : List E → E × Nat → List E) (term : E × Nat → Nat → E)
    (hstep : ∀ total p, total.length = L → (step total p).length = L ∧
      ∀ e < L, (step total p).getD e 0 = total.getD e 0 + term p e) :
    ∀ (ps : List (E × Nat)) (init : List E), init.length = L →
      (ps.foldl step init).length = L ∧
        ∀ e < L, (ps.foldl step init).getD e 0 = init.getD e 0 + sumE (ps.map fun p ↦ term p e)
  | [], _, h => ⟨h, fun _ _ ↦ by simp [sumE]⟩
  | p :: ps, init, h => by
    obtain ⟨hlen, hget⟩ := hstep init p h
    obtain ⟨hlen', hget'⟩ := foldl_getD step term hstep ps _ hlen
    refine ⟨hlen', fun e he ↦ ?_⟩
    rw [List.foldl_cons, hget' e he, hget e he, List.map_cons, sumE_cons, add_assoc]

private theorem map_zip_eq_zipWith {B C : Type} (f : E → C → E) (g : B → C) :
    ∀ (l : List E) (q : List B), (l.zip q).map (fun p ↦ f p.1 (g p.2)) = List.zipWith f l (q.map g)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: q => by simp [map_zip_eq_zipWith f g l q]

/-- A lane in the weight order has `laneLen` cells. -/
private theorem toWeightOrder_length {A : Type} (level : Level) {xs : List A}
    (hxs : xs.length = level.laneLen) :
    (LeanPcs.Prover.toWeightOrder level xs).length = level.laneLen := by
  simp only [LeanPcs.Prover.toWeightOrder, List.length_append, List.length_take, List.length_drop,
    hxs, Level.laneLen, Level.seedMaskAuxLen]
  generalize 2 ^ level.mainVars = P
  omega

/-- Entry `e` of the equality kernel is `eq(z, e)`. -/
private theorem getD_eqKernel_eqAt (z : List E) {e : Nat} (he : e < 2 ^ z.length) :
    (eqKernel z).getD e 0 = eqAt z e := by
  rw [Complete.getD_eqKernel z e he, eqAt, EndToEnd.Front.selectorPoint_eq_boolPoint,
    Complete.eqEval_comm]

/-- **The weight of the next message** of the statement is that of the model, for a weight of
`laneLen` cells and an out-of-domain point of `⌈log₂ laneLen⌉` coordinates. -/
private theorem messageWeight_eq (level : Level) (weight oodPoint : List E)
    (hweight : weight.length = level.laneLen) (hood : oodPoint.length = level.logLaneLen)
    (hlog : level.logLaneLen ≤ level.logDomain) (betas : List E) (lam : E) (queries : List Nat) :
    LeanPcs.Prover.messageWeight level weight oodPoint betas lam queries =
      Model.messageWeight level weight oodPoint betas lam queries := by
  have hL := laneLen_le level
  have hbasis : ∀ x, (LeanPcs.Prover.toWeightOrder level
      (novelBasis (subspaceAtLeaf level x) level.laneLen)).length = level.laneLen ∧
      ∀ e < level.laneLen, (LeanPcs.Prover.toWeightOrder level
        (novelBasis (subspaceAtLeaf level x) level.laneLen)).getD e 0 =
          novel (position level e) (whatAt level x) := fun x ↦ by
    have hlen : (subspaceAtLeaf level x).length = level.logLaneLen - 1 + 1 := by
      simp [subspaceAtLeaf, subspaceAt_eq]
    have hwhat : level.laneLen ≤ 2 ^ (subspaceAtLeaf level x).length :=
      hL.trans (Nat.pow_le_pow_right two_pos (by omega))
    refine ⟨toWeightOrder_length level (getD_novelBasis hwhat).1, fun e he ↦ ?_⟩
    rw [novelBasis_toWeightOrder level _ e he hwhat,
      novel_subspaceAtLeaf level x _ (lt_of_lt_of_le (position_lt level he) hL) hlog]
  have hkernel : level.laneLen ≤ (eqKernel oodPoint).length := by
    rw [eqKernel_length, hood]; exact hL
  simp only [LeanPcs.Prover.messageWeight, Model.messageWeight]
  congr 1
  have hood' : (List.zipWith (fun w ood ↦ w + lam * ood) weight
      ((eqKernel oodPoint).take level.laneLen)).length = level.laneLen := by
    simp [hweight, hkernel]
  let step : List E → E × Nat → List E := fun total p ↦
    List.zipWith (fun w b ↦ w + p.1 * ofK b) total
      (LeanPcs.Prover.toWeightOrder level (novelBasis (subspaceAtLeaf level p.2) level.laneLen))
  change List.foldl step _ _ = _
  obtain ⟨hlen, hget⟩ := foldl_getD (L := level.laneLen) step
    (fun p e ↦ p.1 * ofK (novel (position level e) (whatAt level p.2))) (fun total p htotal ↦ by
      obtain ⟨hblen, hbget⟩ := hbasis p.2
      refine ⟨by simp [step, htotal, hblen], fun e he ↦ ?_⟩
      rw [getD_zipWith _ (by omega) (by omega), hbget e he])
    (List.zip (powersFrom (lam * lam) lam queries.length) queries) _ hood'
  refine List.ext_getElem (by rw [hlen]; simp [hweight]) fun e h1 h2 ↦ ?_
  have he : e < level.laneLen := by omega
  have htake : ((eqKernel oodPoint).take level.laneLen).getD e 0 =
      (eqKernel oodPoint).getD e 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt he]
  rw [← List.getD_eq_getElem _ 0 h1, hget e he, getD_zipWith _ (by omega) (by simp; omega),
    htake, getD_eqKernel_eqAt oodPoint (by rw [hood]; omega),
    List.getElem_map, List.getElem_zipIdx]
  simp only [zero_add, List.getD_eq_getElem _ _ (show e < weight.length by omega),
    map_zip_eq_zipWith (fun l what ↦ l * ofK (novel (position level e) what)) (whatAt level)]

/-! ## The steps of a level -/

/-- **The claim weights of a level fit it**: `2^ℓ` lanes of `laneLen` cells at each `ε`. -/
private def WeightsFit (level : Level) (weightsOf : E → List (List E)) : Prop :=
  ∀ epsilon, (weightsOf epsilon).length = 2 ^ level.fold ∧
    ∀ weight ∈ weightsOf epsilon, weight.length = level.laneLen

/-- The lane weights from a message fit the level. -/
private theorem laneWeights_fits (level : Level) (messageOf : E → List E) :
    WeightsFit level fun epsilon ↦ Model.laneWeights level (messageOf epsilon) := by
  refine fun _ ↦ ⟨by simp [Model.laneWeights], fun weight hw ↦ ?_⟩
  simp only [Model.laneWeights, List.mem_map, List.mem_range] at hw
  obtain ⟨u, -, rfl⟩ := hw
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
    Level.laneLen, Level.seedMaskAuxLen]
  omega

private theorem cellMajor_size (lanes : List (List E)) :
    (LeanPcs.Prover.cellMajor lanes).size = (lanes.headD []).length * lanes.length := by
  cases lanes with
  | nil => simp [LeanPcs.Prover.cellMajor]
  | cons lane rest => simp [LeanPcs.Prover.cellMajor, List.length_flatMap, List.map_const',
      List.sum_replicate]

/-- `k` rounds on a table of `m 2^k` weights leave `m` weights. -/
private theorem allRet_sumcheckBy : ∀ (modes : List (Option E)) (state : Array E × Array E)
    (m : Nat),
    state.1.size = m * 2 ^ modes.length →
      Script.AllRet (fun r : List E × (Array E × Array E) ↦ r.2.1.size = m)
        (sumcheckBy prodRound prodFold modes state)
  | [], state, m, h => show state.1.size = m by simpa using h
  | _ :: modes, state, m, h => Script.allRet_sendList_bind (fun _ c ↦ by
      show Script.AllRet _ ((sumcheckBy prodRound prodFold modes (prodFold state c)).bind _)
      exact Script.AllRet.bind (fun _ hr ↦ hr) _ (allRet_sumcheckBy modes (prodFold state c) m (by
        simp only [prodFold, foldPairsA, Array.size_ofFn, h, List.length_cons, pow_succ]
        rw [← mul_assoc, Nat.mul_div_cancel _ two_pos]))) _

/-- **The rounds of a level leave a weight of `laneLen` cells**, for claim weights that fit the
level and a mask weight of `p` cells. -/
private theorem allRet_sumcheckRounds (level : Level) (lanes : List (List E))
    {weightsOf : E → List (List E)}
    (hmask : ∀ sum, (maskWeight level.maskLen sum).length = level.maskLen)
    (hweights : WeightsFit level weightsOf) :
    Script.AllRet (fun folded : Array E × Array E ↦ folded.1.size = level.laneLen)
      (LeanPcs.Prover.sumcheckRounds level lanes weightsOf) := by
  unfold LeanPcs.Prover.sumcheckRounds
  refine Script.allRet_bind_of_forall (fun _ ↦ ?_) _
  refine Script.allRet_bind_of_forall (fun epsilon ↦ ?_) _
  obtain ⟨hcount, hlen⟩ := hweights epsilon
  obtain ⟨first, others, hcons⟩ := List.exists_cons_of_length_pos
    (show 0 < (weightsOf epsilon).length by rw [hcount]; exact Nat.two_pow_pos _)
  refine Script.AllRet.bind (fun _ hr ↦ hr) _ (allRet_sumcheckBy _ _ level.laneLen ?_)
  rw [cellMajor_size, List.length_replicate]
  simp only [hcons, List.zipIdx_cons, List.map_cons, List.headD_cons, List.length_zipWith,
    List.length_append, List.length_replicate, LeanPcs.Prover.laneMaskWeight, hmask,
    List.length_map,
    List.length_zipIdx, List.length_cons, hlen first (by simp [hcons])]
  have hothers : others.length + 1 = 2 ^ level.fold := by rw [← hcount, hcons, List.length_cons]
  rw [hothers, Nat.min_eq_left
    (by unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen; omega)]

/-- The code switch of the model returns lane weights that fit the next level. -/
private theorem allRet_codeSwitch (level next : Level) (folded : Array E × Array E)
    (randomness : LeanPcs.Prover.SwitchRandomness) :
    Script.AllRet (fun result : List (List E) × List (List E) ↦ WeightsFit next fun _ ↦ result.2)
      (Model.Prover.codeSwitch level next folded randomness) := by
  simp only [Model.Prover.codeSwitch]
  repeat refine Script.allRet_bind_of_forall (fun _ ↦ ?_) _
  exact laneWeights_fits next _

/-- **The code switch** of the statement is that of the model, for a weight of `laneLen` cells and
coins that fit the next level. -/
private theorem codeSwitch_eq (level next : Level) (folded : Array E × Array E)
    (randomness : LeanPcs.Prover.SwitchRandomness) (hweight : folded.1.size = level.laneLen)
    (hlog : level.logLaneLen ≤ level.logDomain) (hlogNext : next.logLaneLen ≤ next.logDomain)
    (hfits : RandomnessFits next randomness.nextRandomness)
    (hmask : randomness.baseCaseMask = [] ∨ randomness.baseCaseMask.length = next.laneLen) :
    LeanPcs.Prover.codeSwitch level next folded randomness =
      Model.Prover.codeSwitch level next folded randomness := by
  obtain ⟨weight, foldedLane⟩ := folded
  have hlanes : ∀ lane ∈ Model.Prover.levelLanes next (foldedLane.toList ++ randomness.pad).toArray
      randomness.nextRandomness ++ (if randomness.baseCaseMask = [] then [] else
        [randomness.baseCaseMask]), lane.length = next.laneLen := by
    intro lane hl
    rcases List.mem_append.1 hl with hl | hl
    · exact levelLanes_length next _ hfits lane hl
    · split_ifs at hl with hg
      · simp at hl
      · rw [List.mem_singleton.1 hl]
        exact hmask.resolve_left hg
  simp only [LeanPcs.Prover.codeSwitch, Model.Prover.codeSwitch, levelLanes_eq,
    encodeNext_eq next _ _ hlanes hlogNext, laneWeights_eq]
  refine Script.AllRet.bind_congr (fun _ _ ↦ ?_) _ (Script.allRet_true _)
  refine Script.AllRet.bind_congr (fun oodPoint hood ↦ ?_) _ (allRet_sampleN _)
  simp only [messageWeight_eq level weight.toList oodPoint (by simpa using hweight) hood hlog]

/-- **A level and every level after it**: the program of the statement is that of the model, for
levels with the facts of `LadderRoom`, mask weights of `p` cells, coins that fit the levels and
claim weights that fit the first level. -/
private theorem whirLevels_eq (level : Level) :
    ∀ (rest : List Level) (coins : List LeanPcs.Prover.SwitchRandomness) (lanes : List (List E))
      (g : List E) (weightsOf : E → List (List E)), LadderRoom (level :: rest) →
      (∀ l ∈ level :: rest, ∀ sum, (maskWeight l.maskLen sum).length = l.maskLen) →
      CoinsFit (level :: rest) coins → WeightsFit level weightsOf →
      LeanPcs.Prover.whirLevels (level :: rest) coins lanes g weightsOf =
        Model.Prover.whirLevels (level :: rest) coins lanes g weightsOf
  | [], _, _, _, _, _, _, _, _ => by simp only [LeanPcs.Prover.whirLevels, Model.Prover.whirLevels]
  | _ :: _, [], _, _, _, _, _, _, _ => by
    simp only [LeanPcs.Prover.whirLevels, Model.Prover.whirLevels]
  | next :: rest, randomness :: coins, lanes, g, weightsOf, hroom, hmask, hcoins, hweights => by
    simp only [CoinsFit] at hcoins
    obtain ⟨hfits, hg, hcoins⟩ := hcoins
    simp only [LeanPcs.Prover.whirLevels, Model.Prover.whirLevels]
    refine Script.AllRet.bind_congr (fun folded hfolded ↦ ?_) _
      (allRet_sumcheckRounds level lanes (hmask level (by simp)) hweights)
    rw [codeSwitch_eq level next folded randomness hfolded (hroom.mem (by simp)).2.2
      (hroom.mem (by simp)).2.2 hfits hg]
    refine Script.AllRet.bind_congr (fun result hresult ↦ ?_) _
      (allRet_codeSwitch level next folded randomness)
    obtain ⟨nextLanes, weights⟩ := result
    exact whirLevels_eq next rest coins nextLanes randomness.baseCaseMask (fun _ ↦ weights)
      hroom.tail (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl)) hcoins hresult

/-- **The prover's program of the opening** of the statement is that of the model. -/
private theorem proveWhir_eq (levels : List Level) (lanes : List (List K)) (claims : List
    (List E × E))
    (coins : List LeanPcs.Prover.SwitchRandomness) (hroom : LadderRoom levels)
    (hmask : ∀ l ∈ levels, ∀ sum, (maskWeight l.maskLen sum).length = l.maskLen)
    (hcoins : CoinsFit levels coins) :
    LeanPcs.Prover.proveWhir levels lanes claims coins =
      Model.Prover.proveWhir levels lanes claims coins := by
  cases levels with
  | nil => rfl
  | cons first rest =>
    exact whirLevels_eq first rest coins (lanes.map (·.map ofK)) []
      (fun epsilon ↦ (Model.inputClaim first claims epsilon).weights) hroom hmask hcoins
      (laneWeights_fits first _)

/-! ## `prove` and the experiments -/

/-- **The verifier's programs of the opening agree**: on a valid shape, at out-of-domain points of
`n` coordinates, the program of the statement (`LeanPcs.verifyWhir`) is that of the model. -/
def WhirAgrees : Prop :=
  ∀ (shape : Shape) (levels : List Level), ladder shape.n shape.logInvRate = some levels →
    ∀ (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E),
      oodPoints.1.length = shape.n → oodPoints.2.length = shape.n →
        LeanPcs.verifyWhir levels (inputClaims commitment claim oodPoints) =
          Model.verifyWhir shape commitment claim oodPoints

/-- **The opening** of the statement is that of the model, in the model of the random permutation,
for coins that fit the levels. -/
private theorem prove_eq (hwhir : WhirAgrees) {Q : Type} {A : Q → Type}
    (π : KeccakState → Rpm.Free Q A KeccakState) {shape : Shape}
    (committed : LeanPcs.Prover.Committed shape) (point : Vector E shape.n)
    (coins : List LeanPcs.Prover.SwitchRandomness) (fuel : Nat)
    (hcoins : CoinsFit (zkLevels shape.n shape.logInvRate) coins) :
    LeanPcs.Prover.prove π committed point coins fuel =
      Model.Prover.prove π committed point coins fuel := by
  have hladder := ladder_eq shape.n shape.logInvRate
  unfold LeanPcs.Prover.prove Model.Prover.prove
  by_cases hv : shape.Valid
  · have hv' : Shape.Valid ⟨shape.n, shape.logInvRate⟩ := hv
    simp only [hv', ↓reduceIte] at hladder
    simp only [hv, ↓reduceIte, hladder]
    rcases hz : zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
    · rfl
    · rw [hz] at hladder hcoins
      obtain ⟨-, hroom⟩ := ladder_room hladder
      have hmask : ∀ l ∈ first :: rest, ∀ sum, (maskWeight l.maskLen sum).length = l.maskLen :=
        fun l hl sum ↦ length_maskWeight_of_zkLevels hv' (hz ▸ hl) sum
      refine (allRet_oodPointsWith π shape _).bind_congr fun oodPoints hood ↦ ?_
      obtain ⟨z0, z1⟩ := oodPoints
      rw [hwhir shape (first :: rest) hladder _ _ (z0, z1) hood.1 hood.2,
        proveWhir_eq _ _ _ _ hroom hmask hcoins, levelLanes_eq]
      rfl
  · have hv' : ¬ Shape.Valid ⟨shape.n, shape.logInvRate⟩ := hv
    simp only [hv', ↓reduceIte] at hladder
    simp only [hv, ↓reduceIte, hladder]

/-- **The honest commitment** of the statement is that of the model. -/
theorem honestCommit_eq (choice : CompletenessChoice) :
    LeanPcs.honestCommit choice = Model.Prover.honestCommit choice := by
  unfold LeanPcs.honestCommit Model.Prover.honestCommit
  rw [sampleCommitRandomness_eq]
  exact (allRet_sampleCommitRandomness choice.shape).toComp.bind_congr fun randomness h ↦
    commit_eq _ _ _ _ h

/-- **The honest opening** of the statement is that of the model. -/
theorem honestOpen_eq (hwhir : WhirAgrees) {shape : Shape}
    (committed : Option (LeanPcs.Prover.Committed shape)) (point : Vector E shape.n) :
    LeanPcs.honestOpen committed point = Model.Prover.honestOpen committed point := by
  cases committed with
  | none => rfl
  | some committed =>
    simp only [LeanPcs.honestOpen, Model.Prover.honestOpen]
    rw [sampleProveRandomness_eq]
    exact (allRet_sampleProveRandomness shape).toComp.bind_congr fun coins h ↦
      prove_eq hwhir _ _ _ _ _ h

end LeanPcs.Model

end
