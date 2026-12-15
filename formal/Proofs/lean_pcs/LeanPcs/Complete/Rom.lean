/-
  LeanPcs.Complete.Rom

  The honest opening, run against the random oracles, passes its guards but with the probability
  of a failed proof of work or of a zero challenge.
-/

module

public import LeanPcs.Complete.Replay
public import LeanPcs.Sound.EndToEnd.Rom
public import LeanVM.Protocol.Compile.Rom.Complete
public import LeanVM.Protocol.Compile.Rom.Prover
public import LeanVM.Protocol.WithHashBridge
import LeanVM.Prover.Refine

/-!
# The guards against the random oracles

The honest opening gives no proof where a nonce search finds no nonce below the fuel, or where
every pad weight `β` of a code switch is zero (`Model.Prover.prove`). Over a hash `H` and a
permutation `F` of their own, `openCheck` says whether it passes these two guards. Against the
random oracles each fresh answer of `F` fails a proof of work of `17` bits as leanVM's argument says
(`Rom.powPot`), and gives the challenge `0` with probability `1 / |E|` (`zeroPot`).

* `Prover.runFromWithHash`: `Prover.runFrom` over a hash of its own.
* `openCheck`: the guards of `Model.Prover.prove` over a hash and a permutation of their own.
* `Paths`: each grind of a program asks at most `bits` bits, and each result relates to the
  challenges on its way. `paths_verifyWhir`: an all-zero group of pad weights of
  `verifyWhir` was sampled.
* `prEvent_romExperiment_le_pot`: an adversary then a computation that rejects only where the
  log has a failed proof of work or a zero challenge.
* `prEvent_romExperiment_checkV_le`: an adversary then `openCheck` on its output (`checkV`) fails
  with probability at most `(QA + QV) ((1 - 2^-17)^(2^25) + 1 / |E|)`.
-/

namespace LeanPcs.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

section Hash

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- **The prover's program `S` against the verifier's program `P` over the hash `H`** beside the
permutation `F` (`Prover.runFrom`, as the stock `runFromWithHash`). -/
def runFromWithHash (fuel : Nat) {α β : Type} :
    PcsProgram α → Option (Script β) → Sponge → List (Tree × Nat) → m (Option Bytes)
  | .ret _, _, _, _ => pure (some [])
  | .fail, _, _, _ => pure (some [])
  | .read k, S, sp, cs => do
    let sp' ← Compile.absorb F sp (Script.msgOf S) dsObserve
    let r ← LeanPcs.Prover.runFromWithHash fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (r.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, cs => do
    let r ← squeeze F sp
    LeanPcs.Prover.runFromWithHash fuel (k r.1) (Script.afterSample r.1 S) r.2 cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceM F bits sp fuel with
    | none => pure none
    | some n => do
      let r ← absorbNonce F sp n
      let t ← LeanPcs.Prover.runFromWithHash fuel k (Script.afterGrind S) r.2 cs
      pure (t.map (n.toBytes ++ ·))
  | .commit ht _ row k, S, sp, cs => do
    let tree ← buildTreeWithHash H ht (Script.wordOf S)
    let sp0 ← Compile.absorb F sp (digestHalves tree.root).1 dsObserve
    let sp1 ← Compile.absorb F sp0 (digestHalves tree.root).2 dsObserve
    let r ← LeanPcs.Prover.runFromWithHash fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (r.map (digestBytes tree.root ++ ·))
  | .query i ps _ k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      let r ← LeanPcs.Prover.runFromWithHash fuel (k rows) (Script.afterQuery rows S) sp cs
      let rowTree := { tree with word := fun q ↦ (tree.word q).take row }
      pure (r.map (· ++ rowTree.openingBytes row ps))

end Hash

/-- **`runFrom` over `π` is `runFromWithHash`** at Keccak-256 over `π` (the stock
`runFrom_eq_withHash`). -/
theorem runFrom_eq_withHash {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    (fuel : Nat) {α β : Type} (P : PcsProgram α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × Nat)),
      runFrom F fuel P S sp cs = runFromWithHash (keccak256With F) F fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]
  | sample k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]
  | grind bits k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]; rfl
  | commit ht w row k ih =>
    intro S sp cs; simp only [runFrom, runFromWithHash, ih, buildTreeM_eq_withHash]
  | query i ps c k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]; rfl

end

end LeanPcs.Prover

namespace LeanPcs.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Verifier LeanPcs LeanPcs.Prover
open LeanVM.Prover
open LeanPcs.Zk (LanesFit)
open LeanVM (KeccakCalls callKeccak256 callKeccakF1600)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The guards over a hash of their own -/

section Hash

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- **Does the honest opening pass its guards**, over the hash `H` and the permutation `F`
(`Model.Prover.prove`)? It is false where a grind finds no nonce below `fuel`, and where the replay
of the proof reads a code switch whose pad weights `β` are all zero. It is true out of scope and
where the replay rejects. -/
def openCheck {shape : Shape} (s : Committed shape) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : Nat) : m Bool :=
  if shape.Valid then
    match Model.zkLevels shape.n shape.logInvRate with
    | [] => pure true
    | levels@(first :: _) => do
      let claim := s.claimAt point
      let oodPoints ← Sound.oodPointsWithHash H shape s.commitment.root
      let seed ← Sound.claimSeedWithHash H F shape s.commitment claim
      let verifier := Model.verifyWhir shape s.commitment claim oodPoints
      let claims := [(point.toList, claim.value), (oodPoints.1, s.commitment.oodValues.1),
        (oodPoints.2, s.commitment.oodValues.2)]
      let prover := Model.Prover.proveWhir levels
        (Model.Prover.levelLanes first s.words.toArray s.randomness) claims coins
      match ← Prover.runFromWithHash H F fuel verifier (some prover) ⟨seed, [], none⟩
          [(s.tree, shape.lanes)] with
      | none => pure false
      | some proof =>
        let roots := [(s.commitment.root, first.logDomain, shape.lanes, shape.lanes)]
        match ← PcsProgram.runWithHash H F verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
        | some (betas, _) => pure (betas.all (·.any (· ≠ 0)))
        | none => pure true
  else pure true

end Hash


/-! ## The paths of a program -/

section Paths

variable (bits : Nat)

/-- **Each path of the stock program `P`** asks at most `bits` bits at each grind, and its
challenges `t` and its result `a` have `R t a`. -/
def StockPaths {α : Type} : VerifierProgram α → (List E → α → Prop) → Prop
  | .ret a, R => R [] a
  | .fail, _ => True
  | .read k, R => ∀ x, StockPaths (k x) R
  | .sample k, R => ∀ c, StockPaths (k c) fun t a ↦ R (c :: t) a
  | .grind b k, R => b ≤ bits ∧ StockPaths k R
  | .commit _ _ _ k, R => StockPaths k R
  | .query _ _ k, R => ∀ rows, StockPaths (k rows) R

/-- **Each path of `P`** asks at most `bits` bits at each grind, and its challenges `t` and its
result `a` have `R t a`. -/
def Paths {α : Type} : PcsProgram α → (List E → α → Prop) → Prop
  | .ret a, R => R [] a
  | .fail, _ => True
  | .read k, R => ∀ x, Paths (k x) R
  | .sample k, R => ∀ c, Paths (k c) fun t a ↦ R (c :: t) a
  | .grind b k, R => b ≤ bits ∧ Paths k R
  | .commit _ _ _ k, R => Paths k R
  | .query _ _ _ k, R => ∀ rows, Paths (k rows) R

variable {bits}

theorem stockPaths_mono {α : Type} (P : VerifierProgram α) :
    ∀ {R R' : List E → α → Prop}, StockPaths bits P R → (∀ t a, R t a → R' t a) →
      StockPaths bits P R' := by
  induction P with
  | ret a => exact fun h hR ↦ hR _ _ h
  | fail => exact fun _ _ ↦ trivial
  | read k ih => exact fun h hR x ↦ ih x (h x) hR
  | sample k ih => exact fun h hR c ↦ ih c (h c) fun t a ↦ hR (c :: t) a
  | grind b k ih => exact fun h hR ↦ ⟨h.1, ih h.2 hR⟩
  | commit ht w r k ih => exact fun h hR ↦ ih h hR
  | query i ps k ih => exact fun h hR rows ↦ ih rows (h rows) hR

theorem stockPaths_bind {α γ : Type} (P : VerifierProgram α) :
    ∀ {f : α → VerifierProgram γ} {R : List E → γ → Prop},
      StockPaths bits P (fun t a ↦ StockPaths bits (f a) fun u b ↦ R (t ++ u) b) →
        StockPaths bits (P >>= f) R := by
  show ∀ {f : α → VerifierProgram γ} {R : List E → γ → Prop}, _ → StockPaths bits (P.bind f) R
  induction P with
  | ret a => exact fun h ↦ h
  | fail => exact fun _ ↦ trivial
  | read k ih => exact fun h x ↦ ih x (h x)
  | sample k ih => exact fun h c ↦ ih c (h c)
  | grind b k ih => exact fun h ↦ ⟨h.1, ih h.2⟩
  | commit ht w r k ih => exact fun h ↦ ih h
  | query i ps k ih => exact fun h rows ↦ ih rows (h rows)

theorem stockPaths_sampleChallenges : ∀ n : Nat,
    StockPaths bits (VerifierProgram.sampleChallenges n) fun t a ↦ t = a ∧ t.length = n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => stockPaths_bind _ fun c ↦ stockPaths_bind _ (stockPaths_mono _
      (stockPaths_sampleChallenges n) fun t a ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [h2]⟩)

theorem stockPaths_readScalars :
    ∀ n : Nat, StockPaths bits (VerifierProgram.readScalars n) fun _ _ ↦ True
  | 0 => trivial
  | n + 1 => stockPaths_bind _ fun _ ↦ stockPaths_bind _ (stockPaths_mono _
      (stockPaths_readScalars n) fun _ _ _ ↦ trivial)

theorem stockPaths_grind {b : Nat} (hb : b ≤ bits) :
    StockPaths bits (VerifierProgram.grindProofOfWork b) fun _ _ ↦ True := by
  unfold VerifierProgram.grindProofOfWork
  split
  · trivial
  · exact ⟨hb, trivial⟩

theorem stockPaths_sumcheck (count : Nat) : ∀ (l : List (Option E)) (c : E),
    StockPaths bits (sumcheck c count l) fun _ _ ↦ True
  | [], _ => trivial
  | e :: l, c => by
    refine stockPaths_bind _ (stockPaths_mono (R := fun _ _ ↦ True) _ ?_ fun _ _ _ ↦
      stockPaths_bind _ fun _ ↦
      stockPaths_bind _ (stockPaths_mono _ (stockPaths_sumcheck count l _) fun _ _ _ ↦ trivial))
    cases e
    · exact stockPaths_bind _ fun _ ↦ stockPaths_bind _ (stockPaths_mono _
        (stockPaths_readScalars _) fun _ _ _ ↦ trivial)
    · exact stockPaths_bind _ (stockPaths_mono _ (stockPaths_readScalars _) fun _ _ _ ↦ trivial)

theorem stockPaths_sampleQueriesAux (depth : Nat) : ∀ fuel remaining : Nat,
    StockPaths bits (sampleQueriesAux depth fuel remaining) fun _ _ ↦ True
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · trivial
    · exact stockPaths_bind _ fun _ ↦ stockPaths_bind _ (stockPaths_mono _
        (stockPaths_sampleQueriesAux depth fuel _) fun _ _ _ ↦ trivial)

theorem paths_lift {α : Type} (P : VerifierProgram α) :
    ∀ {R : List E → α → Prop}, StockPaths bits P R → Paths bits (PcsProgram.lift P) R := by
  induction P with
  | ret a => exact fun h ↦ h
  | fail => exact fun _ ↦ trivial
  | read k ih => exact fun h x ↦ ih x (h x)
  | sample k ih => exact fun h c ↦ ih c (h c)
  | grind b k ih => exact fun h ↦ ⟨h.1, ih h.2⟩
  | commit ht w r k ih => exact fun h ↦ ih h
  | query i ps k ih => exact fun h rows ↦ ih rows (h rows)

theorem paths_mono {α : Type} (P : PcsProgram α) : ∀ {R R' : List E → α → Prop},
    Paths bits P R → (∀ t a, R t a → R' t a) → Paths bits P R' := by
  induction P with
  | ret a => exact fun h hR ↦ hR _ _ h
  | fail => exact fun _ _ ↦ trivial
  | read k ih => exact fun h hR x ↦ ih x (h x) hR
  | sample k ih => exact fun h hR c ↦ ih c (h c) fun t a ↦ hR (c :: t) a
  | grind b k ih => exact fun h hR ↦ ⟨h.1, ih h.2 hR⟩
  | commit ht w r k ih => exact fun h hR ↦ ih h hR
  | query i ps c k ih => exact fun h hR rows ↦ ih rows (h rows) hR

theorem paths_bind {α γ : Type} (P : PcsProgram α) : ∀ {f : α → PcsProgram γ}
    {R : List E → γ → Prop}, Paths bits P (fun t a ↦ Paths bits (f a) fun u b ↦ R (t ++ u) b) →
      Paths bits (P >>= f) R := by
  show ∀ {f : α → PcsProgram γ} {R : List E → γ → Prop}, _ → Paths bits (P.bind f) R
  induction P with
  | ret a => exact fun h ↦ h
  | fail => exact fun _ ↦ trivial
  | read k ih => exact fun h x ↦ ih x (h x)
  | sample k ih => exact fun h c ↦ ih c (h c)
  | grind b k ih => exact fun h ↦ ⟨h.1, ih h.2⟩
  | commit ht w r k ih => exact fun h ↦ ih h
  | query i ps c k ih => exact fun h rows ↦ ih rows (h rows)

theorem paths_rounds (level : Level) (claimOf : E → Model.Claim) :
    Paths bits (Model.rounds level claimOf) fun _ _ ↦ True :=
  paths_bind _ fun _ ↦ paths_bind _ fun _ ↦ paths_bind _ (paths_mono _
    (paths_lift _ (stockPaths_sumcheck _ _ _)) fun _ _ _ ↦ trivial)

theorem paths_codeSwitch (hb : Whir.queryGrindingBits ≤ bits) (index : Nat)
    (level next : Level) (folded : Model.Folded) :
    Paths bits (Model.codeSwitch index level next folded) fun t r ↦
      r.2.length = level.padLen ∧ ∀ b ∈ r.2, b ∈ t := by
  refine paths_bind _ (paths_lift _ ?_)
  refine paths_bind _ (paths_mono _ (paths_lift _ (stockPaths_sampleChallenges _))
    fun t1 _ _ ↦ ?_)
  refine paths_bind _ (paths_mono _ (paths_lift _ (stockPaths_sampleChallenges _))
    fun t2 betas ⟨h2, h2'⟩ ↦ ?_)
  refine paths_bind _ fun _ ↦ paths_bind _ (paths_mono _ (paths_lift _ (stockPaths_grind hb))
    fun _ _ _ ↦ ?_)
  refine paths_bind _ (paths_mono _ (paths_lift _ (stockPaths_sampleQueriesAux _ _ _))
    fun _ _ _ ↦ ?_)
  refine paths_bind _ fun _ ↦ fun _ ↦ ?_
  subst h2
  refine ⟨h2', fun b hb ↦ ?_⟩
  simp [hb]

theorem paths_baseCase (hb : Whir.queryGrindingBits ≤ bits) (index : Nat)
    (level : Level) (folded : Model.Folded) :
    Paths bits (Model.baseCase index level folded) fun _ _ ↦ True := by
  refine paths_bind _ fun _ ↦ paths_bind _ fun _ ↦ paths_bind _ (paths_mono _
    (paths_lift _ (stockPaths_readScalars _)) fun _ _ _ ↦ ?_)
  refine paths_bind _ (paths_mono _ (paths_lift _ (stockPaths_grind hb)) fun _ _ _ ↦ ?_)
  refine paths_bind _ (paths_mono _ (paths_lift _ (stockPaths_sampleQueriesAux _ _ _))
    fun _ _ _ ↦ ?_)
  refine paths_bind _ (paths_mono _ (paths_lift _ (stockPaths_sumcheck _ _ _)) fun _ _ _ ↦ ?_)
  refine paths_bind _ (paths_lift _ ?_)
  unfold VerifierProgram.require
  split
  · exact fun _ ↦ trivial
  · trivial

theorem paths_whirLevels (hb : Whir.queryGrindingBits ≤ bits) :
    ∀ (index : Nat) (levels : List Level) (claimOf : E → Model.Claim),
    (∀ l ∈ levels.dropLast, 0 < l.padLen) →
      Paths bits (Model.whirLevels index levels claimOf) fun t betas ↦
        ∀ g ∈ betas, g ≠ [] ∧ ∀ b ∈ g, b ∈ t
  | _, [], _, _ => by unfold Model.whirLevels; trivial
  | index, [level], claimOf, _ => by
    unfold Model.whirLevels
    exact paths_bind _ (paths_mono _ (paths_rounds _ _) fun _ _ _ ↦ paths_bind _
      (paths_mono _ (paths_baseCase hb _ _ _) fun _ _ _ ↦ by simp [Paths]))
  | index, level :: next :: more, claimOf, hpad => by
    have hp : 0 < level.padLen := hpad level (by simp)
    unfold Model.whirLevels
    refine paths_bind _ (paths_mono _ (paths_rounds _ _) fun _ _ _ ↦ ?_)
    refine paths_bind _ (paths_mono _ (paths_codeSwitch hb _ _ _ _) fun t r ⟨hl, hm⟩ ↦ ?_)
    obtain ⟨claim, betas⟩ := r
    refine paths_bind _ (paths_mono _ (paths_whirLevels hb (index + 1)
      (next :: more) _ fun l hl ↦ hpad l (by simp_all)) fun u bs h ↦ ?_)
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨List.ne_nil_of_length_pos (by simp only at hl; omega), fun b hb ↦ by simp [hm b hb]⟩
    · exact ⟨(h g hg).1, fun b hb ↦ by simp [(h g hg).2 b hb]⟩

/-- **An all-zero group of pad weights was sampled.** Each path of `verifyWhir` at a shape in
scope asks at most `17` bits at each grind, and a result with a group of pad weights all zero
comes with a challenge `0`. -/
theorem paths_verifyWhir (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (oodPoints : List E × List E) (hs : shape.Valid) :
    Paths Whir.queryGrindingBits (Model.verifyWhir shape commitment claim oodPoints)
      fun t betas ↦ betas.all (·.any (· ≠ 0)) = false → (0 : E) ∈ t := by
  unfold Model.verifyWhir
  split
  · trivial
  · rename_i levels first rest hl
    refine paths_mono _ (paths_whirLevels le_rfl _ _ _ (hl ▸ pad_pos_of_zkLevels hs))
      fun t betas h hall ↦ ?_
    obtain ⟨g, hg, hz⟩ : ∃ g ∈ betas, g.any (· ≠ 0) = false := by
      simpa using hall
    obtain ⟨hne, hm⟩ := h g hg
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil g hne
    have : b = 0 := by simpa using List.any_eq_false.mp hz b hb
    exact this ▸ hm b hb

end Paths


/-! ## Runs over a log -/

section Option

variable {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState} {bits : Nat}

/-- **A run of the honest prover without a proof has a failed nonce search.** In `Option`, a run
of a program whose grinds ask at most `bits` bits, from a sponge of the honest prover, that gives
no proof has a nonce search of at most `bits` bits at a sponge of the honest prover that finds no
nonce below `fuel`. -/
theorem exists_findNonceM_none (fuel : Nat) {α β : Type} (P : PcsProgram α) :
    ∀ {R : List E → α → Prop} (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × Nat)),
      Paths bits P R → ProverSp sp →
      Prover.runFromWithHash H F fuel P S sp cs = some none →
      ∃ b ≤ bits, ∃ sp', ProverSp sp' ∧ findNonceM F b sp' fuel = some none := by
  induction P with
  | ret a => intro R S sp cs _ _ h; cases h
  | fail => intro R S sp cs _ _ h; cases h
  | read k ih =>
    intro R S sp cs hP hsp h
    simp only [Prover.runFromWithHash] at h
    obtain ⟨sp', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : r = none := by cases r <;> simp_all
    exact ih _ _ _ _ (hP _) (proverSp_absorb hsp ha) hr
  | sample k ih =>
    intro R S sp cs hP hsp h
    simp only [Prover.runFromWithHash] at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ _ _ (hP _) (proverSp_squeeze hsp hr) h
  | grind b k ih =>
    intro R S sp cs hP hsp h
    simp only [Prover.runFromWithHash] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    rcases o with _ | n
    · exact ⟨b, hP.1, sp, hsp, ho⟩
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : t = none := by cases t <;> simp_all
    obtain ⟨-, -, u, -, rfl⟩ := (absorbNonce_option _ _ _ _).mp hr
    exact ih _ _ _ hP.2 ⟨by simp, by simp⟩ ht
  | commit ht w row k ih =>
    intro R S sp cs hP hsp h
    simp only [Prover.runFromWithHash] at h
    obtain ⟨tree, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sp0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sp1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : r = none := by cases r <;> simp_all
    exact ih _ _ _ hP (proverSp_absorb (proverSp_absorb hsp h0) h1) hr
  | query i ps c k ih =>
    intro R S sp cs hP hsp h
    simp only [Prover.runFromWithHash] at h
    split at h
    · cases h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : r = none := by cases r <;> simp_all
    exact ih _ _ _ _ (hP _) hsp hr

/-- **A challenge that an answer of `F` gives.** -/
def Answered (F : KeccakState → Option KeccakState) (c : E) : Prop :=
  ∃ x u, F x = some u ∧ challengeOf u = c

theorem ground_absorb {sp sp' : Sponge} {x : E} {tag : Nat}
    (h : Compile.absorb (m := Option) F sp x tag = some sp') : sp'.ground = sp.ground := by
  rw [absorb_option] at h
  split at h
  · obtain ⟨u, -, rfl⟩ := h
    rfl
  · subst h
    rfl

/-- **The challenges of a replay are answers.** In `Option`, a run of a program from a sponge
whose waiting challenge is an answer of `F` reads a result `a` with `R t a` for challenges `t`
that answers of `F` give, if each path of the program has `R`. -/
theorem exists_paths_runWithHash {α : Type} (P : PcsProgram α) :
    ∀ {R : List E → α → Prop} (s : VerifierProgramState) {a : α} {s' : VerifierProgramState},
      Paths bits P R → (∀ c, s.sponge.ground = some c → Answered F c) →
      PcsProgram.runWithHash H F P s = some (some (a, s')) →
        ∃ t, R t a ∧ ∀ c ∈ t, Answered F c := by
  induction P with
  | ret b =>
    intro R s a s' hP _ h
    simp only [PcsProgram.runWithHash, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨[], hP, by simp⟩
  | fail => intro R s a s' _ _ h; simp [PcsProgram.runWithHash] at h
  | read k ih =>
    intro R s a s' hP hg h
    simp only [PcsProgram.runWithHash] at h
    split at h
    · rename_i x rest hx hgr
      obtain ⟨sp, ha, h⟩ := Option.bind_eq_some_iff.mp h
      exact ih _ _ (hP x) (fun c hc ↦ by simp [ground_absorb ha, hgr] at hc) h
    · simp at h
  | sample k ih =>
    intro R s a s' hP hg h
    simp only [PcsProgram.runWithHash] at h
    obtain ⟨⟨c, sp⟩, hsq, h⟩ := Option.bind_eq_some_iff.mp h
    have hc : Answered F c ∧ sp.ground = none := by
      rcases hgr : s.sponge.ground with _ | c0
      · obtain ⟨u, hu, he⟩ := (squeeze_option F hgr _).mp hsq
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨⟨_, u, hu, rfl⟩, rfl⟩
      · rw [squeeze_ground F hgr] at hsq
        simp only [Option.some.injEq, Prod.mk.injEq] at hsq
        obtain ⟨rfl, rfl⟩ := hsq
        exact ⟨hg _ hgr, rfl⟩
    obtain ⟨t, ht, hall⟩ := ih c _ (hP c) (fun c' hc' ↦ by simp [hc.2] at hc') h
    refine ⟨c :: t, ht, fun c' hc' ↦ ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hc.1
    · exact hall c' hc'
  | grind b k ih =>
    intro R s a s' hP hg h
    simp only [PcsProgram.runWithHash] at h
    split at h
    · obtain ⟨⟨pow, sp⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨sp1, -, u, hu, he⟩ := (absorbNonce_option _ _ _ _).mp hn
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact ih _ hP.2 (fun c hc ↦ by
          simp only [Option.some.injEq] at hc
          exact ⟨_, u, hu, hc⟩) h
      · simp at h
    · simp at h
  | commit ht w row k ih =>
    intro R s a s' hP hg h
    simp only [PcsProgram.runWithHash] at h
    split at h
    · rename_i root rest hr hgr
      obtain ⟨sp0, h0, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨sp1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      exact ih _ hP (fun c hc ↦ by simp [ground_absorb h1, ground_absorb h0, hgr] at hc) h
    · simp at h
  | query i ps c k ih =>
    intro R s a s' hP hg h
    simp only [PcsProgram.runWithHash] at h
    split at h
    · obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · exact ih _ _ (hP _) (by exact hg) h
      · simp at h
    · simp at h

end Option

/-- **A failed nonce search costs a whole proof of work.** If `0 < fuel ≤ 2^64` and a nonce search
of at most `bits` bits at a sponge of the honest prover finds no nonce below `fuel`, with every
permutation answered from the log `ℓ`, the potential of `ℓ` is at least `1`. It is the second half
of `Rom.one_le_powPot_of_look`. -/
theorem one_le_powPot_of_findNonceM {bits fuel b : ℕ} (hfuel : fuel ≤ 2 ^ 64) (hfuel0 : fuel ≠ 0)
    (hbB : b ≤ bits) {ℓ : Log} {sp : Sponge} (hsp : ProverSp sp)
    (hf : findNonceM (lookF ℓ) b sp fuel = some none) : 1 ≤ powPot bits fuel ℓ := by
  have hall' := findNonceM_eq_some_none hf
  have hall : ∀ n < fuel, ∃ r, absorbNonce (lookF ℓ) sp (Compile.nonceOf n) = some r ∧
      passK bits r.2.state = false ∧ r.1 = Keccak.lane r.2.state 3 := fun n hn ↦ by
    obtain ⟨r, hr, hp⟩ := hall' n hn
    obtain ⟨-, -, u, -, hru, hsu, -⟩ := absorbNonce_option' hr
    refine ⟨r, hr, ?_, by rw [hru, hsu]⟩
    by_contra hB
    have := powOk_of_passK hbB (by simpa using hB)
    rw [hru] at hp
    rw [hsu, hp] at this
    cases this
  obtain ⟨κ, hκ, hnon⟩ : ∃ κ : PowKey, KeyOk κ ∧ ∀ n < fuel, ∃ u,
      lookF ℓ (nonceInput κ.1 κ.2 n) = some u ∧ passK bits u = false := by
    by_cases h4 : sp.pending.length = 4
    · obtain ⟨r0, hr0, -⟩ := hall 0 (Nat.pos_of_ne_zero hfuel0)
      obtain ⟨c0, ps0, u0, -, -, -, -, hif⟩ := absorbNonce_option' hr0
      simp only [h4, ↓reduceIte] at hif
      obtain ⟨-, v, hv, -⟩ := hif
      refine ⟨(capOf v, []), ⟨by simp, by simp⟩, fun n hn ↦ ?_⟩
      obtain ⟨r, hr, hp, -⟩ := hall n hn
      obtain ⟨c, ps, u, hu, -, hsu, -, hif⟩ := absorbNonce_option' hr
      simp only [h4, ↓reduceIte] at hif
      obtain ⟨rfl, v', hv', rfl⟩ := hif
      rw [hv] at hv'
      cases hv'
      exact ⟨u, hu, by rw [← hsu]; exact hp⟩
    · refine ⟨(capOf sp.state, sp.pending), ⟨by dsimp only; have := hsp.1; omega, hsp.2⟩,
        fun n hn ↦ ?_⟩
      obtain ⟨r, hr, hp, -⟩ := hall n hn
      obtain ⟨c, ps, u, hu, -, hsu, -, hif⟩ := absorbNonce_option' hr
      simp only [h4, ↓reduceIte] at hif
      obtain ⟨rfl, rfl⟩ := hif
      exact ⟨u, hu, by rw [← hsu]; exact hp⟩
  have hS : ¬ Solved bits fuel ℓ κ := by
    rintro ⟨n, hn, d, hd, hp⟩
    obtain ⟨d', hd', hp'⟩ := hnon n hn
    rw [hd'] at hd
    cases hd
    rw [hp'] at hp
    cases hp
  have hT : (tried fuel ℓ κ).card = fuel := by
    have : tried fuel ℓ κ = Finset.range fuel := by
      refine Finset.filter_true_of_mem fun n hn ↦ ?_
      obtain ⟨d, hd, -⟩ := hnon n (Finset.mem_range.mp hn)
      simp [hd]
    rw [this, Finset.card_range]
  have hterm : powTerm bits fuel ℓ κ = 1 := by
    simp [powTerm, hS, hT]
  have hmem : κ ∈ keys fuel ℓ := by
    obtain ⟨u, hu, -⟩ := hnon 0 (Nat.pos_of_ne_zero hfuel0)
    obtain ⟨i, hi, hei, -⟩ := (lookF_eq_some_iff ℓ _ u).mp hu
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, mem_fIns_of_getElem hi hei,
      keyOf_nonceInput hfuel hκ (Nat.pos_of_ne_zero hfuel0)⟩)
  rw [← hterm]
  exact Finset.single_le_sum (fun _ _ ↦ bot_le) hmem

/-! ## The potential of a zero challenge -/

/-- **The potential of a zero challenge**: `1` once a permutation answer of the log gives the
challenge `0` (`challengeOf`), else `0`. -/
noncomputable def zeroPot (ℓ : Log) : ℝ≥0∞ :=
  if (rightOf ℓ).any (challengeOf ·.2 == 0) then 1 else 0

theorem zeroPot_append_inl (ℓ : Log) (e : Bytes × Digest256) :
    zeroPot (ℓ ++ [.inl e]) = zeroPot ℓ := by
  simp [zeroPot, rightOf]

theorem zeroPot_eq_one {ℓ : Log} {x u : KeccakState} (hu : lookF ℓ x = some u)
    (hz : challengeOf u = 0) : zeroPot ℓ = 1 := by
  obtain ⟨i, hi, hei, -⟩ := (lookF_eq_some_iff ℓ _ u).mp hu
  have hm : (x, u) ∈ rightOf ℓ := List.mem_filterMap.mpr ⟨_, hei ▸ List.getElem_mem hi, rfl⟩
  rw [zeroPot, ite_eq_left (List.any_eq_true.mpr ⟨_, hm, by simp [hz]⟩)]

/-- **A fresh answer gives the challenge `0` with probability `1 / |E|`**
(`sum_challengeOf_div`). -/
theorem zeroPot_stepF (ℓ : Log) (t : KeccakState) :
    (∑ u, zeroPot (ℓ ++ [.inr (t, u)])) / Fintype.card KeccakState ≤
      zeroPot ℓ + (Fintype.card E : ℝ≥0∞)⁻¹ := by
  classical
  have hcard : (Fintype.card KeccakState : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have happ : ∀ u, (rightOf (ℓ ++ [.inr (t, u)])).any (challengeOf ·.2 == 0) =
      ((rightOf ℓ).any (challengeOf ·.2 == 0) || challengeOf u == 0) := fun u ↦ by
    simp [rightOf]
  by_cases h : (rightOf ℓ).any (challengeOf ·.2 == 0) = true
  · have h1 : ∀ u, zeroPot (ℓ ++ [.inr (t, u)]) = 1 := fun u ↦ by
      rw [zeroPot, happ, h, Bool.true_or, ite_eq_left rfl]
    have hs : (∑ u : KeccakState, zeroPot (ℓ ++ [.inr (t, u)])) = Fintype.card KeccakState := by
      simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hs, ENNReal.div_self hcard (ENNReal.natCast_ne_top _), zeroPot, ite_eq_left h]
    exact le_self_add
  · have h1 : ∀ u, zeroPot (ℓ ++ [.inr (t, u)]) = if challengeOf u = 0 then 1 else 0 := by
      intro u
      rw [zeroPot, happ, Bool.eq_false_iff.mpr h, Bool.false_or]
      by_cases hu : challengeOf u = 0 <;> simp [hu]
    simp only [h1]
    rw [sum_challengeOf_div (fun c ↦ if c = 0 then 1 else 0), Finset.sum_ite_eq' Finset.univ 0,
      ite_eq_left (Finset.mem_univ _), zeroPot, ite_eq_right h, zero_add, one_div]

/-- A run of an adversary then a computation against the logged oracles, from any log: with every
query answered from the final log, the adversary outputs its output and the computation its
verdict (leanVM's, private there). -/
private theorem look_of_mem_support {α : Type} {A : OracleComp KeccakCalls α}
    {V : α → OracleComp KeccakCalls Bool} {ℓ₀ : Log} {z : (α × Bool) × Log}
    (hz : z ∈ support ((simulateQ loggedRO (A >>= fun a ↦ (a, ·) <$> V a)).run ℓ₀)) :
    simulateQ (lookImpl z.2) A = some z.1.1 ∧ simulateQ (lookImpl z.2) (V z.1.1) = some z.1.2 := by
  have h := (simulateQ_look_of_mem_support _ ℓ₀ z hz).2 z.2 (List.prefix_refl _)
  rw [simulateQ_bind] at h
  obtain ⟨a, hA, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.mp h
  rw [← hab]
  exact ⟨hA, hb⟩

/-- **The potential bound, for an adversary then a computation** (leanVM's
`prEvent_romExperiment_le_powPot` with the zero challenges). For `bits ≤ 64` and a fuel of at most
`2^64`: if on every log on which the adversary `A` outputs `a` and the computation `V a` rejects,
the log has a failed proof of work or a zero challenge (`powPot + zeroPot ≥ 1`), then `V` rejects
with probability at most `Q ((1 - 2^-bits)^fuel + 1 / |E|)`, `Q` the queries of `A` and `V`
together. -/
theorem prEvent_romExperiment_le_pot {α : Type} {bits fuel : ℕ} (hb : bits ≤ 64)
    (hfuel : fuel ≤ 2 ^ 64) (A : OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool)
    {QA QV : ℕ} (hA : IsTotalQueryBound A QA) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (hE : ∀ ℓ a, simulateQ (lookImpl ℓ) A = some a →
      simulateQ (lookImpl ℓ) (V a) = some false → 1 ≤ powPot bits fuel ℓ + zeroPot ℓ) :
    Pr{let z ← romExperiment A V}[z.1.2 = false] ≤
      ((QA + QV : ℕ) : ℝ≥0∞) * (missProb bits ^ fuel + (Fintype.card E : ℝ≥0∞)⁻¹) := by
  rw [prEvent_romExperiment_eq_logExperiment _ _ fun r _ ↦ r.2 = false]
  have hstep : LogFreshStepBound (fun ℓ ↦ powPot bits fuel ℓ + zeroPot ℓ)
      (missProb bits ^ fuel + (Fintype.card E : ℝ≥0∞)⁻¹) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ x _ ↦ ?_, fun ℓ s hs' ↦ ?_⟩
    · simp only [powPot_append_inl, zeroPot_append_inl]
      exact (avg_le_of_le fun _ ↦ le_rfl).trans le_self_add
    · rw [Finset.sum_add_distrib, ENNReal.add_div, add_add_add_comm]
      exact add_le_add (powPot_stepF hb hfuel ((lookR_eq_none_iff ℓ s).mpr hs'))
        (zeroPot_stepF ℓ s)
  have h := prEvent_run_loggedRO_le_of_freshStepBound hstep _ (QA + QV)
    (isTotalQueryBound_bind hA fun a ↦ (isQueryBound_map_iff (V a) _ QV _ _).mpr (hV a)) []
    (fun (r : α × Bool) _ ↦ r.2 = false) fun z hz hev ↦ by
      obtain ⟨hA', hV'⟩ := look_of_mem_support hz
      exact hE _ _ hA' (hev ▸ hV')
  rw [powPot_nil, zeroPot, ite_eq_right (by simp [rightOf]), add_zero, zero_add] at h
  exact h


/-! ## Against the random oracles -/

section Simulate

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

theorem simulateQ_runFromWithHash (fuel : Nat) {α β : Type} (P : PcsProgram α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × Nat)),
      simulateQ impl (Prover.runFromWithHash callKeccak256 callKeccakF1600 fuel P S sp cs) =
        Prover.runFromWithHash (implH impl) (implF impl) fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; simp [Prover.runFromWithHash]
  | fail => intro S sp cs; simp [Prover.runFromWithHash]
  | read k ih =>
    intro S sp cs
    simp only [Prover.runFromWithHash, simulateQ_bind, simulateQ_absorb, simulateQ_pure, ih]
  | sample k ih =>
    intro S sp cs
    simp only [Prover.runFromWithHash, simulateQ_bind, simulateQ_squeeze, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [Prover.runFromWithHash, simulateQ_bind, simulateQ_findNonceM]
    congr 1; funext o
    rcases o with _ | n
    · simp
    · simp only [simulateQ_bind, simulateQ_absorbNonce, simulateQ_pure, ih]
  | commit ht w row k ih =>
    intro S sp cs
    simp only [Prover.runFromWithHash, simulateQ_bind, simulateQ_buildTreeM, simulateQ_absorb,
      simulateQ_pure, ih]
  | query i ps c k ih =>
    intro S sp cs
    simp only [Prover.runFromWithHash]
    split
    · simp
    · simp only [simulateQ_bind, simulateQ_pure, ih]

theorem simulateQ_openCheck {shape : Shape} (s : Committed shape)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : Nat) :
    simulateQ impl (openCheck callKeccak256 callKeccakF1600 s point coins fuel) =
      openCheck (implH impl) (implF impl) s point coins fuel := by
  unfold openCheck
  split
  · split
    · simp
    · simp only [simulateQ_bind, Sound.simulateQ_oodPointsWithHash,
        Sound.simulateQ_claimSeedWithHash, simulateQ_runFromWithHash]
      refine bind_congr fun z ↦ bind_congr fun seed ↦ bind_congr fun o ↦ ?_
      rcases o with _ | proof
      · simp
      · simp only [simulateQ_bind, Sound.simulateQ_pcsRunWithHash]
        refine bind_congr fun y ↦ ?_
        rcases y with _ | ⟨betas, st⟩ <;> simp
  · simp

end Simulate

/-- What the opening reads: the shape, the committed state, the point and the coins of the code
switches. -/
abbrev OpenInput : Type :=
  (shape : Shape) × Committed shape × Vector E shape.n × List SwitchRandomness

/-- **Does the honest opening pass its guards** against the random oracles, at `2^25` nonces per
grind? It is `true` without an input. -/
def checkV : Option OpenInput → OracleComp KeccakCalls Bool
  | some x => openCheck callKeccak256 callKeccakF1600 x.2.1 x.2.2.1 x.2.2.2 (2 ^ 25)
  | none => pure true

/-- **A tripped guard over a log costs a proof of work or a zero challenge.** With every query
answered from the log `ℓ`, if `openCheck` is false then the log has a failed proof of work of
`17` bits at `2^25` nonces, or an answer whose challenge is `0`. -/
theorem one_le_pot_of_checkV {ℓ : Log} (o : Option OpenInput)
    (h : simulateQ (lookImpl ℓ) (checkV o) = some false) :
    1 ≤ powPot Whir.queryGrindingBits (2 ^ 25) ℓ + zeroPot ℓ := by
  rcases o with _ | ⟨shape, s, point, coins⟩
  · simp [checkV] at h
  simp only [checkV, simulateQ_openCheck] at h
  unfold openCheck at h
  split at h
  swap
  · simp at h
  rename_i hv
  split at h
  · simp at h
  rename_i levels first rest hl
  obtain ⟨oodPoints, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨seed, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
  have hP := paths_verifyWhir shape s.commitment (s.claimAt point) oodPoints hv
  rcases o with _ | proof
  · obtain ⟨b, hb, sp, hsp, hf⟩ := exists_findNonceM_none _ _ _ _ _ hP ⟨by simp, by simp⟩ ho
    exact (one_le_powPot_of_findNonceM (by norm_num) (by norm_num) hb hsp hf).trans le_self_add
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  rcases y with _ | ⟨betas, st⟩
  · simp at h
  simp only [pure, Option.some.injEq] at h
  obtain ⟨t, ht, hall⟩ := exists_paths_runWithHash _ _ hP (fun c hc ↦ by simp at hc) hy
  obtain ⟨x, u, hu, hz⟩ := hall 0 (ht h)
  rw [zeroPot_eq_one hu hz]
  exact le_add_self

/-- **The guards against the random oracles.** An adversary `A` of `QA` queries, then `checkV`
of `QV` queries on its output. The opening fails a guard with probability at most
`(QA + QV) ((1 - 2^-17)^(2^25) + 1 / |E|)`. -/
theorem prEvent_romExperiment_checkV_le
    (A : OracleComp KeccakCalls (Option OpenInput)) {QA QV : ℕ} (hA : IsTotalQueryBound A QA)
    (hV : ∀ o, IsTotalQueryBound (checkV o) QV) :
    Pr{let z ← romExperiment A checkV}[z.1.2 = false] ≤
      ((QA + QV : ℕ) : ℝ≥0∞) *
        (missProb Whir.queryGrindingBits ^ (2 ^ 25) + (Fintype.card E : ℝ≥0∞)⁻¹) :=
  prEvent_romExperiment_le_pot (by decide) (by norm_num) A _ hA hV fun _ o _ h ↦
    one_le_pot_of_checkV o h

end

end LeanPcs.Complete
