/-
  LeanPcs.Sound.EndToEnd.Rom

  The leanPCS verifier with Keccak-256 and Keccak-f as two oracles, and its acceptance on a query
  cache as the acceptance of the stock verifier of a statement.
-/

module

public import LeanPcs.Sound.EndToEnd.Statements
public import LeanPcs.Bridge.Verifier
public import LeanVM.Protocol.WithHashBridge
import Common.MonadMorphism
import LeanVM.Protocol.EndToEnd.Sound.Moves
import VCVio.OracleComp.SimSemantics.QueryImpl.Compose
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.OpenWithHash
import LeanVM.Protocol.Compile.Rom.Step
import LeanVM.Protocol.Compile.Rom.Final
import LeanVM.Protocol.Compile.Rom.Prover

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom LeanPcs.Params
open LeanVM.Protocol (Digest256)
open OracleComp OracleSpec
open scoped ENNReal

/-!
# The verifier with a hash of its own

The verifier of an opening over a hash `H` and a permutation `F` (`verifyWithHash`, as
leanVM's `verifyWithHash`) is the specification's `verifyWith` at `H = keccak256With F`
(`verifyWith_eq_withHash`). Simulation commutes with it (`simulateQ_verifyWithHash`).

* **The acceptance on a cache.** Over a partial hash and a partial permutation, if the verifier
  accepts a proof of a statement, then the stock verifier of the statement (`verify`, from the
  claim's seed and the root of level `0` preloaded) accepts the converted proof of the bridge at
  the out-of-domain points that the hash gives (`verify_of_verifyWithHash`).
* **The random-oracle theorem of any computation** (`romSound_of_accept`). Its potential is
  leanVM's, `0` on a failed log (`potOk`), so the failure is charged once, apart: a log of `N`
  queries fails with probability at most `failBound σ N` (`prEvent_fail_le`). Any computation of
  `N` queries whose outcome, replayed on its final log, gives a doomed proof that the stock
  verifier of a statement accepts, has its event without failure with probability at most
  `N εmax`. The computation need not run the stock verifier: the proof can be the converted proof
  of the bridge.
* **The hashes.** Hashes that agree on leaves and on nodes give the same seeded verifier
  (`verify_congr`). An out-of-domain label of `47` bytes is neither a leaf, of a multiple of `8`
  bytes, nor a node, nor the bytes of a claim (`not_oodInput_leaf`, `not_oodInput_node`,
  `not_oodInput_claimBytes`).
* **The table.** With the labels answered by a table `g` (`tableLook`), the verifier's points are
  the table's, and an accepted proof with the doom event `BadRom` is a doomed proof that the stock
  verifier of the statement accepts at the table's program (`accept_of_tableLook`).
* **The queries.** The run of a program makes at most a quarter of its stock program's cost
  (`isTotalQueryBound_pcsRun`, leanVM's `isTotalQueryBound_run`), so the verifier of the
  random-oracle model makes at most `128 + zkQueryBound` queries
  (`isTotalQueryBound_romVerifier`).
* **Knowledge soundness at the root** (`leanPcs_knowledgeRom`): the event `BadRom` at the
  verifier's points on an accepted proof and a log without failure has probability at most
  `(QA + 128 + zkQueryBound) 2^-securityBits`.
-/

@[expose] public section

/-! ## The verifier with a hash of its own -/

section Hash

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- **The out-of-domain points** of a root over the hash `H` (`oodPointsWith`). -/
def oodPointsWithHash (shape : Shape) (root : Digest256) :
    m (List E × List E) := do
  let coordinate := fun k j : Nat ↦ do
    let digest ← H ("leanPCS-ood".toUTF8.toList ++
      [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [k.toUInt8, j.toUInt8])
    pure (elementOfBytes ((digestBytes digest).drop (32 - 24)))
  let z0 ← (List.range shape.n).mapM (coordinate 0)
  let z1 ← (List.range shape.n).mapM (coordinate 1)
  pure (z0, z1)

/-- **The sponge's seed of an opening** over the hash `H` and the permutation `F`
(`claimSeedWith`). -/
def claimSeedWithHash (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) : m KeccakState := do
  let iv ← H (claimBytes shape commitment claim)
  F (seedInput iv (Vector.replicate 4 0))

/-- **The verifier of an opening** over the hash `H` and the permutation `F`
(`verifyWith`). -/
def verifyWithHash (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) : m Bool :=
  if shape.Valid then
    match Model.zkLevels shape.n shape.logInvRate with
    | [] => pure false
    | first :: _ => do
      let oodPoints ← oodPointsWithHash H shape commitment.root
      let seed ← claimSeedWithHash H F shape commitment claim
      let program := Model.verifyWhir shape commitment claim oodPoints
      let roots := [(commitment.root, first.logDomain, shape.lanes, shape.lanes)]
      match ← PcsProgram.runWithHash H F program ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
      | some (_, s) => pure s.proof.isEmpty
      | none => pure false
  else pure false

end Hash

section Pi

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

theorem verifyWith_eq_withHash (shape : Shape)
    (commitment : Commitment) (claim : PcsClaim shape.n) (proof : Proof) :
    Model.verifyWith F shape commitment claim proof =
      verifyWithHash (keccak256With F) F shape commitment claim proof := by
  simp only [Model.verifyWith, verifyWithHash, PcsProgram.run_eq_withHash]
  rfl

end Pi

/-! ## Simulation -/

section Simulate

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

theorem simulateQ_afterLeaves (root : Digest256) (height : ℕ) (ps : List ℕ)
    (leaves : List (ℕ × List K)) (bytes : Bytes) :
    simulateQ impl (PcsProgram.afterLeaves callKeccak256 root height ps leaves bytes) =
      PcsProgram.afterLeaves (implH impl) root height ps leaves bytes := by
  have hpure : ∀ {α : Type} (a : α), simulateQ impl (pure a) = pure a :=
    fun _ ↦ simulateQ_pure _ _
  have hbind : ∀ {α β : Type} (x : OracleComp KeccakCalls α) (f : α → OracleComp KeccakCalls β),
      simulateQ impl (x >>= f) = simulateQ impl x >>= fun a ↦ simulateQ impl (f a) :=
    fun _ _ ↦ simulateQ_bind _ _ _
  simp only [PcsProgram.afterLeaves, hbind,
    HashSig.OverPermutation.mapM_natural (fun {_} ↦ simulateQ impl) hpure hbind, hpure,
    climbLevelsWithHash_natural (fun {_} ↦ simulateQ impl) hpure hbind, simulateQ_queryH]
  refine bind_congr fun nodes ↦ bind_congr fun o ↦ ?_
  split
  · exact hpure _
  · split <;> exact hpure _

theorem simulateQ_pcsOpenWithHash (root : Digest256) (height width row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    simulateQ impl
        (PcsProgram.openWithHash callKeccak256 root height width row complete ps bytes) =
      PcsProgram.openWithHash (implH impl) root height width row complete ps bytes := by
  simp only [PcsProgram.openWithHash]
  split
  · exact simulateQ_pure _ _
  · exact simulateQ_afterLeaves impl _ _ _ _ _

theorem simulateQ_pcsRunWithHash {α : Type} :
    ∀ (p : PcsProgram α) (s : VerifierProgramState),
      simulateQ impl (PcsProgram.runWithHash callKeccak256 callKeccakF1600 p s) =
        PcsProgram.runWithHash (implH impl) (implF impl) p s
  | .ret a, s => by simp [PcsProgram.runWithHash]
  | .fail, s => by simp [PcsProgram.runWithHash]
  | .read k, s => by
    simp only [PcsProgram.runWithHash]
    split
    · simp only [simulateQ_bind, simulateQ_absorb]
      congr 1; funext sp; exact simulateQ_pcsRunWithHash _ _
    · simp
  | .sample k, s => by
    simp only [PcsProgram.runWithHash, simulateQ_bind, simulateQ_squeeze]
    congr 1; funext r; exact simulateQ_pcsRunWithHash _ _
  | .grind bits k, s => by
    simp only [PcsProgram.runWithHash]
    split
    · simp only [simulateQ_bind, simulateQ_absorbNonce]
      congr 1; funext r
      split
      · exact simulateQ_pcsRunWithHash _ _
      · simp
    · simp
  | .commit ht w row k, s => by
    simp only [PcsProgram.runWithHash]
    split
    · simp only [simulateQ_bind, simulateQ_absorb]
      congr 1; funext sp0; congr 1; funext sp1
      exact simulateQ_pcsRunWithHash _ _
    · simp
  | .query i ps complete k, s => by
    simp only [PcsProgram.runWithHash]
    split
    · simp only [simulateQ_bind, simulateQ_pcsOpenWithHash]
      congr 1; funext o
      split
      · exact simulateQ_pcsRunWithHash _ _
      · simp
    · simp

theorem simulateQ_oodPointsWithHash (shape : Shape) (root : Digest256) :
    simulateQ impl (oodPointsWithHash callKeccak256 shape root) =
      oodPointsWithHash (implH impl) shape root := by
  have hpure : ∀ {α : Type} (a : α), simulateQ impl (pure a) = pure a :=
    fun _ ↦ simulateQ_pure _ _
  have hbind : ∀ {α β : Type} (x : OracleComp KeccakCalls α) (f : α → OracleComp KeccakCalls β),
      simulateQ impl (x >>= f) = simulateQ impl x >>= fun a ↦ simulateQ impl (f a) :=
    fun _ _ ↦ simulateQ_bind _ _ _
  simp only [oodPointsWithHash, hbind,
    HashSig.OverPermutation.mapM_natural (fun {_} ↦ simulateQ impl) hpure hbind, hpure,
    simulateQ_queryH]

theorem simulateQ_claimSeedWithHash (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    simulateQ impl
        (claimSeedWithHash callKeccak256 callKeccakF1600 shape commitment claim) =
      claimSeedWithHash (implH impl) (implF impl) shape commitment claim := by
  simp only [claimSeedWithHash, simulateQ_bind, simulateQ_queryH, simulateQ_queryF]

/-- **Simulation commutes with the verifier.** -/
theorem simulateQ_verifyWithHash (shape : Shape)
    (commitment : Commitment) (claim : PcsClaim shape.n) (proof : Proof) :
    simulateQ impl (verifyWithHash callKeccak256 callKeccakF1600 shape commitment
        claim proof) =
      verifyWithHash (implH impl) (implF impl) shape commitment claim proof := by
  unfold verifyWithHash
  split
  · split
    · simp
    · simp only [simulateQ_bind, simulateQ_oodPointsWithHash, simulateQ_claimSeedWithHash,
        simulateQ_pcsRunWithHash]
      congr 1; funext p; congr 1; funext seed; congr 1; funext o
      split <;> simp
  · simp

end Simulate

/-! ## The acceptance on a cache -/

section Accept

variable {logInvRate : ℕ}
  {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}

/-- The seeding of a statement computes `claimSeedWithHash` (leanVM's `seedRun_leanVmSeed`). -/
theorem seedRun_leanPcsSeed {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Bytes → m Digest256) (F : KeccakState → m KeccakState) (x : Statement logInvRate) :
    (leanPcsSeed x).run H F = claimSeedWithHash H F x.1.1 x.1.2.1 x.1.2.2 := by
  simp [Seed.run, Seed.hsRun, leanPcsSeed, claimSeedWithHash]

/-- **The acceptance on a cache.** If the verifier over the partial hash `H` and the partial
permutation `F` accepts `proof` of the statement `x`, then the stock verifier of `x` accepts the
converted proof at the out-of-domain points that `H` gives. -/
theorem verify_of_verifyWithHash (x : Statement logInvRate) {proof : Proof}
    (h : verifyWithHash H F x.1.1 x.1.2.1 x.1.2.2 proof = some true) :
    ∃ oodPoints b, oodPointsWithHash H x.1.1 x.1.2.1.root = some oodPoints ∧
      verify H F (leanPcsSeed x) [leanPcsSeeds.pre x] (openProgram x oodPoints) b =
        some true := by
  obtain ⟨next, rest, hl⟩ := zkLevels_eq_cons x
  simp only [verifyWithHash, x.2.1, ↓reduceIte, hl, Bind.bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨oodPoints, hood, seed, hseed, o, hrun, h⟩ := h
  rcases o with _ | ⟨a, t⟩
  · simp [pure] at h
  simp only [pure, Option.some.injEq] at h
  obtain ⟨b, hstock⟩ := PcsProgram.runWithHash_verifyWhir_toStock x.1.1 x.1.2.1
    x.1.2.2 oodPoints _ _ _ _ hrun
  refine ⟨oodPoints, b, hood, ?_⟩
  have hroots : PcsProgram.stockRoots (Model.zkLevels x.1.1.n x.1.1.logInvRate).length
      [(x.1.2.1.root, (code0 x.1.1).level.logDomain, x.1.1.lanes,
        x.1.1.lanes)] = [leanPcsSeeds.pre x] := by
    simp [PcsProgram.stockRoots, leanPcsSeeds, lanes_add_extra x]
  rw [hroots] at hstock
  simp only [verify, seedRun_leanPcsSeed, hseed, Bind.bind, Option.bind_some, openProgram,
    runWithHash_bind_ret, hstock, Functor.map, Option.map_some, Option.bind_some, pure]
  simpa using h

end Accept

/-! ## Hashes that agree on leaves and nodes -/

section Congr

variable {m : Type → Type} [Monad m] [LawfulMonad m] {H H' : Bytes → m Digest256}
  (F : KeccakState → m KeccakState)
  (hleaf : ∀ ws : List K, H (ws.flatMap K.toBytes) = H' (ws.flatMap K.toBytes))
  (hnode : ∀ a b : Digest256,
    H (digestBytes a ++ digestBytes b) = H' (digestBytes a ++ digestBytes b))
include hnode

omit [LawfulMonad m] in
theorem climbWithHash_congr : ∀ (path : List Digest256) (node : Digest256) (q : ℕ),
    climbWithHash H node q path = climbWithHash H' node q path
  | [], _, _ => rfl
  | s :: ss, node, q => by
    simp only [climbWithHash, hnode, climbWithHash_congr ss]

omit [LawfulMonad m] in
theorem climbLevelsWithHash_congr : ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes),
    climbLevelsWithHash H height nodes bytes = climbLevelsWithHash H' height nodes bytes
  | 0, _, _ => rfl
  | height + 1, nodes, bytes => by
    simp only [climbLevelsWithHash, hnode, climbLevelsWithHash_congr height]

include hleaf

omit [LawfulMonad m] in
theorem openOneWithHash_congr (width : ℕ) (root : Digest256) (height q : ℕ) (o : Opening) :
    openOneWithHash H root height width q o = openOneWithHash H' root height width q o := by
  unfold openOneWithHash
  split_ifs
  · simp only [hleaf, climbWithHash_congr hnode]
  · rfl

omit hnode in
theorem mapM_leaves_congr : ∀ leaves : List (ℕ × List K),
    (leaves.mapM fun p ↦ do pure (p.1, ← H (p.2.flatMap K.toBytes))) =
      leaves.mapM fun p ↦ do pure (p.1, ← H' (p.2.flatMap K.toBytes))
  | [] => rfl
  | (q, leaf) :: rest => by simp only [List.mapM_cons, hleaf leaf, mapM_leaves_congr rest]

theorem openWithHash_congr (width : ℕ) (root : Digest256) (height row : ℕ) (ps : List ℕ)
    (bytes : Bytes) :
    openWithHash H root height width row ps bytes =
      openWithHash H' root height width row ps bytes := by
  rw [openWithHash_eq, openWithHash_eq]
  split
  · rfl
  · simp only [mapM_leaves_congr hleaf, climbLevelsWithHash_congr hnode]

/-- **The run is the same under hashes that agree on leaves and on nodes.** -/
theorem runWithHash_congr {α : Type} (P : VerifierProgram α) :
    ∀ s : VerifierProgramState, runWithHash H F P s = runWithHash H' F P s := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih =>
    intro s
    simp only [runWithHash]
    split
    · congr 1; funext sp; exact ih _ _
    · rfl
  | sample k ih =>
    intro s
    simp only [runWithHash]
    congr 1; funext r; exact ih _ _
  | grind bits k ih =>
    intro s
    simp only [runWithHash]
    split
    · congr 1; funext r
      split
      · exact ih _
      · rfl
    · rfl
  | commit height width row k ih =>
    intro s
    simp only [runWithHash]
    split
    · congr 1; funext sp0; congr 1; funext sp1
      exact ih _
    · rfl
  | query i ps k ih =>
    intro s
    simp only [runWithHash]
    split
    · rw [openWithHash_congr hleaf hnode]
      congr 1; funext o
      split
      · exact ih _ _
      · rfl
    · rfl

/-- **The seeded verifier is the same under hashes that agree on leaves and nodes** when its
seeds agree. -/
theorem verify_congr (σ : Seed) (hseed : σ.run H F = σ.run H' F)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) (P : VerifierProgram Bool) (π : Proof) :
    verify H F σ roots P π = verify H' F σ roots P π := by
  simp only [verify, hseed]
  congr 1; funext seed
  rw [runWithHash_congr F hleaf hnode P _]

end Congr

/-! ## The random-oracle theorem without failure -/

section NoFail

variable {X : Type} (D : List Ev → Prop) (σ : PreSeeds X) (P : VerifierProgram Bool)

open Classical in
/-- **The potential without failure** (leanVM's `pot`) is `0` on a failed log, and otherwise the
sum of the terms, capped at `1`. -/
noncomputable def potOk (ℓ : Log) : ℝ≥0∞ :=
  if Fail σ.toSeeds ℓ then 0 else min 1 (termSum D σ P ℓ)

theorem potOk_append_of_fail {ℓ : Log} (hf : Fail σ.toSeeds ℓ) (e : Entry) :
    potOk D σ P (ℓ ++ [e]) = 0 := by
  simp [potOk, (fail_append σ.toSeeds ℓ e).2 (.inl hf)]

variable {D σ P}

/-- **A fresh answer raises the potential without failure by at most `εmax`** in average
(leanVM's `pot_logStepAt` and `step_ineqF`, the failure left out). -/
theorem potOk_logStepAt {G : List Ev → Prop} (C : CertG P G) {εmax : ℝ≥0∞}
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax) :
    LogStepAt (potOk C.D σ P) fun _ ↦ εmax := by
  refine ⟨fun ℓ x _ ↦ (avg_le_of_le fun u ↦ ?_).trans le_self_add, fun ℓ t ht ↦ ?_⟩
  · by_cases hf : Fail σ.toSeeds ℓ
    · rw [potOk_append_of_fail C.D σ P hf]
      exact zero_le
    by_cases hb : Fail σ.toSeeds (ℓ ++ [.inl (x, u)])
    · simp only [potOk, hb, ↓reduceIte, zero_le]
    · simp only [potOk, hb, hf, ↓reduceIte, termSum_append_inl, le_refl]
  have ht' : lookF ℓ t = none := (lookR_eq_none_iff ℓ t).mpr ht
  by_cases hf : Fail σ.toSeeds ℓ
  · refine (avg_le_of_le fun u ↦ ?_).trans zero_le
    rw [potOk_append_of_fail C.D σ P hf]
  set ℓ' := fun u : KeccakState ↦ ℓ ++ [.inr (t, u)] with hℓ'
  set s := (stepF σ P ℓ (decode σ P ℓ) t).1
  have hpt : ∀ u, potOk C.D σ P (ℓ' u) ≤
      ind (Fresh (ℓ' u) u) * min 1 (termSum C.D σ P (ℓ' u)) := by
    intro u
    by_cases hb : BadF ℓ t u
    · have hb' : Fail σ.toSeeds (ℓ' u) :=
        (fail_append σ.toSeeds ℓ _).2 (.inr (show BadEntry σ.toSeeds ℓ (.inr (t, u)) from hb))
      simp only [potOk, hb', ↓reduceIte, zero_le]
    · have hnf : ¬ Fail σ.toSeeds (ℓ' u) := by
        rw [hℓ', fail_append]; exact fun h ↦ h.elim hf hb
      rw [ind_of (fresh_of_not_badF hb), one_mul]
      simp only [potOk, hnf, ↓reduceIte, le_refl]
  have hsum : (∑ u, ind (Fresh (ℓ' u) u) * termSum C.D σ P (ℓ' u)) / Fintype.card KeccakState ≤
      termSum C.D σ P ℓ + εmax := by
    have hsplit : ∀ u, ind (Fresh (ℓ' u) u) * termSum C.D σ P (ℓ' u) =
        ((decode σ P ℓ).kinds.map fun κ ↦ ind (Fresh (ℓ' u) u) * term C.D (ℓ' u) κ).sum +
          ind (Fresh (ℓ' u) u) * term C.D (ℓ' u) (s, u) := by
      intro u
      simp only [termSum, hℓ', kinds_decode_append_inr, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, mul_add, List.sum_map_mul_left]
      rfl
    simp only [hsplit, Finset.sum_add_distrib]
    rw [ENNReal.add_div, sum_list_sum_comm, list_sum_div]
    refine add_le_add ?_ (term_step_new C hε ℓ t)
    exact List.sum_le_sum fun κ _ ↦ term_step_old C.D ht' κ
  have hpot : potOk C.D σ P ℓ = min 1 (termSum C.D σ P ℓ) := by simp only [potOk, hf, ↓reduceIte]
  rw [hpot]
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hpt u) _).trans
    ((le_min ?_ ?_).trans (min_one_add_le _ _))
  · exact avg_le_of_le fun u ↦
      (mul_le_mul_left (ind_le_one _) _).trans ((one_mul _).le.trans (min_le_left _ _))
  · refine le_trans (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ ?_) _) hsum
    exact mul_le_mul_right (min_le_right _ _) _

/-- **The random-oracle theorem of any computation without failure** (leanVM's `romSound_log`),
for runs from a preloaded root. If every outcome of `Y` with the event `ev`, replayed on a final
log without failure, gives a statement and a proof that its stock verifier accepts and that is
doomed, then the event without failure has probability at most `N εmax`. -/
theorem romSound_of_accept (C : Cert P) (hroot : ∀ x, RootOk P (σ.root x))
    (hstart : ∀ x, ∃ k, P.after (σ.root x) =
      some (.commit (σ.pre x).2.1 (σ.pre x).2.2.1 (σ.pre x).2.2.2 k))
    (hfit : RowsFit P) {εmax : ℝ≥0∞}
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (hlt : εmax < 1) {α : Type} (Y : OracleComp KeccakCalls α) (N : ℕ)
    (hY : IsTotalQueryBound Y N) (ev : α → Log → Prop)
    (hev : ∀ a ℓ, ¬ Fail σ.toSeeds ℓ → simulateQ (lookImpl ℓ) Y = some a → ev a ℓ →
      ∃ x b, verify (lookH ℓ) (lookF ℓ) (σ.seed x) [σ.pre x]
          (nodeAt P (σ.history (lookH ℓ) x)) b = some true ∧ Doomed C σ (x, b) (cacheOf ℓ)) :
    Pr{let z ← (simulateQ loggedRO Y).run []}[ev z.1 z.2 ∧ ¬ Fail σ.toSeeds z.2] ≤ N * εmax := by
  have hε1 : ∀ h, grindBits h = 0 → C.ε h < 1 := fun h hg ↦ by
    have := hε h
    rw [hg, Nat.zero_min, pow_zero, one_mul] at this
    exact this.trans_lt hlt
  have h := prEvent_run_loggedRO_le_of_freshStepAt (potOk_logStepAt (σ := σ) C hε) Y N hY []
    (fun a ℓ ↦ ev a ℓ ∧ ¬ Fail σ.toSeeds ℓ) fun z hz ⟨he, hf⟩ ↦ by
      have hl := (simulateQ_look_of_mem_support Y [] z hz).2 z.2 (List.prefix_refl _)
      obtain ⟨x, b, hv, hD⟩ := hev z.1 z.2 hf hl he
      obtain ⟨k, hk⟩ := hstart x
      simp only [potOk, hf, ↓reduceIte]
      exact le_min le_rfl (final_ineq C hf hfit hε1 (hroot _) hk hv not_false hD)
  have h0 : potOk C.D σ P [] = 0 := by
    simp [potOk, not_fail_nil, termSum, decode_nil, Dec.init]
  rwa [h0, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h

end NoFail

/-! ## The failure of the full log -/

section Fail

variable {Y : Type} (σ : Seeds Y)

/-- **A fresh answer raises the failure by at most `failStep σ k`** in average, at a log of `k`
entries. -/
theorem fail_logStepAt : LogStepAt (fun ℓ ↦ ind (Fail σ ℓ)) (failStep σ) := by
  refine ⟨fun ℓ x _ ↦ ?_, fun ℓ s _ ↦ ?_⟩ <;> beta_reduce
  · by_cases hF : Fail σ ℓ
    · rw [ind_of hF]
      exact (avg_le_of_le fun u ↦ ind_le_one _).trans le_self_add
    · rw [ind_of_not hF, zero_add]
      have he : ∀ u, ind (Fail σ (ℓ ++ [.inl (x, u)])) = ind (BadH σ ℓ x u) := fun u ↦ by
        simp only [fail_append, hF, false_or, BadEntry]
      simp only [he]
      exact sum_badH_div_le σ ℓ x
  · by_cases hF : Fail σ ℓ
    · rw [ind_of hF]
      exact (avg_le_of_le fun u ↦ ind_le_one _).trans le_self_add
    · rw [ind_of_not hF, zero_add]
      have he : ∀ u, ind (Fail σ (ℓ ++ [.inr (s, u)])) = ind (BadF ℓ s u) := fun u ↦ by
        simp only [fail_append, hF, false_or, BadEntry]
      simp only [he]
      exact sum_badF_div_le' σ ℓ s

/-- **The full log fails** with probability at most `failBound σ N` for a computation of at most
`N` queries. -/
theorem prEvent_fail_le {α : Type} (X : OracleComp KeccakCalls α) (N : ℕ)
    (hX : IsTotalQueryBound X N) :
    Pr{let z ← (simulateQ loggedRO X).run []}[Fail σ z.2] ≤ failBound σ N := by
  have h := prEvent_run_loggedRO_le_of_freshStepAt (fail_logStepAt σ) X N hX []
    (fun _ ℓ ↦ Fail σ ℓ) fun z _ hz ↦ by rw [ind_of hz]
  simpa only [ind_of_not (not_fail_nil σ), zero_add, List.length_nil, sum_failStep] using h

end Fail

/-! ## The verifier of the random-oracle model at a table -/

section Table

open LeanVM.Protocol.EndToEnd.Sound (length_flatMap_kBytes)
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

variable {logInvRate : ℕ}

/-- **The verifier of the random-oracle model** on a statement and a proof, with Keccak-256 and
Keccak-f as independent oracles. It returns the out-of-domain points of the root beside the
verdict. -/
def romVerifier (z : Statement logInvRate × Proof) :
    OracleComp KeccakCalls ((List E × List E) × Bool) := do
  let oodPoints ← oodPointsWithHash callKeccak256 z.1.1.1 z.1.1.2.1.root
  let accepted ← verifyWithHash callKeccak256 callKeccakF1600 z.1.1.1 z.1.1.2.1
    z.1.1.2.2 z.2
  pure (oodPoints, accepted)

/-- The hash at the table `g` on the out-of-domain labels. -/
def tableHash (g : {b : Bytes // OodInput b} → Digest256) (b : Bytes) : Digest256 :=
  if h : OodInput b then g ⟨b, h⟩ else default

/-- The hash answers of a log, the out-of-domain labels answered by the table `g`. -/
def tableLook (g : {b : Bytes // OodInput b} → Digest256) (ℓ : Log) (b : Bytes) :
    Option Digest256 :=
  if h : OodInput b then some (g ⟨b, h⟩) else lookH ℓ b

theorem not_oodInput_leaf (ws : List K) : ¬ OodInput (ws.flatMap K.toBytes) := by
  simp only [OodInput, length_flatMap_kBytes, oodLabelLength]
  omega

theorem not_oodInput_node (a b : Digest256) :
    ¬ OodInput (digestBytes a ++ digestBytes b) := by
  simp only [OodInput, List.length_append, digestBytes_length, oodLabelLength]
  omega

theorem not_oodInput_claimBytes (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    ¬ OodInput (claimBytes shape commitment claim) := by
  simp only [OodInput, claimBytes, Commitment.bytes, List.length_append,
    digestBytes_length, length_elementBytes, List.length_cons, List.length_nil,
    oodLabelLength]
  omega

variable (g : {b : Bytes // OodInput b} → Digest256) (ℓ : Log)

theorem implH_compose_tableImpl :
    implH (lookImpl ℓ ∘ₛ tableImpl OodInput g) = tableLook g ℓ := by
  funext b
  by_cases h : OodInput b <;>
    simp [implH, tableImpl, tableLook, h, lookImpl, logLookup, callKeccak256]

theorem implF_compose_tableImpl :
    implF (lookImpl ℓ ∘ₛ tableImpl OodInput g) = lookF ℓ := by
  funext s
  simp [implF, tableImpl, lookImpl, logLookup, callKeccakF1600]

theorem oodPointsWithHash_tableLook (shape : Shape) (root : Digest256) :
    oodPointsWithHash (tableLook g ℓ) shape root =
      some ((oodPointAt (tableHash g) shape root 0).toList,
        (oodPointAt (tableHash g) shape root 1).toList) := by
  have h : ∀ k j : ℕ, tableLook g ℓ ("leanPCS-ood".toUTF8.toList ++
      [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [k.toUInt8, j.toUInt8]) =
        pure (tableHash g (oodLabel shape root k j)) := fun k j ↦ by
    have hl : OodInput ("leanPCS-ood".toUTF8.toList ++
        [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [k.toUInt8, j.toUInt8]) :=
      length_oodLabel shape root k j
    simp only [tableLook, tableHash, hl, ↓reduceDIte, oodLabel]
    rfl
  simp only [oodPointsWithHash, h, pure_bind, List.mapM_pure]
  refine congrArg some (Prod.ext ?_ ?_) <;>
    exact List.ext_getElem (by simp [oodPointAt]) (by simp [oodPointAt])

theorem tableLook_of_not {b : Bytes} (h : ¬ OodInput b) : tableLook g ℓ b = lookH ℓ b := by
  simp [tableLook, h]

/-- The seed of a statement is the same under the table's answers. -/
theorem seedRun_tableLook (x : Statement logInvRate) :
    (leanPcsSeed x).run (tableLook g ℓ) (lookF ℓ) = (leanPcsSeed x).run (lookH ℓ) (lookF ℓ) := by
  simp only [seedRun_leanPcsSeed, claimSeedWithHash,
    tableLook_of_not g ℓ (not_oodInput_claimBytes _ _ _)]

/-- **The out-of-domain points of a statement** as lists, on the variables of level `0`. -/
def levelPoints (x : Statement logInvRate) (oodPoints : List E × List E) :
    Vector E ((code0 x.1.1).level.fold + (code0 x.1.1).level.mainVars) ×
      Vector E ((code0 x.1.1).level.fold + (code0 x.1.1).level.mainVars) :=
  (Vector.ofFn fun i ↦ oodPoints.1.getD i 0, Vector.ofFn fun i ↦ oodPoints.2.getD i 0)

/-- **The doom event of the random-oracle model** (`BadAt` at the points `oodPoints`). The word
of the root is separated at the points, and the claim is false for the table that `(y_0, y_1)`
picks from it. -/
def BadRom (x : Statement logInvRate) (c : KeccakCalls.QueryCache) (oodPoints : List E × List E) :
    Prop :=
  (code0 x.1.1).OodSep (rowsOf (code0 x.1.1).level.fold
      (zkLaneO 0 [((code0 x.1.1).level.logDomain, 2 ^ (code0 x.1.1).level.fold,
        rootWord x c)] (code0 x.1.1).n)) (levelPoints x oodPoints) ∧
    ∀ f, (code0 x.1.1).pick (rootWord x c) (levelPoints x oodPoints)
      (x.1.2.1.oodValues.1, x.1.2.1.oodValues.2) = some f → ¬ (stmtClaim x).Holds f

theorem levelPoints_oodPointAt (B : Bytes → Digest256) (x : Statement logInvRate) :
    levelPoints x ((oodPointAt B x.1.1 x.1.2.1.root 0).toList,
      (oodPointAt B x.1.1 x.1.2.1.root 1).toList) = stmtPoints B x := by
  have hn := fold_add_mainVars x.2.1
  refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_) <;>
    simp [levelPoints, stmtPoints, hn ▸ hi]

/-- The word of the root does not read the out-of-domain labels. -/
theorem rootWord_offTable (x : Statement logInvRate) (c : KeccakCalls.QueryCache) :
    rootWord x (offTable OodInput c) = rootWord x c := by
  have h := openOneWithHash_congr (m := Option)
    (H := fun y ↦ offTable OodInput c (.inl y)) (H' := fun y ↦ c (.inl y))
    (fun ws ↦ by simp [offTable, not_oodInput_leaf ws])
    (fun a b ↦ by simp [offTable, not_oodInput_node]) (2 ^ (code0 x.1.1).level.fold)
  unfold rootWord extract
  simp only [h]

theorem badRom_offTable (x : Statement logInvRate) (c : KeccakCalls.QueryCache)
    (oodPoints : List E × List E) :
    BadRom x (offTable OodInput c) oodPoints ↔ BadRom x c oodPoints := by
  simp only [BadRom, rootWord_offTable]

/-- **The seedings of the statements with the out-of-domain labels watched.** A fresh hash answer
that is the root at byte `13` of an earlier input fails (`BadH`). -/
def leanPcsSeedsOod : Seeds (Statement logInvRate) where
  seed := leanPcsSeed
  root := stmtHistory
  offs := [rootOffset, 13]
  refs x ds hds i hi := (leanPcsSeeds.refs x ds hds i hi).imp_right
    fun ⟨j, f, hij, hf, o, ho, hc⟩ ↦ ⟨j, f, hij, hf, o, by simp_all [leanPcsSeeds], hc⟩
  cap0 := leanPcsSeeds.cap0
  inj := leanPcsSeeds.inj

/-- **An accepted outcome of the tabled verifier, replayed on a log, is a doomed proof that the
stock verifier of the statement accepts** at the table's program. -/
theorem accept_of_tableLook (x : Statement logInvRate) (proof : Proof) {oodPoints : List E × List E}
    (hood : oodPointsWithHash (tableLook g ℓ) x.1.1 x.1.2.1.root = some oodPoints)
    (hv : verifyWithHash (tableLook g ℓ) (lookF ℓ) x.1.1 x.1.2.1 x.1.2.2 proof =
      some true)
    (hb : BadRom x (cacheOf ℓ) oodPoints) :
    ∃ b, verify (lookH ℓ) (lookF ℓ) (leanPcsSeeds.seed x) [leanPcsSeeds.pre x]
        (nodeAt (anyProgram (tableHash g) (logInvRate := logInvRate))
          (leanPcsSeeds.history (lookH ℓ) x))
        b =
          some true ∧
      Doomed (anyCert (tableHash g) (logInvRate := logInvRate)) leanPcsSeeds (x, b)
        (cacheOf ℓ) := by
  obtain ⟨oodPoints', b, hood', hacc⟩ := verify_of_verifyWithHash x hv
  rw [oodPointsWithHash_tableLook] at hood hood'
  cases Option.some.inj hood
  cases Option.some.inj hood'
  rw [verify_congr (lookF ℓ) (fun ws ↦ tableLook_of_not g ℓ (not_oodInput_leaf ws))
    (fun a b ↦ tableLook_of_not g ℓ (not_oodInput_node a b)) _ (seedRun_tableLook g ℓ x)] at hacc
  have hv' : verify (lookH ℓ) (lookF ℓ) (leanPcsSeeds.seed x) [leanPcsSeeds.pre x]
      (nodeAt (anyProgram (tableHash g) (logInvRate := logInvRate))
        (leanPcsSeeds.history (lookH ℓ) x))
        b =
        some true := by
    rw [nodeAt_history_leanPcs]
    exact hacc
  refine ⟨b, hv', doomed_of_bad (tableHash g) hv' ?_⟩
  rw [BadAt, ← levelPoints_oodPointAt]
  exact hb

end Table

/-! ## The queries of the verifier -/

section Queries

open VerifierProgram (Costs openCost)

/-- A list mapped by computations of one query each, then a continuation of `n` queries on
every list of its length. -/
theorem isTotalQueryBound_mapM_bind {α β γ : Type} (f : α → OracleComp KeccakCalls β)
    (hf : ∀ a, IsTotalQueryBound (f a) 1) {n : ℕ} :
    ∀ (l : List α) (k : List β → OracleComp KeccakCalls γ),
      (∀ ds : List β, ds.length = l.length → IsTotalQueryBound (k ds) n) →
      IsTotalQueryBound (l.mapM f >>= k) (l.length + n)
  | [], k, hk => by simpa using hk [] rfl
  | a :: l, k, hk => by
    simp only [List.mapM_cons, bind_assoc, pure_bind, List.length_cons]
    refine (isTotalQueryBound_bind (hf a) fun b ↦ isTotalQueryBound_mapM_bind f hf l _
      fun ds hds ↦ hk (b :: ds) (by simp [hds])).mono (by omega)

/-- Climbing `height` levels from at most `N` nodes makes at most `height N` queries. -/
theorem isTotalQueryBound_climbLevelsWithHash (N : ℕ) :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes), nodes.length ≤ N →
      IsTotalQueryBound (climbLevelsWithHash callKeccak256 height nodes bytes) (height * N)
  | 0, _, _, _ => trivial
  | height + 1, nodes, bytes, hN => by
    rw [climbLevelsWithHash]
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · trivial
    · have hlen := (pairUp_prefix nodes bytes hpu).1
      dsimp only
      refine (isTotalQueryBound_mapM_bind (n := height * N + 0) _
        (fun ⟨_, _, _⟩ ↦ isTotalQueryBound_queryH_bind _ fun _ ↦ isTotalQueryBound_pure' _ 0)
          pairs _ fun up hup ↦ isTotalQueryBound_bind (n₂ := 0)
            (isTotalQueryBound_climbLevelsWithHash N height up b0 (by omega)) fun r ↦ ?_).mono ?_
      · split <;> exact isTotalQueryBound_pure' _ 0
      · rw [Nat.add_mul, Nat.one_mul]
        omega

theorem isTotalQueryBound_afterLeaves (root : Digest256) (height : ℕ) (ps : List ℕ)
    (leaves : List (ℕ × List K)) (bytes : Bytes) :
    IsTotalQueryBound (PcsProgram.afterLeaves callKeccak256 root height ps leaves bytes)
      (leaves.length * (1 + height)) := by
  unfold PcsProgram.afterLeaves
  refine (isTotalQueryBound_mapM_bind (n := height * leaves.length + 0) _
    (fun ⟨_, _⟩ ↦ isTotalQueryBound_queryH_bind _ fun _ ↦ isTotalQueryBound_pure' _ 0) leaves _
      fun nodes hnodes ↦ isTotalQueryBound_bind (n₂ := 0)
        (isTotalQueryBound_climbLevelsWithHash leaves.length height nodes bytes (by omega))
          fun r ↦ ?_).mono ?_
  · split
    · exact isTotalQueryBound_pure' _ 0
    · split <;> exact isTotalQueryBound_pure' _ 0
  · rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm leaves.length height]
    omega

/-- Opening `ps` against a root of height `ht` makes at most `|ps| (1 + ht)` queries (leanVM's
`isTotalQueryBound_open`). -/
theorem isTotalQueryBound_pcsOpenWithHash (root : Digest256) (ht w row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    IsTotalQueryBound
      (PcsProgram.openWithHash callKeccak256 root ht w row complete ps bytes)
      (ps.length * (1 + ht)) := by
  unfold PcsProgram.openWithHash
  split
  · trivial
  · rename_i leaves b hcl
    have hlen : leaves.length ≤ ps.length := by
      rw [← List.length_map (f := (·.1)), (PcsProgram.completedLeaves_some hcl).1]
      exact length_distinctPositions_le ps
    exact (isTotalQueryBound_afterLeaves root ht ps leaves b).mono
      (Nat.mul_le_mul_right _ hlen)

/-- **An opening's leaves complete.** Every opening of a commitment whose rows are its leaves that
`PcsProgram.openWithHash` can return, with a completion that appends three words, holds leaves
that are the completions of their rows. -/
theorem completes_of_mem_support {root : Digest256} {ht row : ℕ}
    {complete : ℕ → List K → List K} (happ : PcsProgram.AppendsThree complete)
    {ps : List ℕ} {bytes : Bytes} {openings : List Opening} {rest : Bytes}
    (h : some (openings, rest) ∈
      support (PcsProgram.openWithHash callKeccak256 root ht row row complete ps bytes)) :
    PcsProgram.Completes complete row ps (openings.map (·.leaf)) := by
  unfold PcsProgram.openWithHash at h
  split at h
  · simp at h
  · rename_i leaves b hcl
    obtain ⟨hkeys, hleaves⟩ := PcsProgram.completedLeaves_some hcl
    unfold PcsProgram.afterLeaves at h
    simp only [support_bind, Set.mem_iUnion, exists_prop] at h
    obtain ⟨nodes, -, r, -, h⟩ := h
    split at h
    · simp at h
    · split at h
      · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
        rw [h.1]
        exact PcsProgram.completes_of_completedLeaves happ hkeys hleaves _
      · simp at h

/-- **The run's queries** (leanVM's `isTotalQueryBound_run`). A program whose stock program has
cost `n` at `height` and that fits it, run from a state whose roots fit and have height at most
`height` and whose sponge has at most four scalars waiting, makes at most `(n + k) / 4` queries,
`k` the number of waiting scalars. -/
theorem isTotalQueryBound_pcsRun {α : Type} (count height : ℕ) :
    ∀ (p : PcsProgram α) (s : VerifierProgramState) (row n : ℕ) (Q : α → Prop),
      Costs height (PcsProgram.toStock count s.roots.length row p) n Q →
      PcsProgram.Fits count s.roots.length p → PcsProgram.RootsFit row s.roots →
      (∀ r ∈ s.roots, r.2.1 ≤ height) → s.sponge.pending.length ≤ 4 →
      IsTotalQueryBound (PcsProgram.runWithHash callKeccak256 callKeccakF1600 p s)
        ((n + s.sponge.pending.length) / 4)
  | .ret a, s, _, n, Q, _, _, _, _, _ => trivial
  | .fail, s, _, n, Q, _, _, _, _, _ => trivial
  | .read k, s, row, n, Q, hp, hfit, hroots, hs, hk => by
    simp only [PcsProgram.runWithHash]
    split
    · rename_i x xs _ _
      exact isTotalQueryBound_absorb _ hk _ _ _ n hp.1 fun sp' hsp' ↦
        isTotalQueryBound_pcsRun count height (k x) _ row (n - 1) Q (hp.2 x) (hfit x) hroots hs
          hsp'
    · trivial
  | .sample k, s, row, n, Q, hp, hfit, hroots, hs, hk => by
    simp only [PcsProgram.runWithHash]
    rcases hg : s.sponge.ground with _ | c
    · rw [squeeze_bind hg]
      refine (isTotalQueryBound_queryF_bind (n := (n - 4) / 4) _ fun st ↦ ?_).mono ?_
      · simpa using isTotalQueryBound_pcsRun count height (k (challengeOf st))
          { s with sponge := ⟨st, [], none⟩ } row (n - 4) Q (hp.2 _) (hfit _) hroots hs
          (by simp)
      · have := hp.1
        omega
    · rw [squeeze_bind_ground hg]
      exact (isTotalQueryBound_pcsRun count height (k c)
        { s with sponge := { s.sponge with ground := none } } row (n - 4) Q (hp.2 _) (hfit _)
        hroots hs hk).mono (by dsimp only; omega)
  | .grind bits k, s, row, n, Q, hp, hfit, hroots, hs, hk => by
    simp only [PcsProgram.runWithHash]
    split
    · rename_i nn xs _ _
      have h5 := hp.1
      rw [absorbNonce_bind]
      refine isTotalQueryBound_absorb _ hk _ _ _ n (by omega) fun sp' hsp' ↦ ?_
      refine (isTotalQueryBound_queryF_bind (n := (n - 5) / 4) _ fun st ↦ ?_).mono ?_
      · dsimp only
        split
        · simpa using isTotalQueryBound_pcsRun count height k
            { s with sponge := ⟨st, [], some (challengeOf st)⟩, proof := xs,
                     read := { s.read with scalars := s.read.scalars ++ [nn] } }
            row (n - 5) Q hp.2 hfit hroots hs (by simp)
        · trivial
      · omega
    · trivial
  | .commit ht w row' k, s, row, n, Q, hp, hfit, hroots, hs, hk => by
    simp only [PcsProgram.runWithHash]
    split
    · rename_i root rest _ _
      obtain ⟨rfl, hfit⟩ := hfit
      have h2 := hp.2.2.1
      refine isTotalQueryBound_absorb _ hk _ _ _ n (by omega) fun sp0 hsp0 ↦ ?_
      refine isTotalQueryBound_absorb _ hsp0 _ _ _ (n - 1) (by omega) fun sp1 hsp1 ↦ ?_
      refine (isTotalQueryBound_pcsRun count height k _ w (n - 2) Q (by simpa using hp.2.2.2)
        (by simpa using hfit) (hroots.append root ht w) ?_ hsp1).mono (by dsimp only; omega)
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hs r hr
      · rw [List.mem_singleton.mp hr]; exact hp.1
    · trivial
  | .query i ps complete k, s, row, n, Q, hp, hfit, hroots, hs, hk => by
    simp only [PcsProgram.runWithHash]
    split
    · next root ht w row' hroot =>
      obtain rfl : w = row' := hroots.1 _ (List.mem_of_getElem? hroot)
      have hht : ht ≤ height := hs _ (List.mem_of_getElem? hroot)
      have hle : openCost height ps.length ≤ n := hp.1
      rw [show (n + s.sponge.pending.length) / 4 = ps.length * (1 + height) +
          (n - openCost height ps.length + s.sponge.pending.length) / 4 by
        unfold openCost at hle ⊢; omega]
      refine isTotalQueryBound_bind_of_mem_support
        ((isTotalQueryBound_pcsOpenWithHash root ht w w complete ps s.proof).mono
          (Nat.mul_le_mul_left _ (by omega))) fun o ho ↦ ?_
      rcases o with _ | ⟨openings, rest⟩
      · trivial
      · have hcost := hp.2 (openings.map (·.leaf))
        have hfit1 := hfit.1
        by_cases hlast : i + 1 = count
        · simp only [hlast, ↓reduceIte] at hcost hfit1
          obtain rfl := hroots.last hroot (hlast.trans hfit1.1)
          simp only [VerifierProgram.require, completes_of_mem_support hfit1.2 ho,
            ↓reduceIte] at hcost
          exact isTotalQueryBound_pcsRun count height _ _ _ _ Q hcost (hfit.2 _) hroots hs hk
        · simp only [hlast, ↓reduceIte] at hcost
          exact isTotalQueryBound_pcsRun count height _ _ _ _ Q hcost (hfit.2 _) hroots hs hk
    · trivial

/-- The out-of-domain points of a root make `2 n` queries. -/
theorem isTotalQueryBound_oodPointsWithHash (shape : Shape)
    (root : Digest256) :
    IsTotalQueryBound (oodPointsWithHash callKeccak256 shape root) (2 * shape.n) := by
  unfold oodPointsWithHash
  refine (isTotalQueryBound_bind (isTotalQueryBound_mapM _ 1 (fun _ ↦
    isTotalQueryBound_queryH_bind _ fun _ ↦ isTotalQueryBound_pure' _ 0) _) fun _ ↦
      isTotalQueryBound_bind (isTotalQueryBound_mapM _ 1 (fun _ ↦
        isTotalQueryBound_queryH_bind _ fun _ ↦ isTotalQueryBound_pure' _ 0) _) fun _ ↦
          isTotalQueryBound_pure' _ 0).mono ?_
  simp only [List.length_range]
  omega

variable {logInvRate : ℕ}

/-- **The cost of the stock program of an opening**, at the height of level `0`. -/
theorem costs_stockClaimProgram (x : Statement logInvRate) {first next : Level} {rest : List Level}
    (hl : Model.zkLevels x.1.1.n x.1.1.logInvRate = first :: next :: rest)
    (oodPoints : List E × List E) :
    Costs first.logDomain (PcsProgram.stockClaimProgram x.1.1 x.1.2.1 x.1.2.2 oodPoints)
      (zkCost first.logDomain (Model.zkLevels x.1.1.n x.1.1.logInvRate)) fun _ ↦ True := by
  obtain ⟨hc, -⟩ := zkCostOK_all x.1.1.n (Nat.lt_succ_of_le x.2.1.2.1) x.1.1.logInvRate
    (Nat.lt_succ_of_le x.2.1.2.2.2) x.2.1
  rw [hl] at hc
  simp only [List.head?_cons, Option.map_some, Option.some.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  unfold PcsProgram.stockClaimProgram Model.verifyWhir
  rw [hl]
  exact costs_whirLevels _ 0 _ _ _ (by simp) hc.2

/-- **The verifier of a statement makes at most `2 n + 2 + zkVerifierCost n logInvRate / 4`
queries**: the out-of-domain points, the claim's hash and the seed's permutation, then the
program. -/
theorem isTotalQueryBound_verifyWithHash (x : Statement logInvRate) (proof : Proof) :
    IsTotalQueryBound (verifyWithHash callKeccak256 callKeccakF1600 x.1.1 x.1.2.1
      x.1.2.2 proof) (2 * x.1.1.n + 2 + zkVerifierCost x.1.1.n x.1.1.logInvRate / 4) := by
  obtain ⟨first, next, rest, hl⟩ := exists_zkLevels_cons x.2.1
  have hseed : ∀ c (claim : PcsClaim x.1.1.n), IsTotalQueryBound
      (claimSeedWithHash callKeccak256 callKeccakF1600 x.1.1 c claim) 2 := fun c claim ↦ by
    unfold claimSeedWithHash
    exact isTotalQueryBound_queryH_bind _ fun _ ↦ by
      simpa using isTotalQueryBound_queryF_bind _ (f := pure) (n := 0) fun _ ↦
        isTotalQueryBound_pure' _ 0
  unfold verifyWithHash
  simp only [x.2.1, ↓reduceIte, hl]
  refine (isTotalQueryBound_bind (isTotalQueryBound_oodPointsWithHash _ _) fun oodPoints ↦
    isTotalQueryBound_bind (hseed _ _) fun seed ↦ isTotalQueryBound_bind
      (n₁ := zkCost first.logDomain (Model.zkLevels x.1.1.n x.1.1.logInvRate) / 4) (n₂ := 0)
      (isTotalQueryBound_pcsRun _ first.logDomain _
        ⟨⟨seed, [], none⟩, proof,
          [(x.1.2.1.root, first.logDomain, x.1.1.lanes, x.1.1.lanes)], {}⟩
        _ _ _ (costs_stockClaimProgram x hl oodPoints)
        (PcsProgram.fits_verifyWhir x.1.1 x.1.2.1 x.1.2.2 oodPoints) ⟨by simp, by simp⟩ (by simp)
        (by simp)) fun o ↦ ?_).mono ?_
  · split <;> exact isTotalQueryBound_pure' _ 0
  · simp only [zkVerifierCost, hl, List.head?_cons, Option.map_some, Option.getD_some]
    omega

/-- **The verifier of the random-oracle model makes at most `128 + zkQueryBound` queries.** -/
theorem isTotalQueryBound_romVerifier (z : Statement logInvRate × Proof) :
    IsTotalQueryBound (romVerifier z) (128 + zkQueryBound) := by
  have hs := z.1.2.1
  obtain ⟨-, hq⟩ := zkCostOK_all z.1.1.1.n (Nat.lt_succ_of_le hs.2.1) z.1.1.1.logInvRate
    (Nat.lt_succ_of_le hs.2.2.2) hs
  have hn : z.1.1.1.n ≤ 32 := hs.2.1
  unfold romVerifier
  refine (isTotalQueryBound_bind (isTotalQueryBound_oodPointsWithHash _ _) fun _ ↦
    isTotalQueryBound_bind (isTotalQueryBound_verifyWithHash z.1 z.2) fun _ ↦
      isTotalQueryBound_pure' _ 0).mono ?_
  omega

end Queries

/-! ## Knowledge soundness at the root in the random-oracle model -/

section Knowledge

variable {logInvRate : ℕ}

/-- **Knowledge soundness at the root in the random-oracle model.** An adversary of `QA` queries
that outputs a statement and a proof makes the verifier, with Keccak-256 and Keccak-f random
oracles, accept with the doom event `BadRom` at the out-of-domain points that the verifier derives
and a log without failure with probability at most `(QA + 128 + zkQueryBound) 2^-securityBits`. -/
theorem leanPcs_knowledgeRom (A : OracleComp KeccakCalls (Statement logInvRate × Proof))
    (QA : ℕ) (hA : IsTotalQueryBound A QA) :
    Pr{let z ← (simulateQ loggedRO (A >>= fun a ↦ (a, ·) <$> romVerifier a)).run []}[
      z.1.2.2 = true ∧ BadRom z.1.1.1 (cacheOf z.2) z.1.2.1 ∧
        ¬ Fail (leanPcsSeedsOod (logInvRate := logInvRate)) z.2] ≤
      ((QA + (128 + zkQueryBound) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits := by
  refine le_trans (prEvent_mono _ _ (fun z ↦ z.1.2.2 = true ∧
    BadRom z.1.1.1 (cacheOf (offLog OodInput z.2)) z.1.2.1 ∧
      ¬ Fail (leanPcsSeeds (logInvRate := logInvRate)).toSeeds (offLog OodInput z.2))
    fun z hz ↦ ⟨hz.1,
        by rw [cacheOf_offLog, badRom_offTable]; exact hz.2.1,
        fun h ↦ hz.2.2 (fail_of_offLog OodInput
          (by simp [leanPcsSeeds, leanPcsSeedsOod]) h)⟩) ?_
  refine prEvent_le_of_forall_table_log OodInput _
    (fun (a : (Statement logInvRate × Proof) × (List E × List E) × Bool) ℓ ↦
      a.2.2 = true ∧ BadRom a.1.1 (cacheOf ℓ) a.2.1 ∧
        ¬ Fail (leanPcsSeeds (logInvRate := logInvRate)).toSeeds ℓ) fun g ↦ ?_
  have hY : IsTotalQueryBound (simulateQ (tableImpl OodInput g)
      (A >>= fun a ↦ (a, ·) <$> romVerifier a)) (QA + (128 + zkQueryBound)) :=
    isTotalQueryBound_tableImpl _ g (isTotalQueryBound_bind hA fun a ↦
      (isQueryBound_map_iff _ _ _ _ _).2 (isTotalQueryBound_romVerifier a))
  have hlt : (2 : ℝ≥0∞)⁻¹ ^ securityBits < 1 :=
    pow_lt_one₀ zero_le (ENNReal.inv_lt_one.2 ENNReal.one_lt_two) (by simp [securityBits])
  have h := romSound_of_accept (σ := leanPcsSeeds)
    (anyCert (tableHash g) (logInvRate := logInvRate))
    (rootOk_stmtHistory _) (fun x ↦ ⟨_, after_root _ x⟩) (rowsFit_anyProgram _)
    (anyCert_bound _) hlt _ (QA + (128 + zkQueryBound)) hY
    (fun a ℓ ↦ a.2.2 = true ∧ BadRom a.1.1 (cacheOf ℓ) a.2.1) fun a ℓ _ hl he ↦ ?_
  · simpa only [and_assoc] using h
  rw [← QueryImpl.simulateQ_compose, simulateQ_bind] at hl
  obtain ⟨z, -, hl⟩ := Option.bind_eq_some_iff.mp hl
  rw [simulateQ_map] at hl
  obtain ⟨r, hr, hra⟩ := Option.map_eq_some_iff.mp hl
  subst hra
  simp only [romVerifier, simulateQ_bind, simulateQ_pure, simulateQ_oodPointsWithHash,
    simulateQ_verifyWithHash, implH_compose_tableImpl, implF_compose_tableImpl] at hr
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hr
  obtain ⟨oodPoints, hood, accepted, hv, rfl⟩ := hr
  obtain ⟨hacc, hb⟩ := he
  dsimp only at hacc hb
  subst hacc
  exact ⟨z.1, accept_of_tableLook g ℓ z.1 z.2 hood hv hb⟩

end Knowledge

end

end LeanPcs.Sound
