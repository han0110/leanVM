/-
  LeanPcs.Sound.KnowledgeSoundness

  Knowledge soundness of leanPCS in the random-permutation model, for the commit-time extractor.
-/

module

public import LeanPcs.Sound.EndToEnd.Rpm
public import LeanPcs.Sound.Vcv
public import LeanPcs.Parameters.Layout
public import LeanVM.Protocol.ExperimentRpm
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.Rpm.Cost
import LeanVM.Protocol.Rpm.Duplex
import LeanPcs.Model.VerifierEq

/-!
# Knowledge soundness

`LeanPcs.knowledgeSoundness` proves `KnowledgeSoundness commitTimeExtractor`.

* **The decoded statement** (`decodeStatement`). The verifier decodes the shape from the claim's
  bytes at `logInvRate`. The bytes of the adversary's claim name its `n`, its commitment and its
  claim (`claimBytes_eq`), so the out-of-domain points and the extractor of the adversary's shape
  with its rate exponent set to `logInvRate` are those of the decoded statement.
* **The real break is the transfer event** (`prEvent_breaks_le_transfer`). The commit stage ends
  with the calls of the out-of-domain points, so the extractor replays them
  (`commitTimeExtractor_eq`) and picks the table of the word at the cut.
* **The transfer** (`prEvent_breaks_le_rom`): the run in two stages moves to the random-oracle
  model at the cost `rpmError`, for `Q + 64` queries and `(128 + zkQueryBound) 2^30` calls of the
  verifier.
* **The ideal game** (`prEvent_transfer_le_cut`): a private read of an out-of-domain label after
  the first stage gives a first touch before the cut, and `leanPcs_knowledgeCut` bounds the event.
* **The bound** (`breaks_bound_le`): for `Q + 2^14 < 2^128` the linear terms fit in
  `(Q + 2^14) 2^-128`, and the quadratic terms in `5 (Q + 2^14)^2 2^-256` (`quadratic_le`).
-/

namespace LeanPcs.Sound

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom LeanPcs.Params
open LeanVM.Protocol (Digest256)
open LeanVM.RpmVcv (transcriptCache DuplexVm hashBlocks)
open Common (PermutationEdges forwardLookup lazyRandomPermutationOracles)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

variable {logInvRate : ℕ}

/-! ## The decoded statement -/

/-- **The statement that `bytes` encode** at the rate exponent `logInvRate` (`decodeClaim`). -/
def decodeStatement (bytes : Bytes) : Option (Statement logInvRate) :=
  match h : decodeClaim logInvRate bytes with
  | none => none
  | some y => some ⟨y, (decodeClaim_eq_some h).1, (decodeClaim_eq_some h).2.1⟩

theorem decodeStatement_eq_some {bytes : Bytes} {x : Statement logInvRate} :
    decodeStatement bytes = some x ↔ decodeClaim logInvRate bytes = some x.1 := by
  unfold decodeStatement
  split
  · next h => simp [h]
  · next y h => simp [h, Subtype.ext_iff, eq_comm]

theorem decodeStatement_eq_none {bytes : Bytes} :
    decodeStatement (logInvRate := logInvRate) bytes = none ↔
      decodeClaim logInvRate bytes = none := by
  unfold decodeStatement
  split
  · next h => simp [h]
  · next y h => simp [h]

/-! ## The verifier with the two calls -/

/-- **The model verifier on bytes that decode to `x`** is the verifier of `x` with the two calls. -/
theorem verifyBytesWith_of_decode {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    {bytes : Bytes} {x : Statement logInvRate} (h : decodeClaim logInvRate bytes = some x.1)
    (proof : Proof) :
    Model.verifyBytesWith π logInvRate bytes proof =
      verifyWithHash (keccak256With π) π x.1.1 x.1.2.1 x.1.2.2 proof := by
  obtain ⟨⟨shape, commitment, claim⟩, hx⟩ := x
  rw [Model.verifyBytesWith, h]
  exact verifyWith_eq_withHash π _ _ _ _

/-- The model verifier rejects bytes that decode to no statement. -/
theorem verifyBytesWith_of_none {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    {bytes : Bytes} (h : decodeClaim logInvRate bytes = none) (proof : Proof) :
    Model.verifyBytesWith π logInvRate bytes proof = pure false := by
  rw [Model.verifyBytesWith, h]

/-- **The model verifier against the lazy permutation** is the verifier with the two calls over
it. -/
theorem lazy_verifyBytesWith {bytes : Bytes} {x : Statement logInvRate}
    (h : decodeClaim logInvRate bytes = some x.1) (proof : Proof) :
    simulateQ lazyRandomPermutationOracles (Model.verifyBytesWith Common.queryPermutation logInvRate
        bytes proof) =
      simulateQ keccakCallsOverRandomPermutation (verifyWithHash callKeccak256
        callKeccakF1600 x.1.1 x.1.2.1 x.1.2.2 proof) := by
  rw [← simulateQ_lazy_keccakCallsOverQueryPermutation, simulateQ_verifyWithHash,
    verifyBytesWith_of_decode _ h]
  rfl

theorem toOracleComp_mapM_queryPermutation (xs : List KeccakState) :
    Rpm.toOracleComp (xs.mapM Rpm.queryPermutation) = xs.mapM Common.queryPermutation := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, Rpm.toOracleComp_bind, Rpm.toOracleComp_queryPermutation,
      bind_pure_comp, Rpm.toOracleComp_map, ih]

/-- The out-of-domain points over the statement's `π`, read in VCVio. -/
theorem toOracleComp_oodPointsWith (shape : Shape) (root : Digest256) :
    Rpm.toOracleComp (oodPointsWith Rpm.queryPermutation shape root) =
      oodPointsWith Common.queryPermutation shape root := by
  rw [oodPointsWith_eq, oodPointsWith_eq]
  simp only [Rpm.toOracleComp_bind, Rpm.toOracleComp_pure, toOracleComp_mapM_queryPermutation]

/-- **The model verifier over the statement's `π`, read in VCVio, is the model verifier over
VCVio's.** -/
theorem toOracleComp_verifyBytesWith (bytes : Bytes) (proof : Proof) :
    Rpm.toOracleComp (Model.verifyBytesWith Rpm.queryPermutation logInvRate bytes proof) =
      Model.verifyBytesWith Common.queryPermutation logInvRate bytes proof := by
  rcases h : decodeClaim logInvRate bytes with _ | y
  · rw [verifyBytesWith_of_none _ h, verifyBytesWith_of_none _ h]
    rfl
  · let x : Statement logInvRate := ⟨y, (decodeClaim_eq_some h).1, (decodeClaim_eq_some h).2.1⟩
    rw [verifyBytesWith_of_decode _ (x := x) h, verifyBytesWith_of_decode _ (x := x) h]
    have h1 := simulateQ_verifyWithHash keccakCallsOverRpm x.1.1 x.1.2.1 x.1.2.2
      proof
    have h2 := simulateQ_verifyWithHash keccakCallsOverQueryPermutation x.1.1
      x.1.2.1 x.1.2.2 proof
    change _ = verifyWithHash (implH keccakCallsOverQueryPermutation)
      (implF keccakCallsOverQueryPermutation) x.1.1 x.1.2.1 x.1.2.2 proof
    rw [← h2]
    change Rpm.toOracleComp (verifyWithHash (implH keccakCallsOverRpm)
      (implF keccakCallsOverRpm) x.1.1 x.1.2.1 x.1.2.2 proof) = _
    rw [← h1, toOracleComp_simulateQ, toOracleComp_keccakCallsOverRpm]

/-! ## The stages in VCVio -/

section Stages

variable (adversary : KnowledgeSoundnessAdversary)

/-- **The commit stage in VCVio.** It runs `commit`, then the out-of-domain points of the root for
`16 ≤ n ≤ 32` (`recordedCommitStage` before its record). -/
def commitStage : OracleComp Common.RandomPermutationOracles
    (((Shape × Commitment) × adversary.State) × Option (List E × List E)) := do
  let ((shape, commitment), state) ← Rpm.toOracleComp adversary.commit
  let oodPoints ← if minVariables ≤ shape.n ∧ shape.n ≤ maxVariables then
      some <$> oodPointsWith Common.queryPermutation shape commitment.root
    else pure none
  return (((shape, commitment), state), oodPoints)

/-- **The open stage in VCVio.** It runs `open` and returns its claim with the shape and the
commitment. -/
def openStage (a : ((Shape × Commitment) × adversary.State) × Option (List E × List E)) :
    OracleComp Common.RandomPermutationOracles
      (((shape : Shape) × Commitment × PcsClaim shape.n) × Proof) :=
  (fun r ↦ (⟨a.1.1.1, a.1.1.2, r.1⟩, r.2)) <$> Rpm.toOracleComp (adversary.open a.1.1.1 a.1.2)

theorem toOracleComp_commitStage :
    Rpm.toOracleComp (do
      let ((shape, commitment), state) ← adversary.commit
      let oodPoints ← if minVariables ≤ shape.n ∧ shape.n ≤ maxVariables then
          some <$> oodPointsWith Rpm.queryPermutation shape commitment.root
        else pure none
      return (((shape, commitment), state), oodPoints)) = commitStage adversary := by
  rw [commitStage, Rpm.toOracleComp_bind]
  refine bind_congr fun a ↦ ?_
  obtain ⟨⟨shape, commitment⟩, state⟩ := a
  dsimp only
  split_ifs
  · simp only [Rpm.toOracleComp_bind, Rpm.toOracleComp_map, toOracleComp_oodPointsWith,
      Rpm.toOracleComp_pure]
  · simp only [Rpm.toOracleComp_bind, Rpm.toOracleComp_pure]

/-- The log of permutation calls only. -/
def callsLog (calls : List (Rpm.PermutationQuery × KeccakState)) : Rpm.Log :=
  calls.map fun e ↦ ⟨.permutation e.1, e.2⟩

theorem permutationCalls_callsLog (calls : List (Rpm.PermutationQuery × KeccakState)) :
    permutationCalls (callsLog calls) = calls := by
  induction calls with
  | nil => rfl
  | cons e calls ih =>
    rw [callsLog, List.map_cons, permutationCalls, List.filterMap_cons]
    exact congrArg (e :: ·) ih

theorem permutationCalls_transcriptOfVcv (T : Common.OracleQueryLog) :
    permutationCalls (transcriptOfVcv T) =
      (permutationQueriesVcv T).map fun e ↦ (queryOfVcv e.1, e.2) :=
  permutationQueries_transcriptOfVcv T

/-- The outcome with its transcript reduced to its permutation calls, which is all that the
extractor reads. -/
def stripOutcome (outcome : ExperimentOutcome) : ExperimentOutcome :=
  { outcome with transcript := callsLog (permutationCalls outcome.transcript) }

/-- **The statement's experiment, read in VCVio and run**, its transcript reduced to its calls, is
the commit stage with its calls recorded, then `open` and the verifier over the same lazy
permutation. -/
theorem knowledgeSoundnessExperiment_eq :
    stripOutcome <$> Common.runWithRandomPermutation
        (Rpm.toOracleComp (knowledgeSoundnessExperiment logInvRate adversary)) =
      do
        let p ← (simulateQ loggedRandomPermutationOracles (commitStage adversary)).run
          ([], [])
        let q ← (simulateQ lazyRandomPermutationOracles
          (Rpm.toOracleComp (adversary.open p.1.1.1.1 p.1.1.2))).run p.2.1
        let accepted ← (simulateQ lazyRandomPermutationOracles (Model.verifyBytesWith
          Common.queryPermutation logInvRate (claimBytes p.1.1.1.1 p.1.1.1.2 q.1.1)
            q.1.2)).run' q.2
        return ⟨{ p.1.1.1.1 with logInvRate := logInvRate }, p.1.1.1.2, p.1.2, q.1.1, accepted,
          callsLog (p.2.2.map fun e ↦ (queryOfVcv e.1, e.2))⟩ := by
  rw [← Common.runWithRandomPermutation_map, knowledgeSoundnessExperiment, recordedCommitStage,
    Rpm.toOracleComp_bind, toOracleComp_run_interp_recordQuery _ [] [] rfl,
    toOracleComp_commitStage, bind_map_left, map_bind]
  have hv : ∀ bytes proof, leanPcsVerifier Rpm.queryPermutation logInvRate bytes proof =
      Model.verifyBytesWith Rpm.queryPermutation logInvRate bytes proof :=
    Model.verifierAgrees _ Rpm.queryPermutation logInvRate
  simp only [hv, Rpm.toOracleComp_bind, Rpm.toOracleComp_pure, toOracleComp_verifyBytesWith,
    map_bind, map_pure, stripOutcome, permutationCalls_transcriptOfVcv]
  rw [Common.runWithRandomPermutation, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  have hL := logged_run (commitStage adversary) [] []
  rw [permutationQueriesVcv_nil] at hL
  let K : (((Shape × Commitment) × adversary.State) × Option (List E × List E)) ×
      PermutationEdges KeccakState × PermutationTranscript → ProbComp ExperimentOutcome :=
    fun r ↦ (fun x ↦ x.1) <$> (simulateQ lazyRandomPermutationOracles (do
      let a ← Rpm.toOracleComp (adversary.open r.1.1.1.1 r.1.1.2)
      let b ← Model.verifyBytesWith Common.queryPermutation logInvRate
        (claimBytes r.1.1.1.1 r.1.1.1.2 a.1) a.2
      pure ⟨{ r.1.1.1.1 with logInvRate := logInvRate }, r.1.1.1.2, r.1.2, a.1, b,
        callsLog (r.2.2.map fun e ↦ (queryOfVcv e.1, e.2))⟩)).run r.2.1
  refine (bind_map_left (fun p : ((((Shape × Commitment) × adversary.State) ×
      Option (List E × List E)) × Common.OracleQueryLog) × PermutationEdges KeccakState ↦
    (p.1.1, p.2, permutationQueriesVcv p.1.2)) _ K).symm.trans ?_
  rw [hL, bind_map_left]
  refine bind_congr fun p ↦ ?_
  simp only [K, simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    map_bind, map_pure, bind_map_left]

end Stages

/-! ## The out-of-domain points of the commit stage -/

section Points

/-- The permutation inputs of the out-of-domain points of a root, `z^(0)` then `z^(1)`. -/
def oodInputs (shape : Shape) (root : Digest256) : List KeccakState :=
  (List.range shape.n).map (oodState shape root 0) ++
    (List.range shape.n).map (oodState shape root 1)

/-- **The out-of-domain points of a root at the permutation answers `φ`.** -/
def oodPointsOf (φ : KeccakState → KeccakState) (shape : Shape) (root : Digest256) :
    List E × List E :=
  (((List.range shape.n).map (oodState shape root 0)).map (oodOfState ∘ φ),
    ((List.range shape.n).map (oodState shape root 1)).map (oodOfState ∘ φ))

/-- **The calls of the out-of-domain points** of a root, forward at its inputs, with the answers
`φ`. -/
def oodCalls (φ : KeccakState → KeccakState) (shape : Shape) (root : Digest256) :
    PermutationTranscript :=
  (oodInputs shape root).map fun y ↦ (.forward y, φ y)

/-- **The verifier's points from edges that answer the root's inputs** are the points at their
answers, and change no edge. -/
theorem run_oodPointsWithHash_keccakCalls {E : PermutationEdges KeccakState}
    {φ : KeccakState → KeccakState} {shape : Shape} {root : Digest256}
    (h : ∀ y ∈ oodInputs shape root, forwardLookup E y = some (φ y)) :
    (simulateQ keccakCallsOverRandomPermutation
        (oodPointsWithHash callKeccak256 shape root)).run E =
      pure (oodPointsOf φ shape root, E) := by
  rw [simulateQ_oodPointsWithHash]
  change (oodPointsWith lazyPermutationForward shape root).run E = _
  rw [oodPointsWith_eq, StateT.run_bind, run_mapM_lazyPermutationForward φ _
    fun y hy ↦ h y (List.mem_append_left _ hy), pure_bind, StateT.run_bind,
    run_mapM_lazyPermutationForward φ _ fun y hy ↦ h y (List.mem_append_right _ hy), pure_bind,
    StateT.run_pure]
  simp [oodPointsOf]

/-- **The replay of the recorded points** gives the points at the recorded answers. -/
theorem run_oodPointsWith_replayCalls (φ : KeccakState → KeccakState) (shape : Shape)
    (root : Digest256) (rest : List (Rpm.PermutationQuery × KeccakState)) :
    (oodPointsWith replayCalls shape root).run
        ((oodInputs shape root).map
          (fun x ↦ (Rpm.PermutationQuery.forward x, φ x)) ++ rest) =
      some (oodPointsOf φ shape root, rest) := by
  rw [oodPointsWith_eq, oodInputs, List.map_append, List.append_assoc, StateT.run_bind,
    run_mapM_replayCalls]
  simp only [Option.bind_eq_bind, Option.bind_some, StateT.run_bind, StateT.run_pure,
    run_mapM_replayCalls]
  simp [oodPointsOf]

/-- **The out-of-domain points with their calls recorded.** The answers are the final edges', the
calls are appended to the transcript, and the final edges answer them. -/
theorem logged_oodPointsWith (shape : Shape) (root : Digest256)
    {s : PermutationEdges KeccakState × PermutationTranscript} (hE : EdgesBij s.1)
    {z : (List E × List E) × PermutationEdges KeccakState × PermutationTranscript}
    (hz : z ∈ support ((simulateQ loggedRandomPermutationOracles
      (oodPointsWith Common.queryPermutation shape root)).run s)) :
    z.1 = oodPointsOf (edgeAnswer z.2.1) shape root ∧
      z.2.2 = s.2 ++ oodCalls (edgeAnswer z.2.1) shape root ∧
      ∀ y ∈ oodInputs shape root, forwardLookup z.2.1 y = some (edgeAnswer z.2.1 y) := by
  rw [oodPointsWith_eq] at hz
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨u, hu, v, hv, rfl⟩ := hz
  obtain ⟨h1, h2, h3⟩ := logged_mapM_queryPermutation _ hE u hu
  obtain ⟨hEu, -, -⟩ := logged_of_mem_support _ hE u hu
  obtain ⟨h1', h2', h3'⟩ := logged_mapM_queryPermutation _ hEu v hv
  obtain ⟨hEv, hsuf, -⟩ := logged_of_mem_support _ hEu v hv
  have hv0 : ∀ x ∈ (List.range shape.n).map (oodState shape root 0),
      forwardLookup v.2.1 x = some (edgeAnswer u.2.1 x) := fun x hx ↦
    forwardLookup_of_mem hEv.1 (hsuf.subset (Common.mem_of_fwdLookup_eq_some (h3 x hx)))
  have hsame : ∀ x ∈ (List.range shape.n).map (oodState shape root 0),
      edgeAnswer u.2.1 x = edgeAnswer v.2.1 x := fun x hx ↦ by
    simp [edgeAnswer, hv0 x hx]
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · simp only [oodPointsOf, h1, h1', List.map_map]
    exact Prod.ext (List.map_congr_left fun j hj ↦ congrArg oodOfState
      (hsame _ (List.mem_map_of_mem hj))) rfl
  · rw [h2', h2, oodCalls, oodInputs, List.map_append, List.append_assoc,
      List.map_congr_left fun x hx ↦ by rw [hsame x hx]]
  · rcases List.mem_append.mp hy with hy | hy
    · rw [← hsame y hy]
      exact hv0 y hy
    · exact h3' y hy

/-- **The calls of the commit stage.** Its edges are a partial bijection. For `16 ≤ n ≤ 32`, its
transcript ends with the calls of the root's out-of-domain points, which the edges answer, and
its points are the points at these answers. -/
theorem commitStage_support (adversary : KnowledgeSoundnessAdversary)
    {p : (((Shape × Commitment) × adversary.State) × Option (List E × List E)) ×
      PermutationEdges KeccakState × PermutationTranscript}
    (hp : p ∈ support ((simulateQ loggedRandomPermutationOracles
      (commitStage adversary)).run ([], [])))
    (hn : minVariables ≤ p.1.1.1.1.n ∧ p.1.1.1.1.n ≤ maxVariables) :
    EdgesBij p.2.1 ∧ ∃ T₀, p.2.2 = T₀ ++ oodCalls (edgeAnswer p.2.1) p.1.1.1.1
        p.1.1.1.2.root ∧
      p.1.2 = some (oodPointsOf (edgeAnswer p.2.1) p.1.1.1.1 p.1.1.1.2.root) ∧
      ∀ y ∈ oodInputs p.1.1.1.1 p.1.1.1.2.root,
        forwardLookup p.2.1 y = some (edgeAnswer p.2.1 y) := by
  have h0 : EdgesBij ([] : PermutationEdges KeccakState) := ⟨List.nodup_nil, List.nodup_nil⟩
  have hb := logged_of_mem_support _ (s := ([], [])) h0 p hp
  refine ⟨hb.1, ?_⟩
  rw [commitStage, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion₂] at hp
  obtain ⟨w, hw, hp⟩ := hp
  obtain ⟨⟨⟨shape, commitment⟩, state⟩, s₁⟩ := w
  have hE₁ := (logged_of_mem_support _ h0 _ hw).1
  dsimp only at hp
  split_ifs at hp with hn'
  · simp only [simulateQ_bind, simulateQ_map, simulateQ_pure, StateT.run_bind, StateT.run_map,
      StateT.run_pure, support_bind, support_map, support_pure, Set.mem_iUnion,
      Set.mem_image, Set.mem_singleton_iff] at hp
    obtain ⟨i, ⟨u, hu, rfl⟩, rfl⟩ := hp
    obtain ⟨h1, h2, h3⟩ := logged_oodPointsWith shape commitment.root hE₁ hu
    exact ⟨s₁.2, h2, by rw [h1], h3⟩
  · simp only [pure_bind, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hp
    subst hp
    exact absurd hn hn'

end Points

/-! ## The extractor on the commit stage -/

section Extractor

theorem commitTimeExtractor_callsLog (shape : Shape) (commitment : Commitment)
    (transcript : Rpm.Log) :
    commitTimeExtractor shape commitment (callsLog (permutationCalls transcript)) =
      commitTimeExtractor shape commitment transcript := by
  unfold commitTimeExtractor
  rw [permutationCalls_callsLog]

/-- **The commit-time extractor on the calls of a commit stage** that end with the root's
out-of-domain calls is the table that `(y_0, y_1)` picks from the word of the transcript at the
points of these calls. -/
theorem commitTimeExtractor_eq (x : Statement logInvRate) (T₀ : PermutationTranscript)
    (φ : KeccakState → KeccakState) :
    commitTimeExtractor x.1.1 x.1.2.1
        (callsLog ((T₀ ++ oodCalls φ x.1.1 x.1.2.1.root).map
          fun e ↦ (queryOfVcv e.1, e.2))) =
      ((code0 x.1.1).pick
          (rootWord x (transcriptCache (T₀ ++ oodCalls φ x.1.1 x.1.2.1.root)))
          (levelPoints x (oodPointsOf φ x.1.1 x.1.2.1.root))
          (x.1.2.1.oodValues.1, x.1.2.1.oodValues.2)).map
        fun f ↦ fold_add_mainVars x.2.1 ▸ f := by
  have hq : ∀ e : Common.PermutationQuery KeccakState × KeccakState,
      (queryToCommon (queryOfVcv e.1), e.2) = e := by
    rintro ⟨q | q, y⟩ <;> rfl
  have hS : ∀ L : List (Rpm.PermutationQuery × KeccakState),
      L = (T₀ ++ oodCalls φ x.1.1 x.1.2.1.root).map (fun e ↦ (queryOfVcv e.1, e.2)) →
      L.drop (L.length - 2 * x.1.1.n) =
        (oodInputs x.1.1 x.1.2.1.root).map
          (fun y ↦ (Rpm.PermutationQuery.forward y, φ y)) ++ [] := by
    rintro L rfl
    rw [List.append_nil, List.map_append, List.drop_left' (by simp [oodCalls, oodInputs]; omega)]
    simp [oodCalls, queryOfVcv]
  have hn := fold_add_mainVars x.2.1
  unfold commitTimeExtractor
  dsimp only
  rw [permutationCalls_callsLog, hS _ rfl, run_oodPointsWith_replayCalls]
  simp only [List.map_map, Function.comp_def, hq, List.map_id']
  have hl0 : (oodPointsOf φ x.1.1 x.1.2.1.root).1.length =
      (code0 x.1.1).level.fold + (code0 x.1.1).level.mainVars := by
    simp [oodPointsOf, hn]
  have hl1 : (oodPointsOf φ x.1.1 x.1.2.1.root).2.length =
      (code0 x.1.1).level.fold + (code0 x.1.1).level.mainVars := by
    simp [oodPointsOf, hn]
  dsimp only [bind, Option.bind]
  rw [dite_eq_left ⟨hl0, hl1, hn⟩]
  congr 2
  refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_) <;>
    simp [levelPoints, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl0 ▸ hi),
      List.getElem?_eq_getElem (hl1 ▸ hi)]

/-- **The picked table has the values `o` at the points `p`.** -/
theorem pick_spec {C : ZkCode} {W : Word}
    {p : Vector E (C.level.fold + C.level.mainVars) × Vector E (C.level.fold + C.level.mainVars)}
    {o : E × E} {f : Vector K (2 ^ (C.level.fold + C.level.mainVars))} (h : C.pick W p o = some f) :
    multilinearEval (f.toList.map ofK) p.1.toList = o.1 ∧
      multilinearEval (f.toList.map ofK) p.2.toList = o.2 := by
  classical
  unfold ZkCode.pick at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  obtain ⟨U, -, hans, hf⟩ := hex.choose_spec
  rw [← Vector.toList_map, hf, LeanVM.Protocol.EndToEnd.Front.multilinearEval_eq_evalMle,
    LeanVM.Protocol.EndToEnd.Front.multilinearEval_eq_evalMle]
  exact Prod.mk.inj hans

theorem toList_cast {m n : ℕ} (e : m = n) (f : Vector K (2 ^ m)) : (e ▸ f).toList = f.toList := by
  subst e
  rfl

theorem toList_levelPoints (x : Statement logInvRate) {oodPoints : List E × List E}
    (h0 : oodPoints.1.length = x.1.1.n) (h1 : oodPoints.2.length = x.1.1.n) :
    (levelPoints x oodPoints).1.toList = oodPoints.1 ∧
      (levelPoints x oodPoints).2.toList = oodPoints.2 := by
  have hn := fold_add_mainVars x.2.1
  constructor <;> refine List.ext_getElem (by simp [hn, h0, h1]) fun i hi hi' ↦ ?_ <;>
    simp [levelPoints, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- **A break of an outcome of the commit stage** is the claim false for every table that
`(y_0, y_1)` picks from the word of the transcript at the points of the decoded statement. -/
theorem breaks_imp (x : Statement logInvRate) {shape : Shape} {c : Commitment}
    {claim : PcsClaim shape.n}
    (hb : claimBytes x.1.1 x.1.2.1 x.1.2.2 = claimBytes shape c claim)
    (T₀ : PermutationTranscript) (φ : KeccakState → KeccakState) (accepted : Bool)
    (h : BreaksKnowledgeSoundness commitTimeExtractor
      ⟨{ shape with logInvRate := logInvRate }, c, some (oodPointsOf φ shape c.root), claim,
        accepted,
        callsLog ((T₀ ++ oodCalls φ shape c.root).map fun e ↦ (queryOfVcv e.1, e.2))⟩) :
    accepted = true ∧ ∀ f, (code0 x.1.1).pick
      (rootWord x (transcriptCache (T₀ ++ oodCalls φ x.1.1 x.1.2.1.root)))
      (levelPoints x (oodPointsOf φ x.1.1 x.1.2.1.root))
      (x.1.2.1.oodValues.1, x.1.2.1.oodValues.2) = some f → ¬ (stmtClaim x).Holds f := by
  obtain ⟨y, hv, hρ⟩ := x
  obtain rfl : y = ⟨{ shape with logInvRate := logInvRate }, c, claim⟩ := by
    obtain ⟨⟨n, ρ'⟩, c', claim'⟩ := y
    obtain rfl : ρ' = logInvRate := hρ
    exact claimBytes_eq hb
  change BreaksKnowledgeSoundness _ ⟨{ shape with logInvRate := logInvRate }, c,
    some (oodPointsOf φ { shape with logInvRate := logInvRate } c.root), claim, accepted,
    callsLog ((T₀ ++ oodCalls φ { shape with logInvRate := logInvRate } c.root).map
      fun e ↦ (queryOfVcv e.1, e.2))⟩ at h
  obtain ⟨hacc, hext⟩ := h
  refine ⟨hacc, fun f hf hholds ↦ ?_⟩
  have hx := commitTimeExtractor_eq ⟨_, hv, hρ⟩ T₀ φ
  rw [hf, Option.map_some] at hx
  have hl : (oodPointsOf φ { shape with logInvRate := logInvRate } c.root).1.length = shape.n ∧
      (oodPointsOf φ { shape with logInvRate := logInvRate } c.root).2.length = shape.n := by
    simp [oodPointsOf]
  obtain ⟨hl0, hl1⟩ := toList_levelPoints ⟨_, hv, hρ⟩ hl.1 hl.2
  obtain ⟨he0, he1⟩ := pick_spec hf
  refine hext ⟨_, hx, ?_, _, rfl, ?_, ?_⟩
  · rw [PcsClaim.Holds, toList_cast]
    simpa [stmtClaim, PcsClaim.Holds, Vector.toList_cast] using hholds
  · rw [toList_cast]
    rw [hl0] at he0
    simpa only [oodPointsOf] using he0
  · rw [toList_cast]
    rw [hl1] at he1
    simpa only [oodPointsOf] using he1

end Extractor

/-! ## The real break is the transfer event -/

section Transfer

/-- The first stage of the open stage against the lazy permutation is its run with its calls
recorded, the record dropped. -/
theorem run_lazy_eq_logged {α : Type} (X : OracleComp Common.RandomPermutationOracles α)
    (E : PermutationEdges KeccakState) (T : PermutationTranscript) :
    (simulateQ lazyRandomPermutationOracles X).run E =
      (fun z ↦ (z.1, z.2.1)) <$> (simulateQ loggedRandomPermutationOracles X).run (E, T) := by
  induction X using OracleComp.inductionOn generalizing E T with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with n | q
    · simp [loggedRandomPermutationOracles, lazyRandomPermutationOracles]
      exact bind_congr fun u ↦ ih u E T
    · simp [loggedRandomPermutationOracles, lazyRandomPermutationOracles]
      exact bind_congr fun a ↦ ih a.1 a.2 _

variable (logInvRate)

/-- **The verifier of the transfer.** It is the verifier of the random-oracle model on the
decoded statement, and a rejection before any call if the bytes decode to none. -/
def markedVerifier (y : ((shape : Shape) × Commitment × PcsClaim shape.n) × Proof) :
    OracleComp KeccakCalls ((List E × List E) × Bool) :=
  match decodeStatement (logInvRate := logInvRate) (claimBytes y.1.1 y.1.2.1 y.1.2.2)
  with
  | some x => romVerifier (x, y.2)
  | none => pure (([], []), false)

variable {logInvRate} (logInvRate)

/-- **The transfer event** at the cache `z.1.2` of the cut. The opened shape and commitment are
the committed ones, the verifier accepts, and the claim of the decoded statement is false for the
table that `(y_0, y_1)` picks from the word of the root at the cut and the points that the
verifier returns. -/
def TransferEvent {σ : Type}
    (z : ((((Shape × Commitment) × σ) × Option (List E × List E)) × KeccakCalls.QueryCache) ×
      (((shape : Shape) × Commitment × PcsClaim shape.n) × Proof) × ((List E × List E) × Bool)) :
    Prop :=
  z.1.1.1.1.1 = z.2.1.1.1 ∧ z.1.1.1.1.2 = z.2.1.1.2.1 ∧ z.2.2.2 = true ∧
    ∃ x : Statement logInvRate,
      decodeStatement (claimBytes z.2.1.1.1 z.2.1.1.2.1 z.2.1.1.2.2) = some x ∧
      ∀ f, (code0 x.1.1).pick (rootWord x z.1.2) (levelPoints x z.2.2.1)
        (x.1.2.1.oodValues.1, x.1.2.1.oodValues.2) = some f → ¬ (stmtClaim x).Holds f

variable {logInvRate}

/-- **A break of the experiment is the transfer event**, in the run of the two stages with the
calls of the commit stage recorded and the verifier of the transfer. -/
theorem prEvent_breaks_le_transfer (adversary : KnowledgeSoundnessAdversary) :
    Pr{let z ← Common.runWithRandomPermutation
        (Rpm.toOracleComp (knowledgeSoundnessExperiment logInvRate adversary))}[
      BreaksKnowledgeSoundness commitTimeExtractor z] ≤
      Pr{let z ← LeanVM.RpmVcv.runAdversaryThenStaged (commitStage adversary)
          (openStage adversary) (markedVerifier logInvRate)}[
        TransferEvent logInvRate ((z.1.1, transcriptCache z.1.2), z.2)] := by
  have hstrip : ∀ o, BreaksKnowledgeSoundness commitTimeExtractor (stripOutcome o) ↔
      BreaksKnowledgeSoundness commitTimeExtractor o := fun o ↦ by
    simp only [BreaksKnowledgeSoundness, stripOutcome, commitTimeExtractor_callsLog]
  have h0 := prEvent_map (Common.runWithRandomPermutation
    (Rpm.toOracleComp (knowledgeSoundnessExperiment logInvRate adversary))) stripOutcome
    (BreaksKnowledgeSoundness commitTimeExtractor)
  simp only [hstrip] at h0
  rw [← h0, knowledgeSoundnessExperiment_eq, LeanVM.RpmVcv.runAdversaryThenStaged]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
  rw [run_lazy_eq_logged _ _ p.2.2, bind_map_left, openStage, simulateQ_map, StateT.run_map,
    bind_map_left]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun q hq ↦ ?_
  rcases hx : decodeStatement (logInvRate := logInvRate)
    (claimBytes p.1.1.1.1 p.1.1.1.2 q.1.1) with _ | x
  · refine le_trans (le_of_eq ?_) zero_le
    simp [verifyBytesWith_of_none _ (decodeStatement_eq_none.mp hx), BreaksKnowledgeSoundness]
  have hd := decodeStatement_eq_some.mp hx
  obtain ⟨hv, -, hbytes⟩ := decodeClaim_eq_some hd
  have hx1 := claimBytes_eq (logInvRate := logInvRate) hbytes
  have hn : x.1.1.n = p.1.1.1.1.n := (congrArg Shape.n (Sigma.mk.inj hx1).1 :)
  have hrange : minVariables ≤ p.1.1.1.1.n ∧ p.1.1.1.1.n ≤ maxVariables :=
    ⟨hn ▸ hv.1, hn ▸ hv.2.1⟩
  obtain ⟨hE, T₀, hT, hood, hhit⟩ := commitStage_support adversary hp hrange
  obtain ⟨hB, hsuf, -⟩ := logged_of_mem_support _ (s := (p.2.1, p.2.2)) hE q hq
  have hin : oodInputs x.1.1 x.1.2.1.root = oodInputs p.1.1.1.1 p.1.1.1.2.root :=
    (congrArg (fun y : (s : Shape) × Commitment × PcsClaim s.n ↦ oodInputs y.1 y.2.1.root) hx1 :)
  rw [← hin] at hhit
  have hhit' : ∀ y ∈ oodInputs x.1.1 x.1.2.1.root,
      forwardLookup q.2.1 y = some (edgeAnswer p.2.1 y) := fun y hy ↦
    forwardLookup_of_mem hB.1 (hsuf.subset (Common.mem_of_fwdLookup_eq_some (hhit y hy)))
  have hmark : (simulateQ keccakCallsOverRandomPermutation
      (markedVerifier logInvRate (⟨p.1.1.1.1, p.1.1.1.2, q.1.1⟩, q.1.2))).run' q.2.1 =
      (fun b ↦ (oodPointsOf (edgeAnswer p.2.1) x.1.1 x.1.2.1.root, b)) <$>
        (simulateQ keccakCallsOverRandomPermutation (verifyWithHash callKeccak256
          callKeccakF1600 x.1.1 x.1.2.1 x.1.2.2 q.1.2)).run' q.2.1 := by
    simp only [markedVerifier, hx, romVerifier, simulateQ_bind, simulateQ_pure, StateT.run'_eq,
      StateT.run_bind, run_oodPointsWithHash_keccakCalls hhit', pure_bind, StateT.run_pure,
      map_bind, map_pure]
    rw [Functor.map_map, map_eq_bind_pure_comp]
    rfl
  rw [lazy_verifyBytesWith hd, hmark, bind_map_left]
  simp only [bind_pure_comp, prEvent_map]
  rw [hT, hood]
  refine prEvent_mono _ _ _ fun b hb ↦ ?_
  obtain ⟨hacc, hpick⟩ := breaks_imp x hbytes T₀ (edgeAnswer p.2.1) b hb
  refine ⟨rfl, rfl, hacc, x, hx, fun f hf ↦ hpick f ?_⟩
  rwa [oodCalls, ← hin] at hf

end Transfer

/-! ## The calls of the two stages -/

section Cost

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β γ δ : Type}

/-- **A computation inserted between two stages adds its cost.** -/
theorem queryCostAtMost_insert {X : OracleComp spec α} {f : α → OracleComp spec β}
    {h : α → γ → OracleComp spec δ} {g : α → OracleComp spec γ} {w : ι → ℕ} {Q m : ℕ}
    (hX : Common.QueryCostAtMost (X >>= f) w Q)
    (hg : ∀ a, Common.QueryCostAtMost (g a) w m)
    (hf : ∀ a c b, Common.QueryCostAtMost (f a) w b → Common.QueryCostAtMost (h a c) w b) :
    Common.QueryCostAtMost (X >>= fun a ↦ g a >>= fun c ↦ h a c) w (Q + m) := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a =>
    rw [pure_bind] at hX ⊢
    rw [Nat.add_comm]
    exact (hg a).bind fun c ↦ hf a c Q hX
  | query_bind t k ih =>
    rw [bind_assoc, Common.isWeightBound_query_bind_iff] at hX
    rw [bind_assoc, Common.isWeightBound_query_bind_iff]
    exact ⟨by omega, fun u ↦ (ih u (hX.2 u)).mono (by omega)⟩

/-- **A query inserted between two stages adds one to their count.** -/
theorem isTotalQueryBound_insert {X : OracleComp spec α} {f : α → OracleComp spec β}
    {g : α → OracleComp spec γ} {Q m : ℕ} (hX : IsTotalQueryBound (X >>= f) Q)
    (hg : ∀ a, IsTotalQueryBound (g a) m) :
    IsTotalQueryBound (X >>= fun a ↦ g a >>= fun _ ↦ f a) (Q + m) := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a =>
    rw [pure_bind] at hX ⊢
    rw [Nat.add_comm]
    exact isTotalQueryBound_bind (hg a) fun _ ↦ hX
  | query_bind t k ih =>
    rw [bind_assoc, isTotalQueryBound_query_bind_iff] at hX
    rw [bind_assoc, isTotalQueryBound_query_bind_iff]
    exact ⟨by omega, fun u ↦ (ih u (hX.2 u)).mono (by omega)⟩

end Cost

theorem queryCostAtMost_mapM_queryPermutation (xs : List KeccakState) :
    Common.QueryCostAtMost (xs.mapM Common.queryPermutation) Common.permutationCallCost
      xs.length := by
  induction xs with
  | nil => exact Common.isWeightBound_pure _ _ _
  | cons x xs ih =>
    rw [List.mapM_cons, List.length_cons, Nat.add_comm]
    exact (Common.isWeightBound_query _ _).bind fun _ ↦ ih.bind fun _ ↦
      Common.isWeightBound_pure _ _ 0

/-- The out-of-domain points make `2 n` calls of `π`. -/
theorem queryCostAtMost_oodPointsWith (shape : Shape) (root : Digest256) :
    Common.QueryCostAtMost (oodPointsWith Common.queryPermutation shape root)
      Common.permutationCallCost (2 * shape.n) := by
  rw [oodPointsWith_eq]
  refine ((queryCostAtMost_mapM_queryPermutation _).bind fun ys0 ↦
    (queryCostAtMost_mapM_queryPermutation _).bind fun ys1 ↦
      Common.isWeightBound_pure (ys0.map oodOfState, ys1.map oodOfState) _ 0).mono ?_
  simp only [List.length_map, List.length_range]
  omega

/-- **The two stages make at most `Q + 64` calls of `π` and `π⁻¹`**, the adversary's `Q` and the
`2 n ≤ 64` calls of the out-of-domain points. -/
theorem queryCostAtMost_stages {adversary : KnowledgeSoundnessAdversary} {Q : ℕ}
    (hQ : adversary.QueriesAtMost Q) :
    Common.QueryCostAtMost (commitStage adversary >>= openStage adversary)
      Common.permutationCallCost (Q + 64) := by
  rw [KnowledgeSoundnessAdversary.QueriesAtMost, Rpm.queryCostAtMost_permutationCallCost_iff,
    Rpm.toOracleComp_bind] at hQ
  let g : (Shape × Commitment) × adversary.State →
      OracleComp Common.RandomPermutationOracles (Option (List E × List E)) := fun a ↦
    if minVariables ≤ a.1.1.n ∧ a.1.1.n ≤ maxVariables then
      some <$> oodPointsWith Common.queryPermutation a.1.1 a.1.2.root
    else pure none
  have hc : commitStage adversary >>= openStage adversary =
      Rpm.toOracleComp adversary.commit >>= fun a ↦ g a >>= fun o ↦ openStage adversary (a, o) := by
    rw [commitStage, bind_assoc]
    refine bind_congr fun a ↦ ?_
    obtain ⟨⟨shape, commitment⟩, state⟩ := a
    simp only [g]
    split_ifs <;> simp only [bind_assoc, pure_bind]
  have hQ' : Common.QueryCostAtMost (Rpm.toOracleComp adversary.commit >>= fun a ↦
      Rpm.toOracleComp ((fun _ ↦ PUnit.unit) <$> adversary.open a.1.1 a.2))
        Common.permutationCallCost Q := by
    refine (congrArg (Common.QueryCostAtMost · Common.permutationCallCost Q)
      (bind_congr fun a ↦ ?_)).mp hQ
    obtain ⟨⟨shape, commitment⟩, state⟩ := a
    rfl
  rw [hc]
  refine queryCostAtMost_insert hQ' (fun a ↦ ?_) fun a o b hb ↦ ?_
  · simp only [g]
    split_ifs with hn
    · refine Common.isWeightBound_map _ ((queryCostAtMost_oodPointsWith _ _).mono ?_)
      have := hn.2
      simp only [maxVariables] at this
      omega
    · exact Common.isWeightBound_pure _ _ _
  · rw [Rpm.toOracleComp_map] at hb
    exact (isQueryBound_map_iff _ _ _ _ _).2 ((isQueryBound_map_iff _ _ _ _ _).1 hb)

/-! ## The transfer -/

theorem duplexVm_markedVerifier (y : ((shape : Shape) × Commitment × PcsClaim shape.n) × Proof) :
    DuplexVm (markedVerifier logInvRate y) [] := by
  unfold markedVerifier
  split
  · exact duplexVm_romVerifier _
  · trivial

theorem isWeightBound_markedVerifier
    (y : ((shape : Shape) × Commitment × PcsClaim shape.n) × Proof) :
    Common.QueryCostAtMost (markedVerifier logInvRate y) hashBlocks
      ((128 + zkQueryBound) * 2 ^ 30) := by
  unfold markedVerifier
  split
  · exact isWeightBound_romVerifier _
  · exact Common.isWeightBound_pure _ _ _

section Rom

/-- **The transfer of a break to the random-oracle model** (`rpmRunStaged_le_det`, then
`detRun_le_rom_staged`). A break has at most the probability of the transfer event at the cache of
the cut, for some adversary in two stages of at most `Q + 64` queries to the two random oracles,
plus `rpmError (Q + 64 + (128 + zkQueryBound) 2^30)`. -/
theorem prEvent_breaks_le_rom (adversary : KnowledgeSoundnessAdversary) {Q : ℕ}
    (hQ : adversary.QueriesAtMost Q) :
    ∃ (S : Type)
      (A₁ : OracleComp KeccakCalls
        ((((Shape × Commitment) × adversary.State) × Option (List E × List E)) × S))
      (A₂ : (((Shape × Commitment) × adversary.State) × Option (List E × List E)) × S →
        OracleComp KeccakCalls (((shape : Shape) × Commitment × PcsClaim shape.n) × Proof)),
      (A₁ >>= A₂).IsTotalQueryBound (Q + 64) ∧
        Pr{let z ← Common.runWithRandomPermutation
            (Rpm.toOracleComp (knowledgeSoundnessExperiment logInvRate adversary))}[
          BreaksKnowledgeSoundness commitTimeExtractor z] ≤
          Pr{let z ← LeanVM.RpmVcv.romRunStaged A₁ A₂ (markedVerifier logInvRate)}[
            TransferEvent logInvRate z] +
            rpmError (Q + 64 + (128 + zkQueryBound) * 2 ^ 30) := by
  obtain ⟨S, A₁, A₂, hA, hle⟩ := LeanVM.RpmVcv.rpmRunStaged_le_det (queryCostAtMost_stages hQ)
    (markedVerifier logInvRate)
    fun z ↦ TransferEvent logInvRate ((z.1.1, transcriptCache z.1.2), z.2)
  obtain ⟨S', B₁, B₂, hB, hle'⟩ := LeanVM.RpmVcv.detRun_le_rom_staged A₁ A₂
    (markedVerifier logInvRate) duplexVm_markedVerifier hA isWeightBound_markedVerifier
    fun w ↦ TransferEvent logInvRate ((w.1.1.1, w.1.2), w.2)
  refine ⟨_, (fun b ↦ (b.1.1, b)) <$> B₁, fun b ↦ B₂ b.2, ?_, ?_⟩
  · rw [bind_map_left]
    exact hB
  · refine (prEvent_breaks_le_transfer adversary).trans (hle.trans (hle'.trans ?_))
    refine add_le_add (le_of_eq ?_) le_rfl
    have h : (fun w ↦ ((w.1.1.1, w.1.2), w.2)) <$>
        LeanVM.RpmVcv.romRunStaged B₁ B₂ (markedVerifier logInvRate) =
        LeanVM.RpmVcv.romRunStaged ((fun b ↦ (b.1.1, b)) <$> B₁) (fun b ↦ B₂ b.2)
          (markedVerifier logInvRate) := by
      simp only [LeanVM.RpmVcv.romRunStaged, simulateQ_map, StateT.run_map, bind_map_left,
        map_bind, map_pure]
    rw [← h, prEvent_map]

end Rom

/-! ## The ideal game -/

/-- **A private read of an out-of-domain input is neutral** for the output of what follows, in
the random-oracle model (eager sampling of the out-of-domain inputs). -/
theorem map_fst_run_callKeccak256 {β : Type} {b : Bytes} (hb : OodInput b)
    (X : OracleComp KeccakCalls β) (c : KeccakCalls.QueryCache) :
    Prod.fst <$> (simulateQ KeccakCalls.randomOracle (callKeccak256 b >>= fun _ ↦ X)).run c =ᵈ
      Prod.fst <$> (simulateQ KeccakCalls.randomOracle X).run c := by
  have h1 := map_run_randomOracle_evalDistEq_eager OodInput
    (callKeccak256 b >>= fun _ ↦ X) c
  have h2 := map_run_randomOracle_evalDistEq_eager OodInput X c
  have he : ∀ g, (simulateQ (eagerImpl OodInput g) (callKeccak256 b >>= fun _ ↦ X)).run
      c = (simulateQ (eagerImpl OodInput g) X).run c := fun g ↦ by
    simp [callKeccak256, eagerImpl, hb]
  simp only [he] at h1
  have h := (h1.trans h2.symm).map Prod.fst
  simpa [Functor.map_map] using h

/-- A run with its log only appends to the log. -/
theorem prefix_of_mem_support_loggedRO {β : Type} (X : OracleComp KeccakCalls β) :
    ∀ {L : Log}, ∀ z ∈ support ((simulateQ loggedRO X).run L), L <+: z.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro L z hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact List.prefix_refl _
  | query_bind t k ih =>
    intro L z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    refine List.IsPrefix.trans ?_ (ih w.1 z hz)
    simp only [loggedRO, StateT.run_mk] at hw
    split at hw
    · rw [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact List.prefix_refl _
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
      obtain ⟨u, -, rfl⟩ := hw
      rcases t with x | s <;> exact List.prefix_append _ _

/-- **A first touch before the cut.** If the log before the cut `L` has an entry at a label of a
row, a later log has a first touch of the row before the cut. -/
theorem exists_firstTouch {L ℓ : Log} (hL : L <+: ℓ) {s : ValidShape logInvRate} {r : Digest256}
    {i : ℕ} (hi : i < L.length) {k : Fin 2 × Fin s.1.n} {d : Digest256}
    (he : L[i]? = some (.inl (rowLabel s r k, d))) :
    ∃ j < L.length, firstTouch ℓ j s r := by
  classical
  obtain ⟨t, rfl⟩ := hL
  have hP : ∃ j, ∃ (k : Fin 2 × Fin s.1.n) (d : Digest256),
      (L ++ t)[j]? = some (Sum.inl (rowLabel s r k, d) : Entry) :=
    ⟨i, k, d, by rw [← he]; exact List.getElem?_append_left hi⟩
  refine ⟨Nat.find hP, (Nat.find_min' hP ⟨k, d, ?_⟩).trans_lt hi, Nat.find_spec hP,
    fun k' ↦ ?_⟩
  · rw [← he]; exact List.getElem?_append_left hi
  · by_contra hk
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hk
    obtain ⟨i', hi', he', -⟩ := (lookH_eq_some_iff _ _ _).mp hv
    have hlt : i' < Nat.find hP := by
      have := List.length_take_le (Nat.find hP) (L ++ t)
      simp only [List.length_take] at hi'
      omega
    refine Nat.find_min hP hlt ⟨k', v, ?_⟩
    rw [← he', ← List.getElem?_eq_getElem, List.getElem?_take_of_lt hlt]

section Ideal

/-- **The private read** of an out-of-domain label leaves an entry at it, keeps the word of every
root, and appends to the log. -/
theorem privateRead_support {L₁ : Log} {b : Bytes} (hb : OodInput b)
    {z : Digest256 × Log} (hz : z ∈ support ((simulateQ loggedRO (callKeccak256 b)).run L₁)) :
    (∃ i < z.2.length, ∃ d, z.2[i]? = some (.inl (b, d))) ∧
      (∀ x : Statement logInvRate, rootWord x (cacheOf z.2) = rootWord x (cacheOf L₁)) ∧
      L₁ <+: z.2 := by
  simp only [callKeccak256, simulateQ_spec_query, loggedRO, StateT.run_mk] at hz
  split at hz
  · next u hu =>
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨i, hi, he, -⟩ := (lookH_eq_some_iff _ _ _).mp hu
    exact ⟨⟨i, hi, u, by rw [List.getElem?_eq_getElem hi, he]⟩, fun _ ↦ rfl,
      List.prefix_refl _⟩
  · next hu =>
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨⟨L₁.length, by simp [logRecord], u, by simp [logRecord]⟩, fun x ↦ ?_,
      List.prefix_append _ _⟩
    rw [cacheOf_logRecord _ _ _ hu, ← rootWord_offTable, offTable_cacheQuery OodInput hb,
      rootWord_offTable]

variable {α β S γ : Type}

/-- The statement and the proof of the open stage, `x₀` and no proof if its bytes decode to
none. -/
def toStatement (x₀ : Statement logInvRate)
    (y : ((shape : Shape) × Commitment × PcsClaim shape.n) × Proof) :
    Statement logInvRate × Proof :=
  match decodeStatement (logInvRate := logInvRate) (claimBytes y.1.1 y.1.2.1 y.1.2.2)
  with
  | some x => (x, y.2)
  | none => (x₀, [])

/-- **The private read** of the root's out-of-domain label `(0, 0)`, its answer discarded. -/
def privateRead (a : (Shape × Commitment) × α) : OracleComp KeccakCalls Unit :=
  (fun _ ↦ ()) <$> callKeccak256 (oodLabel a.1.1 a.1.2.root 0 0)

/-- **The adversary of the ideal game** runs the first stage, the private read and the second
stage. -/
def idealAdversary (A₁ : OracleComp KeccakCalls ((((Shape × Commitment) × α) × β) × S))
    (A₂ : (((Shape × Commitment) × α) × β) × S → OracleComp KeccakCalls γ)
    (out : γ → Statement logInvRate × Proof) :
    OracleComp KeccakCalls (Statement logInvRate × Proof) :=
  A₁ >>= fun a ↦ privateRead a.1.1 >>= fun _ ↦ out <$> A₂ a

/-- **The transfer event is at most the event at the cut of the ideal game.** A transfer event
of the staged run gives an accepted proof with `BadCut` in the logged ideal game. -/
theorem prEvent_transfer_le_cut (x₀ : Statement logInvRate)
    (A₁ : OracleComp KeccakCalls ((((Shape × Commitment) × α) × Option (List E × List E)) × S))
    (A₂ : (((Shape × Commitment) × α) × Option (List E × List E)) × S →
      OracleComp KeccakCalls (((shape : Shape) × Commitment × PcsClaim shape.n) × Proof)) :
    Pr{let z ← LeanVM.RpmVcv.romRunStaged A₁ A₂ (markedVerifier logInvRate)}[
      TransferEvent logInvRate z] ≤
      Pr{let z ← (simulateQ loggedRO (idealAdversary A₁ A₂ (toStatement x₀) >>= fun a ↦
          (a, ·) <$> romVerifier a)).run []}[
        z.1.2.2 = true ∧ BadCut z.1.1.1 z.1.2.1 z.2] := by
  rw [LeanVM.RpmVcv.romRunStaged, ← map_run_simulateQ_loggedRO_nil, bind_map_left, idealAdversary,
    bind_assoc, simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
  let Y := A₂ p.1 >>= fun y ↦ (y, ·) <$> markedVerifier logInvRate y
  have hY : (do
      let q ← (simulateQ KeccakCalls.randomOracle (A₂ p.1)).run (cacheOf p.2)
      let r ← (simulateQ KeccakCalls.randomOracle (markedVerifier logInvRate q.1)).run q.2
      pure ((p.1.1, cacheOf p.2), q.1, r.1)) =
      (fun w ↦ ((p.1.1, cacheOf p.2), w.1.1, w.1.2)) <$>
        (simulateQ KeccakCalls.randomOracle Y).run (cacheOf p.2) := by
    simp [Y, StateT.run_bind, map_bind]
  rw [hY, prEvent_map]
  have hb : OodInput (oodLabel p.1.1.1.1.1 p.1.1.1.1.2.root 0 0) :=
    length_oodLabel _ _ _ _
  have hN := (map_fst_run_callKeccak256 hb Y (cacheOf p.2)).prEvent_eq
    (fun x ↦ TransferEvent logInvRate ((p.1.1, cacheOf p.2), x.1, x.2))
  rw [prEvent_map, prEvent_map] at hN
  refine (le_of_eq hN.symm).trans ?_
  rw [← map_run_simulateQ_loggedRO, prEvent_map]
  simp only [privateRead, Y, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
    bind_assoc, bind_map_left]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun u hu ↦ ?_
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun v hv ↦ ?_
  rw [prEvent_map, prEvent_map]
  obtain ⟨⟨i, hi, d, he⟩, hword, -⟩ := privateRead_support hb hu
  have hLv := prefix_of_mem_support_loggedRO _ v hv
  rcases hy : decodeStatement (logInvRate := logInvRate)
    (claimBytes v.1.1.1 v.1.1.2.1 v.1.1.2.2) with _ | x
  · refine le_trans (le_of_eq ?_) zero_le
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz ↦ ?_
    obtain ⟨-, -, -, x, hx, -⟩ := hz
    rw [hy] at hx
    simp at hx
  have hm : markedVerifier logInvRate v.1 = romVerifier (toStatement x₀ v.1) := by
    simp [markedVerifier, toStatement, hy]
  have hxs : toStatement x₀ v.1 = (x, v.1.2) := by simp [toStatement, hy]
  rw [hm, hxs]
  refine prEvent_mono_of_support _ _ _ fun w hw hE ↦ ?_
  obtain ⟨h1, h2, hacc, x', hx', hpick⟩ := hE
  rw [hy] at hx'
  obtain rfl := Option.some.inj hx'
  have hLw := hLv.trans (prefix_of_mem_support_loggedRO _ w hw)
  obtain ⟨hv', -, hbytes⟩ := decodeClaim_eq_some (decodeStatement_eq_some.mp hy)
  have hpos : 0 < x.1.1.n := lt_of_lt_of_le (by decide) hv'.1
  have he' : u.2[i]? = some (.inl (rowLabel (stmtShape x) x.1.2.1.root
      ((0 : Fin 2), (⟨0, hpos⟩ : Fin x.1.1.n)), d)) := by
    dsimp only at h1 h2
    rw [h1, h2] at he
    show _ = some (Sum.inl (oodLabel x.1.1 x.1.2.1.root 0 0, d))
    rw [show oodLabel x.1.1 x.1.2.1.root = _ from (congrArg
      (fun y : (s : Shape) × Commitment × PcsClaim s.n ↦ oodLabel y.1 y.2.1.root)
      (claimBytes_eq (logInvRate := logInvRate) hbytes) :)]
    exact he
  obtain ⟨j, hj, hft⟩ := exists_firstTouch hLw hi he'
  refine ⟨hacc, j, u.2.length, hj.le, hft, fun f hf ↦ ?_⟩
  rw [← List.prefix_iff_eq_take.mp hLw] at hf
  refine hpick f ?_
  rw [← hword]
  exact hf

end Ideal

theorem isTotalQueryBound_idealAdversary {α S : Type} {x₀ : Statement logInvRate}
    {A₁ : OracleComp KeccakCalls ((((Shape × Commitment) × α) × Option (List E × List E)) × S)}
    {A₂ : (((Shape × Commitment) × α) × Option (List E × List E)) × S →
      OracleComp KeccakCalls (((shape : Shape) × Commitment × PcsClaim shape.n) × Proof)} {P : ℕ}
    (hA : (A₁ >>= A₂).IsTotalQueryBound P) :
    IsTotalQueryBound (idealAdversary A₁ A₂ (toStatement x₀)) (P + 1) := by
  have hX : IsTotalQueryBound (A₁ >>= fun a ↦ toStatement x₀ <$> A₂ a) P := by
    rw [← map_bind]
    exact (isQueryBound_map_iff _ _ _ _ _).2 hA
  refine isTotalQueryBound_insert hX fun a ↦ ?_
  exact (isQueryBound_map_iff _ _ _ _ _).2 (isTotalQueryBound_queryH _)

section Bound

/-- **Knowledge soundness in the random-permutation model**, in VCVio, for an adversary of at most
`Q` calls. Its terms are the opening, the first touches and the failure of the log at
`N = Q + 65 + 128 + zkQueryBound` queries, and the transfer at `Q + 64 + (128 + zkQueryBound) 2^30`
permutation calls. -/
theorem prEvent_breaks_le (adversary : KnowledgeSoundnessAdversary) {Q : ℕ}
    (hQ : adversary.QueriesAtMost Q) :
    Pr{let z ← Common.runWithRandomPermutation
        (Rpm.toOracleComp (knowledgeSoundnessExperiment logInvRate adversary))}[
      BreaksKnowledgeSoundness commitTimeExtractor z] ≤
      ((Q + 64 + 1 + (128 + zkQueryBound) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits +
      ((Q + 64 + 1 + (128 + zkQueryBound) : ℕ) : ℝ≥0∞) * eTouch +
      failBound (leanPcsSeedsOod (logInvRate := logInvRate)) (Q + 64 + 1 + (128 + zkQueryBound)) +
      rpmError (Q + 64 + (128 + zkQueryBound) * 2 ^ 30) := by
  obtain ⟨S, A₁, A₂, hA, hle⟩ := prEvent_breaks_le_rom adversary hQ
  refine hle.trans (add_le_add ?_ le_rfl)
  by_cases hS : Nonempty (Statement logInvRate)
  · have hI := isTotalQueryBound_idealAdversary (x₀ := hS.some) hA
    exact (prEvent_transfer_le_cut hS.some A₁ A₂).trans
      (leanPcs_knowledgeCut _ _ hI)
  · refine le_trans (le_of_eq ?_) zero_le
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz ↦ ?_
    obtain ⟨-, -, -, x, -⟩ := hz
    exact hS ⟨x⟩

theorem two_pow_mul_inv_pow (a b : ℕ) :
    (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ (a + b) = (2 : ℝ≥0∞)⁻¹ ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_pow, one_mul]

/-- The step bound of the first touches is at most `2^-256`. -/
theorem eTouch_le : eTouch ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hc : (Fintype.card E : ℝ≥0∞) ^ 2 = 2 ^ 384 := by
    rw [card_E_eq, length_elementBytes, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  have hm : ((2 ^ 26 * maxVariables ^ 2 : ℕ) : ℝ≥0∞) = 2 ^ 36 := by
    norm_num [maxVariables]
  calc eTouch = 2 ^ 36 * (2 : ℝ≥0∞)⁻¹ ^ (128 + 256) := by
        rw [eTouch, hc, hm, div_eq_mul_inv, ENNReal.inv_pow]
    _ ≤ 2 ^ 128 * (2 : ℝ≥0∞)⁻¹ ^ (128 + 256) :=
        mul_le_mul_left (pow_le_pow_right₀ one_le_two (by norm_num)) _
    _ = _ := two_pow_mul_inv_pow 128 256

/-- **The terms of the proof are within the statement's bound** for `Q + 2^14 < 2^128`. The
first touches fit in the slack of the linear term, the failure of the log and the transfer in the
quadratic term (`quadratic_le`). -/
theorem breaks_bound_le (Q : ℕ) (hQ : Q + 2 ^ 14 < 2 ^ 128) :
    ((Q + 64 + 1 + (128 + zkQueryBound) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits +
      ((Q + 64 + 1 + (128 + zkQueryBound) : ℕ) : ℝ≥0∞) * eTouch +
      failBound (leanPcsSeedsOod (logInvRate := logInvRate)) (Q + 64 + 1 + (128 + zkQueryBound)) +
      rpmError (Q + 64 + (128 + zkQueryBound) * 2 ^ 30) ≤ knowledgeSoundnessBoundVcv Q := by
  have hz : 194 + zkQueryBound ≤ 2 ^ 14 := by decide +kernel
  generalize zkQueryBound = Z at hz ⊢
  generalize hNdef : Q + 64 + 1 + (128 + Z) = N
  have hN : N + 1 ≤ Q + 2 ^ 14 := by omega
  have hP : Q + 64 + (128 + Z) * 2 ^ 30 ≤ 2 ^ 31 * (Q + 2 ^ 14) := by omega
  have hq := quadratic_le (logInvRate := logInvRate) Q N _ hN hP
  have hlin : (N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits + (N : ℝ≥0∞) * eTouch ≤
      ((Q : ℝ≥0∞) + 2 ^ 14) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
    have h1 : (N : ℝ≥0∞) * eTouch ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := by
      calc (N : ℝ≥0∞) * eTouch ≤ (2 : ℝ≥0∞) ^ 128 * (2 : ℝ≥0∞)⁻¹ ^ (128 + 128) := by
            refine mul_le_mul' ?_ eTouch_le
            have h : (N : ℝ≥0∞) ≤ ((2 ^ 128 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (by omega)
            rwa [Nat.cast_pow, Nat.cast_ofNat] at h
        _ = _ := two_pow_mul_inv_pow 128 128
    have h2 : ((N + 1 : ℕ) : ℝ≥0∞) ≤ (Q : ℝ≥0∞) + 2 ^ 14 := by exact_mod_cast hN
    calc (N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits + (N : ℝ≥0∞) * eTouch ≤
          (N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 + (2 : ℝ≥0∞)⁻¹ ^ 128 := add_le_add le_rfl h1
      _ = ((N + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by push_cast; ring
      _ ≤ _ := mul_le_mul_left h2 _
  calc _ = ((N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits + (N : ℝ≥0∞) * eTouch) +
        (failBound (leanPcsSeedsOod (logInvRate := logInvRate)) N +
          rpmError (Q + 64 + (128 + Z) * 2 ^ 30)) := by ring
    _ ≤ _ := add_le_add hlin hq

end Bound

/-- **The statement's bound of `Rat`, read in `ℝ≥0∞`.** -/
theorem ofReal_knowledgeSoundnessBound (Q : ℕ) :
    ENNReal.ofReal (knowledgeSoundnessBound Q : ℝ) = knowledgeSoundnessBoundVcv Q := by
  have h2 : ENNReal.ofReal ((((Q : Rat) + 2 ^ 14 : Rat)) : ℝ) = (Q : ℝ≥0∞) + 2 ^ 14 := by
    rw [Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_natCast,
      Rpm.ofReal_ratCast_pow _ (by norm_num), Rpm.ofReal_ratCast_ofNat]
  unfold knowledgeSoundnessBound knowledgeSoundnessBoundVcv
  rw [Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_div_two_pow,
    Rpm.ofReal_ratCast_div_two_pow, h2, Rat.cast_mul, ENNReal.ofReal_mul (by positivity),
    Rpm.ofReal_ratCast_pow _ (by positivity), h2, Rpm.ofReal_ratCast_ofNat]

theorem knowledgeSoundnessBound_nonneg (Q : ℕ) : 0 ≤ knowledgeSoundnessBound Q := by
  unfold knowledgeSoundnessBound
  positivity

/-- **The statement's knowledge soundness is VCVio's**, for every extractor. -/
theorem _root_.LeanPcs.knowledgeSoundness_iff_vcv
    (extractor : CommitTimeExtractor) :
    KnowledgeSoundness extractor ↔ KnowledgeSoundnessVcv extractor := by
  refine forall_congr' fun logInvRate ↦ forall_congr' fun adversary ↦ forall_congr' fun Q ↦
    forall_congr' fun _ ↦ ?_
  rw [Rpm.Pr_run_le_iff _ _ (knowledgeSoundnessBound_nonneg Q), ofReal_knowledgeSoundnessBound]
  rfl

/-! ## The end theorems -/

/-- **Knowledge soundness of leanPCS in VCVio** for the commit-time extractor. For
`Q + 2^14 < 2^128` the terms of the proof fit the bound (`breaks_bound_le`), and from there the
bound is at least `1`. -/
theorem _root_.LeanPcs.knowledgeSoundnessVcv :
    KnowledgeSoundnessVcv commitTimeExtractor := by
  intro logInvRate adversary Q hQ
  by_cases hQ' : Q + 2 ^ 14 < 2 ^ 128
  · exact (prEvent_breaks_le adversary hQ).trans (breaks_bound_le Q hQ')
  · refine (prEvent_le_one _).trans ?_
    have h : (2 : ℝ≥0∞) ^ 128 ≤ (Q : ℝ≥0∞) + 2 ^ 14 := by exact_mod_cast (by omega)
    calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 128 * (2 : ℝ≥0∞)⁻¹ ^ (128 + 0) := by
          rw [two_pow_mul_inv_pow, pow_zero]
      _ ≤ ((Q : ℝ≥0∞) + 2 ^ 14) * (2 : ℝ≥0∞)⁻¹ ^ 128 := mul_le_mul_left h _
      _ ≤ knowledgeSoundnessBoundVcv Q := le_self_add

/-- **Knowledge soundness of leanPCS** in the random-permutation model, for the commit-time
extractor: `LeanPcs.knowledgeSoundnessVcv` in the statement's model. -/
theorem _root_.LeanPcs.knowledgeSoundness :
    KnowledgeSoundness commitTimeExtractor :=
  (knowledgeSoundness_iff_vcv _).2 knowledgeSoundnessVcv

end

end LeanPcs.Sound
