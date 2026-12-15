/-
  LeanPcs.Complete.Split

  The completeness experiment against the lazy permutation rejects a choice in scope only where
  the guards of the honest opening fail.
-/

module

public import LeanPcs.Complete.Rom
public import LeanPcs.Zk.Machine.Simulator
public import LeanPcs.Complete.Vcv
public import LeanPcs.Sound.EndToEnd.Rpm
public import LeanPcs.Zk.Games.Experiment
public import LeanPcs.Sound.KnowledgeSoundness
import LeanPcs.ToVCVio.Coins
import LeanVM.Protocol.WithHashBridge
import LeanPcs.Model.VerifierEq

/-!
# The split of a rejection

Against the lazy permutation every call of a run is answered as the edges at its end answer it
(`mem_support_edgeImpl`). So the honest commitment, the opening and the verifier of a run are
their runs over one permutation, and there the verifier accepts each proof of the honest opening
(`verify_of_prove`), and the opening gives none only where its guards fail (`run_open`).

* `mem_support_edgeImpl`: a run against the lazy permutation is a run against the answers
  (`edgeImpl`) of each partial bijection whose list extends the edges at its end.
* `toOracleComp_completenessExperiment`: the experiment read in VCVio is `realExperiment`.
* `openPrefix`: the experiment up to the opening, the input of the guards (`checkV`).
* `prEvent_realExperiment_le`: the experiment rejects a choice in scope at most as often as the
  guards fail after `openPrefix`, over the two calls.
-/

namespace LeanPcs.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.Sound
open Common (RandomPermutationOracles PermutationEdges forwardLookup queryPermutation
  lazyRandomPermutationOracles)
open LeanVM (KeccakCalls keccakCallsOverQueryPermutation logged_run_forget
  simulateQ_lazy_keccakCallsOverQueryPermutation)
open LeanVM.Protocol.Compile.Rom (implH implF)
open LeanVM.RpmVcv (runAdversaryThen)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The answers of the edges -/

/-- The forward lookup of the edges `E`, the input itself where no edge has it. -/
def edgeF (E : PermutationEdges KeccakState) (x : KeccakState) : KeccakState :=
  (forwardLookup E x).getD x

/-- **The answers of the edges `E`.** A coin is a coin, `π` is `edgeF E`, and `π⁻¹` is any state. -/
noncomputable def edgeImpl (E : PermutationEdges KeccakState) :
    QueryImpl RandomPermutationOracles ProbComp
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.forward x) => pure (edgeF E x)
  | .inr (.inverse _) => $ᵗ KeccakState

/-- **A run against the lazy permutation is a run against the answers of edges** `Ef`, for each
partial bijection `Ef` whose list extends the edges at the end of the run. -/
theorem mem_support_edgeImpl {α : Type} (X : OracleComp RandomPermutationOracles α) :
    ∀ {E : PermutationEdges KeccakState}, EdgesBij E →
      ∀ z ∈ support ((simulateQ lazyRandomPermutationOracles X).run E),
        ∀ {Ef : PermutationEdges KeccakState}, EdgesBij Ef → z.2 <:+ Ef →
          z.1 ∈ support (simulateQ (edgeImpl Ef) X) := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro E hE z hz Ef _ _
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind t k ih =>
    intro E hE z hz Ef hEf hsuf
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hsuf' := fun hw2 : EdgesBij w.2 ↦ ((edges_of_mem_support _ hw2 z hz).2).trans hsuf
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, support_bind, Set.mem_iUnion]
    rcases t with n | x | y
    · simp only [lazyRandomPermutationOracles, liftM, monadLift, MonadLift.monadLift,
        StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact ⟨u, by simp [edgeImpl], ih u hE z hz hEf hsuf⟩
    · obtain ⟨h1, -, h3⟩ := lazyRandomPermutation_step (q := .forward x) hE hw
      have h := forwardLookup_of_mem hEf.1 ((hsuf' h1).subset (h3 x rfl))
      exact ⟨w.1, by simp [edgeImpl, edgeF, h], ih w.1 h1 z hz hEf hsuf⟩
    · obtain ⟨h1, -, -⟩ := lazyRandomPermutation_step (q := .inverse y) hE hw
      exact ⟨w.1, mem_support_uniformSample (α := KeccakState), ih w.1 h1 z hz hEf hsuf⟩

/-- The answers of the edges answer a call of `π` with `edgeF`. -/
theorem simulateQ_edgeImpl_queryPermutation (E : PermutationEdges KeccakState) (x : KeccakState) :
    simulateQ (edgeImpl E) (queryPermutation x) = pure (edgeF E x) := by
  simp [queryPermutation, edgeImpl]

/-- The answers of the edges answer coins as coins. -/
theorem simulateQ_edgeImpl_liftM {α : Type} (E : PermutationEdges KeccakState) (c : ProbComp α) :
    simulateQ (edgeImpl E) (liftM c : OracleComp RandomPermutationOracles α) = c := by
  rw [← OracleComp.liftComp_eq_liftM]
  exact (QueryImpl.simulateQ_liftComp_left_eq_of_apply _ (QueryImpl.id' unifSpec) (fun _ ↦ rfl)
    c).trans (simulateQ_id' c)

/-! ## Monad morphisms -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (F : KeccakState → m KeccakState)

include hpure hbind

/-- A map `φ` of monads that keeps `pure` and bind commutes with `Model.Prover.prove`. -/
theorem prove_natural {shape : Shape} (s : Committed shape)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ) :
    φ (Model.Prover.prove F s point coins fuel) =
      Model.Prover.prove (fun x ↦ φ (F x)) s point coins fuel := by
  unfold Model.Prover.prove
  split
  · split
    · exact hpure _
    · simp only [hbind, Zk.oodPointsWith_natural φ hpure hbind]
      refine _root_.bind_congr fun z ↦ ?_
      obtain ⟨z0, z1⟩ := z
      simp only [Zk.claimSeedWith_natural φ hpure hbind, Zk.runFrom_natural φ hpure hbind]
      refine _root_.bind_congr fun seed ↦ _root_.bind_congr fun o ↦ ?_
      split
      · exact hpure _
      · simp only [hbind, Zk.run_natural φ hpure hbind]
        refine _root_.bind_congr fun r ↦ ?_
        split <;> exact hpure _
  · exact hpure _

/-- A map `φ` of monads that keeps `pure` and bind commutes with `Model.verifyBytesWith`. -/
theorem verifyBytesWith_natural (logInvRate : ℕ) (bytes : Bytes) (proof : Proof) :
    φ (Model.verifyBytesWith F logInvRate bytes proof) =
      Model.verifyBytesWith (fun x ↦ φ (F x)) logInvRate bytes proof := by
  unfold Model.verifyBytesWith
  split
  · exact hpure _
  · unfold Model.verifyWith
    split
    · split
      · exact hpure _
      · simp only [hbind, Zk.oodPointsWith_natural φ hpure hbind,
          Zk.claimSeedWith_natural φ hpure hbind, Zk.run_natural φ hpure hbind]
        refine _root_.bind_congr fun z ↦ _root_.bind_congr fun seed ↦
          _root_.bind_congr fun o ↦ ?_
        split <;> exact hpure _
    · exact hpure _

end Natural

/-- **A computation over `π` that commutes with every map of monads**, against the answers of the
edges `E`, is its run over `edgeF E`. -/
theorem simulateQ_edgeImpl_natural {α : Type} (E : PermutationEdges KeccakState)
    (c : ∀ {m : Type → Type} [Monad m], (KeccakState → m KeccakState) → m α)
    (hc : ∀ {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
      (φ : ∀ {β}, m β → n β), (∀ {β} (a : β), φ (pure a) = pure a) →
      (∀ {β γ} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun a ↦ φ (f a)) →
      ∀ F : KeccakState → m KeccakState, φ (c F) = c fun x ↦ φ (F x)) :
    simulateQ (edgeImpl E) (c queryPermutation) = pure (c (m := Id) (edgeF E)).run := by
  rw [hc (simulateQ (edgeImpl E)) (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f)]
  simp only [simulateQ_edgeImpl_queryPermutation]
  exact (hc (m := Id) (fun x ↦ (pure x.run : ProbComp _)) (fun _ ↦ rfl) (fun x f ↦ by simp)
    (edgeF E)).symm

/-- **A computation over the statement's `π` that commutes with every map of monads**, read in
VCVio, is the computation over VCVio's `π`. -/
theorem toOracleComp_natural {α : Type}
    (c : ∀ {m : Type → Type} [Monad m], (KeccakState → m KeccakState) → m α)
    (hc : ∀ {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
      (φ : ∀ {β}, m β → n β), (∀ {β} (a : β), φ (pure a) = pure a) →
      (∀ {β γ} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun a ↦ φ (f a)) →
      ∀ F : KeccakState → m KeccakState, φ (c F) = c fun x ↦ φ (F x)) :
    Rpm.toOracleComp (c Rpm.queryPermutation) = c queryPermutation := by
  rw [hc Rpm.toOracleComp (fun _ ↦ rfl) Rpm.toOracleComp_bind]
  simp only [Rpm.toOracleComp_queryPermutation]

/-! ## Runs that start alike -/

/-- **Two runs that start alike**, compared at each end of the start, with what the edges there
say about it. -/
theorem prEvent_lazy_bind_le {α β γ : Type} (A : OracleComp RandomPermutationOracles α)
    (f : α → OracleComp RandomPermutationOracles β) (g : α → OracleComp RandomPermutationOracles γ)
    (p : β → Prop) (q : γ → Prop) {E : PermutationEdges KeccakState} (hE : EdgesBij E)
    (h : ∀ a E', EdgesBij E' → E <:+ E' →
      (∀ {Ef}, EdgesBij Ef → E' <:+ Ef → a ∈ support (simulateQ (edgeImpl Ef) A)) →
      Pr{let y ← (simulateQ lazyRandomPermutationOracles (f a)).run' E'}[p y] ≤
        Pr{let y ← (simulateQ lazyRandomPermutationOracles (g a)).run' E'}[q y]) :
    Pr{let y ← (simulateQ lazyRandomPermutationOracles (A >>= f)).run' E}[p y] ≤
      Pr{let y ← (simulateQ lazyRandomPermutationOracles (A >>= g)).run' E}[q y] := by
  have key : ∀ {δ : Type} (k : α → OracleComp RandomPermutationOracles δ) (r : δ → Prop),
      Pr{let y ← (simulateQ lazyRandomPermutationOracles (A >>= k)).run' E}[r y] =
        Pr{let y ← (simulateQ lazyRandomPermutationOracles A).run E >>= fun z ↦
          (simulateQ lazyRandomPermutationOracles (k z.1)).run' z.2}[r y] := fun k r ↦ by
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [key, key]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
  have h' := edges_of_mem_support A hE z hz
  exact h z.1 z.2 h'.1 h'.2 fun hEf hsuf ↦ mem_support_edgeImpl A hE z hz hEf hsuf

/-- A run mapped by `f` has the events of the run read through `f`. -/
theorem prEvent_lazy_map {α β : Type} (f : α → β) (X : OracleComp RandomPermutationOracles α)
    (E : PermutationEdges KeccakState) (p : β → Prop) :
    Pr{let y ← (simulateQ lazyRandomPermutationOracles (f <$> X)).run' E}[p y] =
      Pr{let y ← (simulateQ lazyRandomPermutationOracles X).run' E}[p (f y)] := by
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-! ## The experiments -/

/-- An event of a value that holds has probability `1`. -/
theorem le_prEvent_lazy_pure {α : Type} {x : ℝ≥0∞} (hx : x ≤ 1) (a : α)
    (E : PermutationEdges KeccakState) {p : α → Prop} (h : p a) :
    x ≤ Pr{let y ← (simulateQ lazyRandomPermutationOracles
      (pure a : OracleComp RandomPermutationOracles α)).run' E}[p y] := by
  simpa [h] using hx

/-- A prover then the verifier, a draw first. -/
theorem proveAndVerify_bind {α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (shape : Shape)
    (commitment : Option Commitment) (claim : PcsClaim shape.n) (A : m α)
    (k : α → m (Option Proof)) :
    Model.Prover.proveAndVerify π shape commitment claim (A >>= k) =
      A >>= fun a ↦ Model.Prover.proveAndVerify π shape commitment claim (k a) := by
  simp only [Model.Prover.proveAndVerify, bind_assoc]

section Experiments

variable (adversary : CompletenessAdversary)

/-- **The completeness experiment over VCVio's `π`**, the verdict after the choice. -/
def realExperiment : OracleComp RandomPermutationOracles (CompletenessChoice × Bool) := do
  let (choice, state) ← Rpm.toOracleComp adversary.chooseWords
  (fun accepted ↦ (choice, accepted)) <$> do
    let randomness ← liftM (Model.Prover.sampleCommitRandomness choice.shape).toProbComp
    let committed ← Model.Prover.commit queryPermutation choice.shape choice.words randomness
    let point ← Rpm.toOracleComp
      (adversary.choosePoint choice state (committed.map (·.commitment)))
    Model.Prover.proveAndVerify queryPermutation choice.shape (committed.map (·.commitment))
      (choice.claimAt point) (match committed with
        | none => pure none
        | some committed => do
          let coins ← liftM (Model.Prover.sampleProveRandomness choice.shape).toProbComp
          Model.Prover.prove queryPermutation committed point coins (2 ^ 25))

/-- **The completeness experiment, read in VCVio**, is `realExperiment`. -/
theorem toOracleComp_completenessExperiment :
    Rpm.toOracleComp (completenessExperiment adversary) =
      realExperiment adversary := by
  rw [Model.completenessExperiment_eq]
  simp only [Model.Prover.completenessExperiment, realExperiment, Model.Prover.honestCommit,
    Rpm.toOracleComp_bind, Rpm.toOracleComp_pure, bind_assoc, map_bind,
    Rpm.Coins.toOracleComp_toComp]
  refine bind_congr fun x ↦ bind_congr fun r ↦ ?_
  rw [toOracleComp_natural (fun F ↦ Model.Prover.commit F x.1.shape x.1.words r)
    fun φ hp hb F ↦ Zk.commit_natural φ hp hb F _ _ r]
  refine bind_congr fun c ↦ bind_congr fun point ↦ ?_
  rcases c with _ | committed
  · simp [Model.Prover.honestOpen, Model.Prover.proveAndVerify]
    rfl
  · simp only [Model.Prover.honestOpen, Model.Prover.proveAndVerify, Rpm.toOracleComp_bind,
      Rpm.Coins.toOracleComp_toComp, bind_assoc, map_bind]
    refine bind_congr fun coins ↦ ?_
    rw [toOracleComp_natural (fun F ↦ Model.Prover.prove F committed point coins (2 ^ 25))
      fun φ hp hb F ↦ prove_natural φ hp hb F committed point coins _]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | proof
    · simp
      rfl
    · simp [toOracleComp_verifyBytesWith]

/-- **The completeness experiment up to the opening.** It draws the choice, the honest commitment,
the point and the coins of the opening. It is none without a commitment. -/
def openPrefix : OracleComp RandomPermutationOracles (Option OpenInput) := do
  let (choice, state) ← Rpm.toOracleComp adversary.chooseWords
  let randomness ← liftM (Model.Prover.sampleCommitRandomness choice.shape).toProbComp
  match ← Model.Prover.commit queryPermutation choice.shape choice.words randomness with
  | none => return none
  | some committed => do
    let point ← Rpm.toOracleComp
      (adversary.choosePoint choice state (some committed.commitment))
    let coins ← liftM (Model.Prover.sampleProveRandomness choice.shape).toProbComp
    return some ⟨choice.shape, committed, point, coins⟩

/-- **An adversary then a computation over the two calls** has the events of the two against the
lazy permutation, the calls over `π`. -/
theorem prEvent_runAdversaryThen {α β : Type} (B : OracleComp RandomPermutationOracles α)
    (V : α → OracleComp KeccakCalls β) (p : α × β → Prop) :
    Pr{let z ← runAdversaryThen B V}[p z.1] =
      Pr{let z ← (simulateQ lazyRandomPermutationOracles (B >>= fun a ↦
        (a, ·) <$> simulateQ keccakCallsOverQueryPermutation (V a))).run' []}[p z] := by
  have h : Prod.fst <$> runAdversaryThen B V = (simulateQ lazyRandomPermutationOracles (B >>=
      fun a ↦ (a, ·) <$> simulateQ keccakCallsOverQueryPermutation (V a))).run' [] := by
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, ← logged_run_forget B [] [],
      bind_map_left, map_bind]
    simp only [runAdversaryThen, map_bind, simulateQ_map, StateT.run_map,
      Functor.map_map, simulateQ_lazy_keccakCallsOverQueryPermutation, StateT.run'_eq,
      bind_pure_comp]
  rw [← h, prEvent_map]


/-- **The opening then the verifier reject only where the guards fail** (`openCheck`), on the
honest commitment of a choice in scope and the coins the prover draws. -/
theorem prEvent_prove_le
    (choice : CompletenessChoice) {r : LaneRandomness K}
    (hr : r ∈ support (Model.Prover.sampleCommitRandomness choice.shape).toProbComp)
    {s : Committed choice.shape}
    {D : PermutationEdges KeccakState} (hD : EdgesBij D)
    (hc : ∀ {Ef}, EdgesBij Ef → D <:+ Ef →
      Model.Prover.commit (M := Id) (edgeF Ef) choice.shape choice.words r = some s)
    (point : Vector E choice.shape.n) {coins : List SwitchRandomness}
    (hcoins : coins ∈ support (Model.Prover.sampleProveRandomness choice.shape).toProbComp) :
    Pr{let accepted ← (simulateQ lazyRandomPermutationOracles
        (Model.Prover.proveAndVerify queryPermutation
        choice.shape (some s.commitment) (choice.claimAt point)
        (Model.Prover.prove queryPermutation s point coins (2 ^ 25)))).run' D}[
        accepted = false] ≤
      Pr{let b ← (simulateQ lazyRandomPermutationOracles (openCheck
        (implH keccakCallsOverQueryPermutation) (implF keccakCallsOverQueryPermutation) s
        point coins (2 ^ 25))).run' D}[b = false] := by
  obtain ⟨hvalid, first, rest, hl, hw, -⟩ := commit_eq_some _ (hc hD (List.suffix_refl _))
  obtain ⟨hfit, hok⟩ := Zk.honestCoins_fit hvalid hl (x := (r, coins))
    (by simp only [Zk.honestCoins, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff]; exact ⟨r, hr, coins, hcoins, rfl⟩)
  have hclaim : choice.claimAt point = s.claimAt point := by
    simp [CompletenessChoice.claimAt, Committed.claimAt, hw]
  have hH : implH keccakCallsOverQueryPermutation = keccak256With queryPermutation := rfl
  have hF : implF keccakCallsOverQueryPermutation = queryPermutation := rfl
  have hood : ∀ root, Sound.oodPointsWithHash (keccak256With queryPermutation)
      choice.shape root = oodPointsWith queryPermutation choice.shape root := fun _ ↦ rfl
  have hseed : ∀ claim, Sound.claimSeedWithHash (keccak256With queryPermutation) queryPermutation
      choice.shape s.commitment claim =
      claimSeedWith queryPermutation choice.shape s.commitment claim := fun _ ↦ rfl
  rw [hclaim, hH, hF]
  simp only [Model.Prover.proveAndVerify, Model.Prover.prove, openCheck, hvalid, hl, ↓reduceIte,
    hood, hseed, ← Prover.runFrom_eq_withHash, ← PcsProgram.run_eq_withHash, bind_assoc]
  refine prEvent_lazy_bind_le _ _ _ _ _ hD fun z E1 hE1 h1 hz ↦ ?_
  obtain ⟨z0, z1⟩ := z
  refine prEvent_lazy_bind_le _ _ _ _ _ hE1 fun seed E2 hE2 h2 hseed' ↦ ?_
  refine prEvent_lazy_bind_le _ _ _ _ _ hE2 fun o E3 hE3 h3 ho ↦ ?_
  rcases o with _ | proof
  · exact le_prEvent_lazy_pure (prEvent_le_one _) _ _ rfl
  simp only [bind_assoc]
  refine prEvent_lazy_bind_le _ _ _ _ _ hE3 fun rr E4 hE4 h4 hrr ↦ ?_
  -- Over the edges of every later partial bijection, the runs are those over one permutation.
  have key : ∀ {Ef}, EdgesBij Ef → E4 <:+ Ef →
      Model.Prover.commit (M := Id) (edgeF Ef) choice.shape choice.words r = some s ∧
      oodPointsWith (M := Id) (edgeF Ef) choice.shape s.commitment.root = (z0, z1) ∧
      claimSeedWith (M := Id) (edgeF Ef) choice.shape s.commitment (s.claimAt point) =
        seed ∧
      LeanPcs.Prover.runFrom (M := Id) (edgeF Ef) (2 ^ 25)
        (Model.verifyWhir choice.shape s.commitment (s.claimAt point) (z0, z1))
        (some (Model.Prover.proveWhir (first :: rest)
          (Model.Prover.levelLanes first s.words.toArray s.randomness)
          [(point.toList, (s.claimAt point).value), (z0, s.commitment.oodValues.1),
            (z1, s.commitment.oodValues.2)] coins))
        ⟨seed, [], none⟩ [(s.tree, choice.shape.lanes)] = some proof ∧
      LeanPcs.run (M := Id) (edgeF Ef)
        (Model.verifyWhir choice.shape s.commitment (s.claimAt point) (z0, z1))
        ⟨⟨seed, [], none⟩, proof,
          [(s.commitment.root, first.logDomain, choice.shape.lanes,
            choice.shape.lanes)], {}⟩ = rr := by
    intro Ef hEf hsuf
    have hz' := hz hEf (h2.trans (h3.trans (h4.trans hsuf)))
    have hseed'' := hseed' hEf (h3.trans (h4.trans hsuf))
    have ho' := ho hEf (h4.trans hsuf)
    have hrr' := hrr hEf hsuf
    rw [simulateQ_edgeImpl_natural Ef (fun F ↦ oodPointsWith F choice.shape _)
      fun φ hp hb F ↦ Zk.oodPointsWith_natural φ hp hb F _ _, support_pure,
      Set.mem_singleton_iff] at hz'
    rw [simulateQ_edgeImpl_natural Ef (fun F ↦ claimSeedWith F choice.shape _ _)
      fun φ hp hb F ↦ Zk.claimSeedWith_natural φ hp hb F _ _ _, support_pure,
      Set.mem_singleton_iff] at hseed''
    rw [simulateQ_edgeImpl_natural Ef (fun F ↦ LeanPcs.Prover.runFrom F (2 ^ 25) _ _ _ _)
      fun φ hp hb F ↦ Zk.runFrom_natural φ hp hb F _ _ _ _ _, support_pure,
      Set.mem_singleton_iff] at ho'
    rw [simulateQ_edgeImpl_natural Ef (fun F ↦ LeanPcs.run F _ _)
      fun φ hp hb F ↦ Zk.run_natural φ hp hb F _ _, support_pure,
      Set.mem_singleton_iff] at hrr'
    exact ⟨hc hEf (h1.trans (h2.trans (h3.trans (h4.trans hsuf)))), hz'.symm, hseed''.symm,
      ho'.symm, hrr'.symm⟩
  obtain ⟨hc4, hz4, hs4, ho4, hr4⟩ := key hE4 (List.suffix_refl _)
  subst hs4
  rcases rr with _ | ⟨betas, st⟩
  · obtain ⟨betas, st, hrun, -⟩ := run_open (edgeF E4) hc4 hl hfit point coins hok
      (2 ^ 25) {} hz4 ho4
    rw [hrun] at hr4
    cases hr4
  by_cases hall : betas.all (·.any (· ≠ 0)) = true
  swap
  · exact le_prEvent_lazy_pure (prEvent_le_one _) _ _ (by simpa using hall)
  simp only [hall, ↓reduceIte, pure_bind]
  refine le_trans (le_of_eq ?_) bot_le
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun y hy ↦ ?_
  rw [StateT.run'_eq, support_map] at hy
  obtain ⟨w, hw', rfl⟩ := hy
  have hw2 := edges_of_mem_support _ hE4 w hw'
  have hy := mem_support_edgeImpl _ hE4 w hw' hw2.1 (List.suffix_refl _)
  rw [simulateQ_edgeImpl_natural w.2 (fun F ↦ Model.verifyBytesWith F _ _ proof)
    fun φ hp hb F ↦ verifyBytesWith_natural φ hp hb F _ _ _, support_pure,
    Set.mem_singleton_iff] at hy
  obtain ⟨hcw, hzw, hsw, how, hrw⟩ := key hw2.1 hw2.2
  have hopen : Model.Prover.prove (M := Id) (edgeF w.2) s point coins (2 ^ 25) = some proof := by
    simp only [Model.Prover.prove, hvalid, hl, ↓reduceIte, hzw, id_bind, hsw, how, hrw, hall]
    rfl
  have hx : decodeClaim choice.shape.logInvRate
      (claimBytes choice.shape s.commitment (s.claimAt point)) =
      some ⟨choice.shape, s.commitment, s.claimAt point⟩ :=
    decodeClaim_claimBytes ⟨⟨choice.shape, s.commitment, s.claimAt point⟩, hvalid, rfl⟩
  show ¬ w.1 = false
  rw [hy]
  simp only [Model.verifyBytesWith, hx]
  rw [verify_of_prove (edgeF w.2) hcw hl hfit point coins hok _ hopen]
  decide

/-- **The split.** Against the lazy permutation, the completeness experiment rejects a choice in
scope at most as often as the guards of the honest opening fail after `openPrefix`, over the two
calls. -/
theorem prEvent_realExperiment_le :
    Pr{let outcome ← Common.runWithRandomPermutation (realExperiment adversary)}[
        outcome.1.Valid ∧ outcome.2 = false] ≤
      Pr{let z ← runAdversaryThen (openPrefix adversary) checkV}[
        z.1.2 = false] := by
  rw [prEvent_runAdversaryThen _ _ fun w ↦ w.2 = false]
  unfold Common.runWithRandomPermutation realExperiment openPrefix
  rw [bind_assoc]
  refine prEvent_lazy_bind_le _ _ _ _ _ ⟨List.nodup_nil, List.nodup_nil⟩
    fun x E1 hE1 _ _ ↦ ?_
  obtain ⟨choice, state⟩ := x
  dsimp only
  rw [prEvent_lazy_map]
  by_cases hv : choice.Valid
  swap
  · exact le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ hv h.1))
      bot_le
  simp only [hv, true_and, bind_assoc]
  refine prEvent_lazy_bind_le _ _ _ _ _ hE1 fun r E2 hE2 _ hr ↦ ?_
  have hr' := hr hE2 (List.suffix_refl _)
  rw [simulateQ_edgeImpl_liftM] at hr'
  refine prEvent_lazy_bind_le _ _ _ _ _ hE2 fun c E3 hE3 _ hc ↦ ?_
  have hc' : ∀ {Ef}, EdgesBij Ef → E3 <:+ Ef →
      Model.Prover.commit (M := Id) (edgeF Ef) choice.shape choice.words r = c :=
    fun hEf hsuf ↦ by
      have h := hc hEf hsuf
      rw [simulateQ_edgeImpl_natural _ (fun F ↦ Model.Prover.commit F choice.shape choice.words r)
        fun φ hp hb F ↦ Zk.commit_natural φ hp hb F _ _ _, support_pure,
        Set.mem_singleton_iff] at h
      exact h.symm
  rcases c with _ | s
  · obtain ⟨first, next, rest, hl⟩ := exists_zkLevels_cons hv
    have h := hc' hE3 (List.suffix_refl _)
    simp [Model.Prover.commit, show choice.shape.Valid from hv, hl] at h
  simp only [Option.map_some, proveAndVerify_bind, pure_bind, bind_assoc]
  refine prEvent_lazy_bind_le _ _ _ _ _ hE3 fun point E4 hE4 h4 _ ↦ ?_
  refine prEvent_lazy_bind_le _ _ _ _ _ hE4 fun coins E5 hE5 h5 hcoins ↦ ?_
  have hcoins' := hcoins hE5 (List.suffix_refl _)
  rw [simulateQ_edgeImpl_liftM] at hcoins'
  simp only [checkV, simulateQ_openCheck]
  rw [prEvent_lazy_map]
  exact prEvent_prove_le choice hr' hE5
    (fun hEf hsuf ↦ hc' hEf (h4.trans (h5.trans hsuf))) point hcoins'

end Experiments

end

end LeanPcs.Complete
