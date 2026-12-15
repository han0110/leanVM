/-
  LeanPcs.Sound.EndToEnd.Staged

  The transfer of `Proofs/lean_vm/LeanVM/Protocol/Rpm/Generic.lean` (`detRun_le_rom`) with a cut
  after a first stage of the adversary. The derandomization with a cut follows `exists_det_of` of
  `Proofs/lean_vm/LeanVM/Protocol/Rpm/Game.lean`.
-/

module

public import LeanPcs.Sound.EndToEnd.ExtractF
public import LeanVM.Protocol.Rpm.Generic

@[expose] public section

/-!
# The transfer with a cut

An adversary in two stages. The first stage `A₁` gives an output, then the second stage `A₂`
reads that output, then a computation `V` reads the output of `A₂`. In the random-permutation
model (`detRunStaged`) the queries of `A₁` to `π` and `π⁻¹` are recorded. This record is the
transcript at the cut. In the random-oracle model (`romRunStaged`) the cache of the two random
oracles after the first stage is the cache at the cut.

The transcript at the cut, read as a cache (`transcriptCache`), is its Keccak-256 evaluations
and the answers of its forward queries that the simulator takes from `F` (`fwdF0`). On every run
of the transfer's random-oracle adversary it is the cache at the cut (`transcriptCache_romAdvG₁`,
from `transcriptHashes_eq_of_mem_support` and `cacheF_fwdF0`). So an event of the transcript at
the cut, the outputs and the result of `V` in the random-permutation model has at most the
probability of the same event of the cache at the cut in the random-oracle model, for an
adversary in two stages, plus `rpmError (Q + QV)` (`detRun_le_rom_staged`). The proof is that of
`detRun_le_rom`, with a derandomization that keeps the cut (`exists_det_of_staged`).
-/

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Derandomization with a cut -/

/-- **Derandomization with a cut**, for a stateful oracle as in `exists_det_of`. An adversary
with coins in two stages, `X₁` then `X₂`, does no better than some deterministic adversary in two
stages of the same query budget over both stages, for any continuation `g` of the output and the
state at the cut and the output and the state at the end, and any event. The first stage gives
its output and a state `S` for the second stage. -/
theorem exists_det_of_staged {ι σ α β γ : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl (unifSpec + spec) (StateT σ ProbComp)) (next : σ → (t : ι) → spec t → σ)
    (hcoin : ∀ n s, ∀ z ∈ support ((impl (.inl n)).run s), z.2 = s)
    (hnext : ∀ t s, ∀ z ∈ support ((impl (.inr t)).run s), z.2 = next s t z.1)
    (w : (unifSpec + spec).Domain → ℕ) (hw0 : ∀ n, w (.inl n) = 0) (hw1 : ∀ t, w (.inr t) = 1)
    (g : α × σ → β × σ → ProbComp γ) (E : γ → Prop) (X₁ : OracleComp (unifSpec + spec) α)
    (X₂ : α → OracleComp (unifSpec + spec) β) (Q : ℕ)
    (hX : Common.QueryCostAtMost (X₁ >>= X₂) w Q) (s : σ) :
    ∃ (S : Type) (A₁ : OracleComp spec (α × S)) (A₂ : α × S → OracleComp spec β),
      IsTotalQueryBound (A₁ >>= A₂) Q ∧
        Pr{let y ← (simulateQ impl X₁).run s >>= fun p ↦
            (simulateQ impl (X₂ p.1)).run p.2 >>= g p}[E y] ≤
          Pr{let y ← (simulateQ (fun t ↦ impl (.inr t)) A₁).run s >>= fun p ↦
            (simulateQ (fun t ↦ impl (.inr t)) (A₂ p.1)).run p.2 >>= g (p.1.1, p.2)}[E y] := by
  -- The second stage at each output, state and remaining budget.
  let P := {p : α × σ × ℕ // Common.QueryCostAtMost (X₂ p.1) w p.2.2}
  have h₂ : ∀ p : P, ∃ A : OracleComp spec β, IsTotalQueryBound A p.1.2.2 ∧
      Pr{let y ← (simulateQ impl (X₂ p.1.1)).run p.1.2.1 >>= g (p.1.1, p.1.2.1)}[E y] ≤
        Pr{let y ← (simulateQ (fun t ↦ impl (.inr t)) A).run p.1.2.1 >>=
          g (p.1.1, p.1.2.1)}[E y] := fun p ↦
    exists_det_of impl next hcoin hnext w hw0 hw1 (g (p.1.1, p.1.2.1)) E (X₂ p.1.1) p.1.2.2 p.2
      p.1.2.1
  choose A₂ hA₂ hle₂ using h₂
  -- The first stage, which ends with its output, its state and the remaining budget.
  have h₁ : ∀ (X : OracleComp (unifSpec + spec) α) (Q : ℕ),
      Common.QueryCostAtMost (X >>= X₂) w Q → ∀ s : σ,
      ∃ A : OracleComp spec P, IsTotalQueryBound (A >>= A₂) Q ∧
        Pr{let y ← (simulateQ impl X).run s >>= fun p ↦
            (simulateQ impl (X₂ p.1)).run p.2 >>= g p}[E y] ≤
          Pr{let y ← (simulateQ (fun t ↦ impl (.inr t)) A).run s >>= fun p ↦
            (simulateQ (fun t ↦ impl (.inr t)) (A₂ p.1)).run p.2 >>= g (p.1.1.1, p.2)}[E y] := by
    intro X
    induction X using OracleComp.inductionOn with
    | pure a =>
      intro Q hX s
      rw [pure_bind] at hX
      refine ⟨pure ⟨(a, s, Q), hX⟩, by simpa using hA₂ ⟨(a, s, Q), hX⟩, ?_⟩
      simpa using hle₂ ⟨(a, s, Q), hX⟩
    | query_bind t k ih =>
      intro Q hX s
      rw [bind_assoc, Common.isWeightBound_query_bind_iff] at hX
      obtain ⟨ht, hk⟩ := hX
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
      rcases t with n | t
      · -- At a coin, the average is below the best continuation.
        have hk' : ∀ u, Common.QueryCostAtMost (k u >>= X₂) w Q := fun u ↦ by
          simpa [hw0] using hk u
        choose A hA hle using fun u ↦ ih u Q (hk' u) s
        let f : Fin (n + 1) → ℝ≥0∞ := fun u ↦
          Pr{let y ← (simulateQ (fun t ↦ impl (.inr t)) (A u)).run s >>= fun p ↦
            (simulateQ (fun t ↦ impl (.inr t)) (A₂ p.1)).run p.2 >>= g (p.1.1.1, p.2)}[E y]
        obtain ⟨u₀, hu₀⟩ := Finite.exists_max f
        refine ⟨A u₀, hA u₀, ?_⟩
        refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦ ?_
        rw [hcoin n s z hz]
        exact (hle z.1).trans (hu₀ z.1)
      · -- At an oracle query, the adversary queries and then follows the best continuation.
        have hQ : 1 ≤ Q := hw1 t ▸ ht
        have hk' : ∀ u, Common.QueryCostAtMost (k u >>= X₂) w (Q - 1) := fun u ↦ hw1 t ▸ hk u
        choose A hA hle using fun u ↦ ih u (Q - 1) (hk' u) (next s t u)
        refine ⟨liftM (spec.query t) >>= A, ?_, ?_⟩
        · rw [bind_assoc]
          exact isTotalQueryBound_query_bind_iff.mpr ⟨by omega, hA⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
          refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
          rw [hnext t s z hz]
          exact hle z.1
  obtain ⟨A, hA, hle⟩ := h₁ X₁ Q hX s
  refine ⟨P, (fun p ↦ (p.1.1, p)) <$> A, fun p ↦ A₂ p.2, ?_, ?_⟩
  · rwa [bind_map_left]
  · refine hle.trans (le_of_eq ?_)
    simp only [simulateQ_map, StateT.run_map, bind_map_left]

/-- **Derandomization with a cut against the random oracle**. An adversary with coins in two
stages does no better than some deterministic adversary in two stages of the same query budget
over both stages, for any continuation of the output and the cache at the cut and the output and
the cache at the end, and any event. -/
theorem exists_det_staged {α β γ : Type}
    (g : α × KeccakCalls.QueryCache → β × KeccakCalls.QueryCache → ProbComp γ) (E : γ → Prop)
    (X₁ : OracleComp (unifSpec + KeccakCalls) α) (X₂ : α → OracleComp (unifSpec + KeccakCalls) β)
    (Q : ℕ) (hX : Common.QueryCostAtMost (X₁ >>= X₂) hashCalls Q) (c : KeccakCalls.QueryCache) :
    ∃ (S : Type) (A₁ : OracleComp KeccakCalls (α × S)) (A₂ : α × S → OracleComp KeccakCalls β),
      IsTotalQueryBound (A₁ >>= A₂) Q ∧
        Pr{let y ← (simulateQ KeccakCalls.romImpl X₁).run c >>= fun p ↦
            (simulateQ KeccakCalls.romImpl (X₂ p.1)).run p.2 >>= g p}[E y] ≤
          Pr{let y ← (simulateQ KeccakCalls.randomOracle A₁).run c >>= fun p ↦
            (simulateQ KeccakCalls.randomOracle (A₂ p.1)).run p.2 >>= g (p.1.1, p.2)}[E y] :=
  exists_det_of_staged KeccakCalls.romImpl stepCache
    (fun n c z hz ↦ by
      rw [romImpl_inl_run, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rfl)
    (fun _ _ _ hz ↦ snd_eq_stepCache hz) hashCalls (fun _ ↦ rfl) (fun _ ↦ rfl) g E X₁ X₂ Q hX c

/-! ## The staged runs -/

variable {α β γ : Type}

/-- A query to `π` or `π⁻¹`, recorded in the transcript. -/
def recordPerm : QueryImpl (Common.permutationOracleSpec KeccakState)
    (StateT PermutationTranscript (OracleComp (Common.permutationOracleSpec KeccakState))) :=
  fun q ↦ StateT.mk fun T ↦ (fun a ↦ (a, T ++ [(q, a)])) <$>
    (liftM ((Common.permutationOracleSpec KeccakState).query q) :
      OracleComp (Common.permutationOracleSpec KeccakState) KeccakState)

/-- **The adversary in two stages as one adversary**. The first stage runs with its queries
recorded from an empty transcript, then the second stage runs on its output. -/
def stagedAdv (A₁ : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (A₂ : α → OracleComp (Common.permutationOracleSpec KeccakState) γ) :
    OracleComp (Common.permutationOracleSpec KeccakState) ((α × PermutationTranscript) × γ) := do
  let p ← (simulateQ recordPerm A₁).run []
  let y ← A₂ p.1
  return (p, y)

/-- **The run in two stages in the random-permutation model**. The first stage runs against the
lazily sampled permutation with its queries recorded. The second stage runs on its output against
the same permutation. Then `V` runs on the output of the second stage. The outcome is the output
of the first stage and its transcript, the output of the second stage and the result of `V`. -/
noncomputable def detRunStaged (A₁ : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (A₂ : α → OracleComp (Common.permutationOracleSpec KeccakState) γ)
    (V : γ → OracleComp KeccakCalls β) : ProbComp ((α × PermutationTranscript) × γ × β) := do
  let (x, s₁) ← (simulateQ loggedPermDet A₁).run ([], [])
  let (y, s₂) ← (simulateQ loggedPermDet (A₂ x)).run s₁
  let v ← (simulateQ keccakCallsOverRandomPermutation (V y)).run' s₂.1
  return ((x, s₁.2), y, v)

/-- **The run in two stages in the random-oracle model**. The first stage runs against the two
random oracles from the empty cache. The second stage runs on its output from the cache at the
cut. Then `V` runs on the output of the second stage. The first stage gives an output and a
state for the second stage. The outcome is the output of the first stage and the cache at the
cut, the output of the second stage and the result of `V`. -/
noncomputable def romRunStaged {S : Type} (A₁ : OracleComp KeccakCalls (α × S))
    (A₂ : α × S → OracleComp KeccakCalls γ) (V : γ → OracleComp KeccakCalls β) :
    ProbComp ((α × KeccakCalls.QueryCache) × γ × β) := do
  let p ← (simulateQ KeccakCalls.randomOracle A₁).run ∅
  let q ← (simulateQ KeccakCalls.randomOracle (A₂ p.1)).run p.2
  let r ← (simulateQ KeccakCalls.randomOracle (V q.1)).run q.2
  return ((p.1.1, p.2), q.1, r.1)

/-- **The run in two stages in the random-permutation model, for an adversary with coins**
(`runAdversaryThen` with a cut). The first stage runs against the lazily sampled permutation from
no edge with its queries recorded. The second stage runs on its output against the same
permutation. Then `V` runs on the output of the second stage. The outcome is as in
`detRunStaged`. -/
noncomputable def runAdversaryThenStaged (B₁ : OracleComp Common.RandomPermutationOracles α)
    (B₂ : α → OracleComp Common.RandomPermutationOracles γ) (V : γ → OracleComp KeccakCalls β) :
    ProbComp ((α × PermutationTranscript) × γ × β) := do
  let p ← (simulateQ loggedRandomPermutationOracles B₁).run ([], [])
  let q ← (simulateQ loggedRandomPermutationOracles (B₂ p.1)).run p.2
  let v ← (simulateQ keccakCallsOverRandomPermutation (V q.1)).run' q.2.1
  return ((p.1, p.2.2), q.1, v)

/-- **A transcript read as a cache of the two random oracles**. At a message the cache holds the
Keccak-256 evaluation of the transcript (`keccakEvaluationsOfTranscript`). At a state it holds the
answer of the forward query of the transcript that the simulator takes from `F` (`fwdF0`). -/
def transcriptCache (T : PermutationTranscript) : KeccakCalls.QueryCache :=
  QueryCache.ofFn fun
    | .inl m => lookupEvaluation (keccakEvaluationsOfTranscript T) m
    | .inr s => fwdF0 T s

/-! ## The recorded transcript -/

/-- Against the lazily sampled permutation, the transcript the adversary records is the
transcript of the oracle. -/
theorem run_loggedPermDet_recordPerm
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (P : Common.PermutationEdges KeccakState) (T : PermutationTranscript) :
    (simulateQ loggedPermDet ((simulateQ recordPerm A).run T)).run (P, T) =
      (fun z ↦ ((z.1, z.2.2), z.2)) <$> (simulateQ loggedPermDet A).run (P, T) := by
  induction A using OracleComp.inductionOn generalizing P T with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, recordPerm, StateT.run_mk,
      loggedPermDet, loggedRandomPermutationOracles, map_bind, bind_map_left]
    exact bind_congr fun r ↦ ih r.1 r.2 _

/-- On bytes, the transcript the adversary records is the transcript of `logRel`. -/
theorem run_logRel_recordPerm (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (T : PermutationTranscript) :
    (simulateQ logRel ((simulateQ recordPerm A).run T)).run T =
      (fun z ↦ ((z.1, z.2), z.2)) <$> (simulateQ logRel A).run T := by
  induction A using OracleComp.inductionOn generalizing T with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, recordPerm, StateT.run_mk, logRel,
      map_bind, bind_map_left]
    exact bind_congr fun a ↦ ih a _

/-- The run in two stages is the one-stage run of `stagedAdv`. -/
theorem detRunStaged_eq (A₁ : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (A₂ : α → OracleComp (Common.permutationOracleSpec KeccakState) γ)
    (V : γ → OracleComp KeccakCalls β) :
    detRunStaged A₁ A₂ V =
      (fun z ↦ (z.1.1, z.1.2, z.2)) <$> detRun (stagedAdv A₁ A₂) (fun z ↦ V z.2) := by
  simp only [detRunStaged, detRun, stagedAdv, simulateQ_bind, StateT.run_bind,
    run_loggedPermDet_recordPerm, bind_map_left, map_bind, simulateQ_pure, StateT.run_pure,
    pure_bind, bind_assoc, map_pure]

/-- `stagedAdv` makes the queries of its two stages. -/
theorem isTotalQueryBound_stagedAdv
    {A₁ : OracleComp (Common.permutationOracleSpec KeccakState) α}
    {A₂ : α → OracleComp (Common.permutationOracleSpec KeccakState) γ} {Q : ℕ}
    (hA : (A₁ >>= A₂).IsTotalQueryBound Q) : (stagedAdv A₁ A₂).IsTotalQueryBound Q := by
  suffices h : ∀ (T : PermutationTranscript) (Q : ℕ), (A₁ >>= A₂).IsTotalQueryBound Q →
      ((simulateQ recordPerm A₁).run T >>= fun p ↦
        A₂ p.1 >>= fun y ↦ pure (p, y)).IsTotalQueryBound Q from h [] Q hA
  clear hA Q
  induction A₁ using OracleComp.inductionOn with
  | pure a =>
    intro T Q hA
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, bind_pure_comp] at hA ⊢
    exact (isQueryBound_map_iff _ _ _ _ _).2 hA
  | query_bind q k ih =>
    intro T Q hA
    rw [bind_assoc, isTotalQueryBound_query_bind_iff] at hA
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, recordPerm, StateT.run_mk, bind_map_left,
      bind_assoc]
    exact isTotalQueryBound_query_bind_iff.mpr ⟨hA.1, fun u ↦ ih u _ _ (hA.2 u)⟩

/-! ## Coins in the random-permutation model -/

/-- **Coins do not help in the random-permutation model, with a cut**. Against
`loggedRandomPermutationOracles`, an adversary with coins in two stages of at most `Q` queries to
`π` and `π⁻¹` over both stages does no better than some deterministic adversary in two stages of
at most `Q` queries over both stages, for every event of the outcome (`rpmRun_le_det` with a
cut). The first deterministic stage gives the output of the first stage and a state. -/
theorem rpmRunStaged_le_det {B₁ : OracleComp Common.RandomPermutationOracles α}
    {B₂ : α → OracleComp Common.RandomPermutationOracles γ} {Q : ℕ}
    (hB : Common.QueryCostAtMost (B₁ >>= B₂) Common.permutationCallCost Q)
    (V : γ → OracleComp KeccakCalls β) (E : (α × PermutationTranscript) × γ × β → Prop) :
    ∃ (S : Type) (A₁ : OracleComp (Common.permutationOracleSpec KeccakState) (α × S))
      (A₂ : α × S → OracleComp (Common.permutationOracleSpec KeccakState) γ),
      (A₁ >>= A₂).IsTotalQueryBound Q ∧
        Pr{let z ← runAdversaryThenStaged B₁ B₂ V}[E z] ≤
          Pr{let z ← detRunStaged A₁ A₂ V}[E ((z.1.1.1, z.1.2), z.2)] := by
  obtain ⟨S, A₁, A₂, hA, hle⟩ := exists_det_of_staged loggedRandomPermutationOracles
    (fun s q a ↦ (stepLog s.1 q a, s.2 ++ [(q, a)]))
    (fun n s z hz ↦ by
      simp only [loggedRandomPermutationOracles, liftM, monadLift, MonadLift.monadLift,
        StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rfl)
    (fun _ _ _ hz ↦ snd_eq_stepLog hz) Common.permutationCallCost (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun p q ↦ (fun v ↦ ((p.1, p.2.2), q.1, v)) <$>
      (simulateQ keccakCallsOverRandomPermutation (V q.1)).run' q.2.1)
    E B₁ B₂ Q hB ([], [])
  refine ⟨S, A₁, A₂, hA, ?_⟩
  refine (le_of_eq ?_).trans (hle.trans (le_of_eq ?_))
  · simp only [runAdversaryThenStaged, bind_pure_comp]
  · rw [← prEvent_map]
    simp only [detRunStaged, bind_pure_comp, map_bind, Functor.map_map]
    rfl

/-! ## The random-oracle adversary at the cut -/

/-- **The first stage of the transfer's random-oracle adversary**. It is the first stage with the
indifferentiability simulator, its oracle queries read on lanes (as `romAdvG`). It gives the
output of the first stage, its transcript and the state of the simulator. -/
noncomputable def romAdvG₁ (A₁ : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    OracleComp CSpec ((α × PermutationTranscript) × KSim) :=
  simulateQ ofRHF ((simulateQ (Common.advImpl2 Common.keccakPadding) (advRG A₁)).run
    (Common.SimState.init Common.KState.zero))

/-- **The second stage of the transfer's random-oracle adversary**. It is the second stage on the
output of the first, with its transcript continued from the transcript at the cut and the
indifferentiability simulator continued from its state at the cut. -/
noncomputable def romAdvG₂ (A₂ : α → OracleComp (Common.permutationOracleSpec KeccakState) γ)
    (r : (α × PermutationTranscript) × KSim) :
    OracleComp CSpec ((γ × PermutationTranscript) × KSim) :=
  simulateQ ofRHF ((simulateQ (Common.advImpl2 Common.keccakPadding)
    ((simulateQ logRel (A₂ r.1.1)).run r.1.2)).run r.2)

/-- The transfer's random-oracle adversary of `stagedAdv` is its first stage, then its second
stage. -/
theorem romAdvG_stagedAdv (A₁ : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (A₂ : α → OracleComp (Common.permutationOracleSpec KeccakState) γ) :
    romAdvG (stagedAdv A₁ A₂) =
      romAdvG₁ A₁ >>= fun r ↦ (fun b ↦ (r.1, b.1.1)) <$> romAdvG₂ A₂ r := by
  simp only [romAdvG, romAdvG₁, romAdvG₂, Common.advS2, advRG, stagedAdv, StateT.run'_eq,
    simulateQ_bind, StateT.run_bind, run_logRel_recordPerm, simulateQ_map, StateT.run_map,
    bind_map_left, map_bind, Functor.map_map, bind_pure_comp]

/-- The two stages of the transfer's random-oracle adversary are the transfer's random-oracle
adversary of the two stages as one adversary, before its output is read. -/
theorem romAdvG₁_bind (A₁ : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (A₂ : α → OracleComp (Common.permutationOracleSpec KeccakState) γ) :
    romAdvG₁ A₁ >>= romAdvG₂ A₂ =
      simulateQ ofRHF ((simulateQ (Common.advImpl2 Common.keccakPadding) (advRG (A₁ >>= A₂))).run
        (Common.SimState.init Common.KState.zero)) := by
  simp only [romAdvG₁, advRG, simulateQ_bind, StateT.run_bind]
  rfl

/-- **The transcript at the cut is the cache at the cut**. On every run of the first stage of
the transfer's random-oracle adversary from the empty cache, the transcript read as a cache is
the cache of the two random oracles. -/
theorem transcriptCache_romAdvG₁ (A₁ : OracleComp (Common.permutationOracleSpec KeccakState) α)
    {p : ((α × PermutationTranscript) × KSim) × KeccakCalls.QueryCache}
    (hp : p ∈ support ((simulateQ KeccakCalls.romImpl (romAdvG₁ A₁)).run ∅)) :
    transcriptCache p.1.1.2 = p.2 := by
  rw [romAdvG₁, ← cmap_empty, support_eq_of_evalDistEq (run_ofRHF _ ∅), support_map] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  have hz : (w.1.1, w.2) ∈ support ((simulateQ HFS.romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A₁))).run ∅) := by
    rw [Common.advS2, StateT.run'_eq, simulateQ_map, StateT.run_map, support_map]
    exact ⟨w, hw, rfl⟩
  have ht := LeanPcs.Sound.transcriptHashes_eq_of_mem_support A₁ hz
  have hf := LeanPcs.Sound.cacheF_fwdF0 A₁ hz
  refine QueryCache.ext fun t ↦ ?_
  rcases t with m | s
  · simp only [transcriptCache, QueryCache.ofFn_apply, Prod.map, id, ht, cmap_inl]
  · simp only [transcriptCache, QueryCache.ofFn_apply, Prod.map, id]
    exact (hf s).symm

/-! ## The transfer with a cut -/

/-- **From the random-permutation model to the two-oracle random-oracle model, with a cut.** For
an adversary in two stages `A₁`, `A₂` of at most `Q` queries to `π` and `π⁻¹` over both stages,
and a computation `V` that follows the duplex discipline with at most `QV` permutation calls,
every event of the transcript at the cut read as a cache (`transcriptCache`), the outputs and the
result of `V` in `detRunStaged` has probability at most that of the same event of the cache at the
cut, the outputs and the result of `V` in `romRunStaged`, for some adversary in two stages of at
most `Q` queries to the two random oracles over both stages, plus `rpmError (Q + QV)`. -/
theorem detRun_le_rom_staged (A₁ : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (A₂ : α → OracleComp (Common.permutationOracleSpec KeccakState) γ)
    (V : γ → OracleComp KeccakCalls β) (hV : ∀ y, DuplexVm (V y) []) {Q QV : ℕ}
    (hA : (A₁ >>= A₂).IsTotalQueryBound Q)
    (hVw : ∀ y, Common.QueryCostAtMost (V y) hashBlocks QV)
    (E : (α × KeccakCalls.QueryCache) × γ × β → Prop) :
    ∃ (S : Type) (A₁' : OracleComp KeccakCalls (α × S)) (A₂' : α × S → OracleComp KeccakCalls γ),
      (A₁' >>= A₂').IsTotalQueryBound Q ∧
        Pr{let z ← detRunStaged A₁ A₂ V}[E ((z.1.1, transcriptCache z.1.2), z.2)] ≤
          Pr{let z ← romRunStaged A₁' A₂' V}[E z] + rpmError (Q + QV) := by
  let V' : (α × PermutationTranscript) × γ → OracleComp KeccakCalls β := fun z ↦ V z.2
  let E' : ((α × PermutationTranscript) × γ) × β → Prop := fun z ↦
    E ((z.1.1.1, transcriptCache z.1.1.2), z.1.2, z.2)
  -- The transfer of `detRun_le_rom`, before the derandomization.
  have hT : Pr{let z ← detRun (stagedAdv A₁ A₂) V'}[E' z] ≤
      Pr{let z ← (simulateQ KeccakCalls.romImpl (romAdvG (stagedAdv A₁ A₂))).run ∅ >>=
        romStep V'}[E' z] + rpmError (Q + QV) := by
    rw [(detRun_evalDistEq _ V').prEvent_eq, gameG]
    obtain ⟨h, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advRG (stagedAdv A₁ A₂))
      (fun _ z ↦ postG V' z) (fun _ z ↦ duplex_postG V' (fun z ↦ hV z.2) z) (Q + QV)
      (isWeightBound_gameG (isTotalQueryBound_stagedAdv hA) fun z ↦ hVw z.2) E'
    exact h.trans (add_le_add (romGameG_le _ V' E') le_rfl)
  -- The random-oracle experiment, with the cache at the cut.
  let g : ((α × PermutationTranscript) × KSim) × KeccakCalls.QueryCache →
      ((γ × PermutationTranscript) × KSim) × KeccakCalls.QueryCache →
        ProbComp ((α × KeccakCalls.QueryCache) × γ × β) := fun p q ↦
    (fun r ↦ ((p.1.1.1, p.2), q.1.1.1, r.1)) <$>
      (simulateQ KeccakCalls.randomOracle (V q.1.1.1)).run q.2
  have hC : Pr{let z ← (simulateQ KeccakCalls.romImpl (romAdvG (stagedAdv A₁ A₂))).run ∅ >>=
        romStep V'}[E' z] ≤
      Pr{let y ← (simulateQ KeccakCalls.romImpl (romAdvG₁ A₁)).run ∅ >>= fun p ↦
        (simulateQ KeccakCalls.romImpl (romAdvG₂ A₂ p.1)).run p.2 >>= g p}[E y] := by
    rw [romAdvG_stagedAdv]
    simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map, bind_assoc,
      bind_map_left]
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun q _ ↦ ?_
    rw [romStep, prEvent_map, prEvent_map]
    exact le_of_eq (by simp only [E', V', transcriptCache_romAdvG₁ A₁ hp])
  have hcost : Common.QueryCostAtMost (romAdvG₁ A₁ >>= romAdvG₂ A₂) hashCalls Q := by
    rw [romAdvG₁_bind]
    exact isWeightBound_simulateQ_ofRHF (Common.isWeightBound_run_simulateQ _ wR wHF
      isWeightBound_advImpl2 (isWeightBound_advRG hA) _)
  obtain ⟨S, B₁, B₂, hB, hD⟩ := exists_det_staged g E (romAdvG₁ A₁) (romAdvG₂ A₂) Q hcost ∅
  refine ⟨_, (fun p ↦ (p.1.1.1, p)) <$> B₁, fun q ↦ (fun b ↦ b.1.1) <$> B₂ q.2, ?_, ?_⟩
  · rw [bind_map_left, ← map_bind]
    exact (isQueryBound_map_iff _ _ _ _ _).2 hB
  · rw [detRunStaged_eq, prEvent_map]
    refine hT.trans (add_le_add (hC.trans (hD.trans (le_of_eq ?_))) le_rfl)
    simp only [romRunStaged, simulateQ_map, StateT.run_map, bind_map_left, bind_pure_comp]
    rfl

end LeanVM.RpmVcv

end
