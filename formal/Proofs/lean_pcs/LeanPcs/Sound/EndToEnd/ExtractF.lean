/-
  LeanPcs.Sound.EndToEnd.ExtractF

  `advS2_advR`, `transcriptHashes_eq_of_mem_support` and `cacheF_fwdF0` of
  `Proofs/lean_vm/LeanVM/Protocol/Rpm/ExtractF.lean`, for an adversary of any output type (`advRG`,
  `Rpm/Generic.lean`) in place of a `DetAdversary`. The proofs are the stock proofs.
-/

module

public import LeanVM.Protocol.Rpm.ExtractF
public import LeanVM.Protocol.Rpm.Generic

/-!
# The transcript's answers are the simulator's cache, for any adversary

The stock module states these facts for an adversary `DetAdversary` of the stock verifier. The
two-stage adversary of leanPCS (`Staged.lean`) gives an output of another type, so this module
states them for an adversary of any output type:

* the transcript the adversary records on lanes is the byte transcript of the simulator
  (`advS2_advR`);
* the transcript's hashes are the cached hash answers (`transcriptHashes_eq_of_mem_support`);
* the transcript's first forward answers are the cached `F` answers (`cacheF_fwdF0`).
-/

namespace LeanPcs.Sound

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.RpmVcv
open OracleComp OracleSpec

@[expose] public section

/-- The transfer's adversary is the adversary with the simulator logging the byte queries, its
log read on lanes. -/
theorem advS2_advR {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    Common.advS2 Common.keccakPadding Common.KState.zero (advRG A) =
      (fun y ↦ (y.1, y.2.2.map entryOfRpm)) <$>
        (simulateQ (Common.advImplLog2 Common.keccakPadding) (simulateQ relP A)).run
          (Common.SimState.init Common.KState.zero, []) := by
  have h := advImpl2_logRel A [] (Common.SimState.init Common.KState.zero)
  rw [List.map_nil] at h
  rw [← h, Functor.map_map, Common.advS2, advRG, StateT.run'_eq]
  congr 1
  funext x
  simp only [List.map_map]
  have e : entryOfRpm ∘ entryToRpm = id := funext entryOfRpm_toRpm
  rw [e, List.map_id]

/-- On every reachable state of the transfer's ROM adversary (from the empty cache), the
Keccak-256 evaluations of the adversary's transcript are the random oracle's cached hash answers. -/
theorem transcriptHashes_eq_of_mem_support {α : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    {z : (α × PermutationTranscript) ×
      (Common.hfSpec Bytes Common.DigestBytes Common.KState).QueryCache}
    (hz : z ∈ support ((simulateQ (Common.hfSpec Bytes Common.DigestBytes Common.KState).romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))).run ∅)) :
    lookupEvaluation (keccakEvaluationsOfTranscript z.1.2) =
      fun m ↦ (z.2 (.inl m)).map Digest256.ofRpm := by
  rw [LeanPcs.Sound.advS2_advR, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO,
    Functor.map_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hfwd := Common.pathsOf_ideal2 Common.keccakPadding Common.KState.zero
    (simulateQ relP A) hw
  have hinv := cacheInv_run A _ (fun m d hd ↦ by simp at hd) w hw
  have hrep : w.2.1.1 = Common.replay Common.KState.zero w.2.1.2 := by
    have h1 := Common.run_simulateQ_foldRO
      (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding) (simulateQ relP A)
      (Common.SimState.init Common.KState.zero, []) (∅ : HFS.QueryCache)
    have hz' : ((w.1, w.2.1), w.2.2) ∈ support ((simulateQ HFS.romImpl
        ((simulateQ (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding)
          (simulateQ relP A)).run (Common.SimState.init Common.KState.zero, []))).run ∅) := by
      rw [h1, support_map]
      exact ⟨w, hw, rfl⟩
    exact Common.simulator2_state_eq_replay _ _ _
      (Common.fst_mem_support_of_mem_support_rom hz')
  have hrev : ∀ m d, w.2.2 (.inl m) = some d →
      (m, d) ∈ Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2 := by
    intro m d hd
    rw [Common.pathsOf, ← hrep]
    exact hinv m d hd
  have eT : (w.2.1.2.map entryOfRpm).map (fun e ↦ (permQueryToRpm e.1, KState.toRpm e.2)) =
      w.2.1.2 := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w.2.1.2]
    exact List.map_congr_left fun e _ ↦ entryToRpm_ofRpm e
  rw [hashesOf_transcriptPaths]
  funext m
  simp only [hashesOfB, transcriptPathsB, eT]
  rcases hc : w.2.2 (.inl m) with _ | d
  · have hn : (Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2).find?
        (·.1 = m) = none := by
      refine List.find?_eq_none.mpr fun p hp hpm ↦ ?_
      have h' := hfwd p hp
      simp only [decide_eq_true_eq] at hpm
      rw [hpm, hc] at h'
      cases h'
    rw [hn]
    rfl
  · obtain ⟨p, hp⟩ : ∃ p, (Common.pathsOf Common.keccakPadding Common.KState.zero
        w.2.1.2).find? (·.1 = m) = some p :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(m, d), hrev m d hc, by simp⟩)
    have hp1 := List.find?_some hp
    have h' := hfwd p (List.mem_of_find?_eq_some hp)
    simp only [decide_eq_true_eq] at hp1
    rw [hp1, hc, Option.some_inj] at h'
    rw [hp, h']
    rfl

/-- **The `F` answers the adversary's simulator cached are the transcript's `F` answers**, on
every reachable state of the transfer's random-oracle adversary. -/
theorem cacheF_fwdF0 {α : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    {z : (α × PermutationTranscript) ×
      (Common.hfSpec Bytes Common.DigestBytes Common.KState).QueryCache}
    (hz : z ∈ support ((simulateQ (Common.hfSpec Bytes Common.DigestBytes Common.KState).romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))).run ∅))
    (s : KeccakState) : cmap z.2 (.inr s) = fwdF0 z.1.2 s := by
  rw [LeanPcs.Sound.advS2_advR, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO,
    Functor.map_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hinv := f0Inv_run A _ ⟨rfl, fun x ↦ by simp [fwdF0]⟩ w hw
  change (cmap w.2.2) (.inr s) = fwdF0 (w.2.1.2.map entryOfRpm) s
  simp only [cmap, QueryCache.ofFn_apply]
  rw [hinv.2, ofRpm_toRpm, Option.map_map]
  have e : KState.ofRpm ∘ KState.toRpm = id := funext ofRpm_toRpm
  rw [e, Option.map_id]
  rfl

end

end LeanPcs.Sound
