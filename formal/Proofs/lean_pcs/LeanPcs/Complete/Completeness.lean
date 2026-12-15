/-
  LeanPcs.Complete.Completeness

  Completeness of leanPCS in VCVio and in the statement's model.
-/

module

public import LeanPcs.Complete.Split
public import LeanPcs.Complete.Budget
public import LeanVM.Protocol.Compile.Rom.Complete
public import LeanVM.Protocol.Errors
import LeanVM.Protocol.Rpm.Generic
import LeanVM.Protocol.Rpm.Duplex
import LeanVM.Protocol.Rpm.Cost
import LeanPcs.ToVCVio.Coins
import LeanPcs.ToVCVio.QueryCost

/-!
# Completeness

`LeanPcs.completeness` proves `Completeness`.

* **The split** (`prEvent_realExperiment_le`, `Complete/Split.lean`): the verifier rejects a
  choice in scope only where the guards of the honest opening fail (`checkV`) after the start of
  the experiment (`openPrefix`).
* **The transfer** (`rpmRun_le_det`, `detRun_le_rom`): the guards move to the random-oracle model
  at the cost `rpmError`. They follow the duplex discipline (`duplexVm_checkV`), the start makes at
  most `Q + 2^33` calls (`queryCostAtMost_openPrefix`) and the guards at most `2^33`
  (`queryCostAtMost_checkV`).
* **The guards against the random oracles** (`prEvent_romExperiment_checkV_le`,
  `Complete/Rom.lean`): a failed proof of work or a zero challenge, for each of the
  `Q + 2^34` queries.
* **The bound** (`completenessErrors_le`) and `LeanPcs.completeness_iff_vcv`: `Completeness` is
  `CompletenessVcv`.
-/

namespace LeanPcs.Complete

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM (rpmError KeccakCalls callKeccak256 callKeccakF1600)
open LeanVM.RpmVcv (DuplexP DuplexVm hashBlocks duplexVm_iff_duplexP duplexP_queryF_bind
  admissibleVm_seedInput hOnly_queryH hOnly_buildTreeM duplexP_absorb duplexP_squeeze
  duplexP_absorbNonce duplexP_findNonceM rpmRun_le_det detRun_le_rom romStep_eq)
open LeanPcs.Prover
open LeanVM.Semantics (KeccakState)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section


/-! ## The bound -/

theorem completenessBound_nonneg (Q : ℕ) : 0 ≤ completenessBound Q := by
  unfold completenessBound
  positivity

/-- **The statement's bound of `Rat`, read in `ℝ≥0∞`**. -/
theorem ofReal_completenessBound (Q : ℕ) :
    ENNReal.ofReal (completenessBound Q : ℝ) = completenessBoundVcv Q := by
  have h1 : ENNReal.ofReal ((((Q : Rat) + 2 ^ 34 : Rat)) : ℝ) = (Q : ℝ≥0∞) + 2 ^ 34 := by
    rw [Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_natCast,
      Rpm.ofReal_ratCast_pow _ (by norm_num), Rpm.ofReal_ratCast_ofNat]
  unfold completenessBound completenessBoundVcv
  rw [Rpm.ofReal_ratCast_add (by positivity) (by positivity),
    Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_div_two_pow,
    Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_div_two_pow,
    Rpm.ofReal_ratCast_pow _ (by positivity), h1]

/-- `(1 - 2^-17)^(2^25) ≤ 2^-320` (`missProb_pow_four_le` at `k = 64`). -/
theorem missProb_pow_le : missProb Whir.queryGrindingBits ^ (2 ^ 25) ≤ (2 : ℝ≥0∞)⁻¹ ^ 320 := by
  have h := missProb_pow_four_le Whir.queryGrindingBits 64
  rwa [show 2 ^ Whir.queryGrindingBits * 4 * 64 = 2 ^ 25 by decide] at h

/-- **The errors are within the bound**: the guards at `Q + 2^34` queries, a failed proof of work
or a zero challenge each, and the transfer at `Q + 2^34` calls. -/
theorem completenessErrors_le (Q : ℕ) :
    ((Q + 2 ^ 33 + 2 ^ 33 : ℕ) : ℝ≥0∞) *
        (missProb Whir.queryGrindingBits ^ (2 ^ 25) + (Fintype.card E : ℝ≥0∞)⁻¹) +
      rpmError (Q + 2 ^ 33 + 2 ^ 33) ≤ completenessBoundVcv Q := by
  have hQ : ((Q + 2 ^ 33 + 2 ^ 33 : ℕ) : ℝ≥0∞) = (Q : ℝ≥0∞) + 2 ^ 34 := by
    push_cast
    ring
  have hm := missProb_pow_le
  have he : (Fintype.card E : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ ^ 191 := by
    have h : (Fintype.card E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ 192 := by
      rw [card_E, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
    rw [h]
    exact pow_le_pow_of_le_one (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹) (by norm_num) (by norm_num)
  rw [rpmError, hQ, mul_add, ENNReal.div_eq_inv_mul, ENNReal.inv_pow, mul_comm _ (_ ^ 2),
    completenessBoundVcv]
  gcongr

/-- **The statement's completeness is VCVio's.** -/
theorem _root_.LeanPcs.completeness_iff_vcv :
    Completeness ↔ CompletenessVcv := by
  refine forall_congr' fun adversary ↦ forall_congr' fun Q ↦ forall_congr' fun _ ↦ ?_
  rw [Rpm.Pr_run_le_iff _ _ (completenessBound_nonneg Q), ofReal_completenessBound]
  rfl

/-! ## The guards in the random-permutation model -/

/-- **The honest prover keeps the discipline**, from a sponge whose state is an earlier answer
(leanVM's `duplexP_proveFromM`). -/
theorem duplexP_runFromWithHash (fuel : ℕ) {α β : Type} (P : PcsProgram α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × ℕ)) (h : List KeccakState),
      sp.state ∈ h →
      DuplexP (Prover.runFromWithHash callKeccak256 callKeccakF1600 fuel P S sp cs) h
        fun _ _ ↦ True := by
  induction P with
  | ret a => intro S sp cs h _; trivial
  | fail => intro S sp cs h _; trivial
  | read k ih =>
    intro S sp cs h hs
    simp only [Prover.runFromWithHash]
    exact (duplexP_absorb hs _ _).bind fun sp' h' hsp ↦
      (ih _ _ _ _ _ hsp).bind fun _ _ _ ↦ trivial
  | sample k ih =>
    intro S sp cs h hs
    simp only [Prover.runFromWithHash]
    exact (duplexP_squeeze hs).bind fun r h' hr ↦ ih _ _ _ _ _ hr
  | grind bits k ih =>
    intro S sp cs h hs
    simp only [Prover.runFromWithHash]
    refine (duplexP_findNonceM bits hs fuel).bind fun r h' hr ↦ ?_
    split
    · trivial
    · exact (duplexP_absorbNonce hr _).bind fun r' h'' hr' ↦
        (ih _ _ _ _ hr').bind fun _ _ _ ↦ trivial
  | commit ht w row k ih =>
    intro S sp cs h hs
    simp only [Prover.runFromWithHash]
    refine ((hOnly_buildTreeM _ _).duplexP h).bind fun tree h' hh ↦ ?_
    subst hh
    exact (duplexP_absorb hs _ _).bind fun sp0 h0 hs0 ↦ (duplexP_absorb hs0 _ _).bind
      fun sp1 h1 hs1 ↦ (ih _ _ _ _ hs1).bind fun _ _ _ ↦ trivial
  | query i ps c k ih =>
    intro S sp cs h hs
    simp only [Prover.runFromWithHash]
    split
    · trivial
    · exact (ih _ _ _ _ _ hs).bind fun _ _ _ ↦ trivial


/-- **The guards keep the duplex discipline.** The out-of-domain points only hash, the seed's
input has zero capacity, and the honest prover and the replay permute only earlier answers. -/
theorem duplexVm_checkV (o : Option OpenInput) : DuplexVm (checkV o) [] := by
  rcases o with _ | ⟨shape, s, point, coins⟩
  · trivial
  rw [duplexVm_iff_duplexP]
  simp only [checkV, openCheck]
  split
  · split
    · trivial
    · refine ((Sound.hOnly_oodPointsWithHash _ _).duplexP []).bind fun z h hh ↦ ?_
      subst hh
      refine DuplexP.bind (Q := fun seed h' ↦ seed ∈ h') ?_ fun seed h' hs ↦ ?_
      · simp only [Sound.claimSeedWithHash]
        refine ((hOnly_queryH _).duplexP []).bind fun iv h' hh ↦ ?_
        subst hh
        exact (duplexP_queryF_bind _ _ _ _).mpr
          ⟨admissibleVm_seedInput _ _ _, fun y ↦ List.mem_cons_self⟩
      · refine (duplexP_runFromWithHash _ _ _ _ _ h' hs).grow.bind fun o h'' ho ↦ ?_
        split
        · trivial
        · refine (Sound.duplexP_pcsRun _ _ h'' (ho.2 hs)).bind fun r _ _ ↦ ?_
          split <;> trivial
  · trivial

/-- **The guards make at most `2^33` permutation calls**, a hash of `b` bytes `b / 136 + 1`
(`Zk.budgetOK_of`). -/
theorem queryCostAtMost_checkV (o : Option OpenInput) :
    Common.QueryCostAtMost (checkV o) hashBlocks (2 ^ 33) := by
  rcases o with _ | ⟨shape, s, point, coins⟩
  · exact Common.isWeightBound_pure _ _ _
  simp only [checkV]
  by_cases hv : shape.Valid
  · have h := Zk.budgetOK_of hv
    exact (queryCostAtMost_openCheck callKeccak256 callKeccakF1600
      (fun d ↦ (Common.isWeightBound_query hashBlocks (.inl d)).mono (by simp [hashBlocks, rate]))
      (fun x ↦ Common.isWeightBound_query hashBlocks (.inr x)) s point coins _
        h.1).mono h.2.2
  · simp only [openCheck, hv, ↓reduceIte]
    exact Common.isWeightBound_pure _ _ _

/-- A bound on a weight of at least one per query bounds the number of queries. -/
theorem isTotalQueryBound_of_queryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {w : ι → ℕ} (hw : ∀ t, 1 ≤ w t) {X : OracleComp spec α} {N : ℕ}
    (h : Common.QueryCostAtMost X w N) : IsTotalQueryBound X N := by
  induction X using OracleComp.inductionOn generalizing N with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    rw [isTotalQueryBound_query_bind_iff]
    have := hw t
    exact ⟨by omega, fun u ↦ ih u ((h.2 u).mono (by omega))⟩

/-- The guards make at most `2^33` queries. -/
theorem isTotalQueryBound_checkV (o : Option OpenInput) :
    IsTotalQueryBound (checkV o) (2 ^ 33) :=
  isTotalQueryBound_of_queryCostAtMost (fun t ↦ by rcases t <;> simp [hashBlocks])
    (queryCostAtMost_checkV o)

/-! ## The start of the transfer -/

/-- **The calls of a start between the two stages of an adversary.** If the adversary `X` then
`P` makes at most `Q` calls whatever commitment `P` reads, and the rest after an output `a` of `X`
at most `C` calls more than `P a` makes, the whole makes at most `Q + C` calls. -/
theorem queryCostAtMost_stages {α γ : Type} {β : α → Type}
    (X : OracleComp Common.RandomPermutationOracles α)
    (P : (a : α) → Option Commitment → OracleComp Common.RandomPermutationOracles (β a))
    (rest : α → OracleComp Common.RandomPermutationOracles γ) {Q C : ℕ}
    (hX : ∀ cm, Common.QueryCostAtMost (X >>= fun a ↦ (fun _ ↦ ()) <$> P a cm)
      Common.permutationCallCost Q)
    (hrest : ∀ a Q', (∀ cm, Common.QueryCostAtMost (P a cm) Common.permutationCallCost Q') →
      Common.QueryCostAtMost (rest a) Common.permutationCallCost (Q' + C)) :
    Common.QueryCostAtMost (X >>= rest) Common.permutationCallCost (Q + C) := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a =>
    simp only [pure_bind] at hX ⊢
    refine hrest a Q fun cm ↦ ?_
    have h := hX cm
    rw [map_eq_bind_pure_comp] at h
    exact Common.QueryCostAtMost.of_bind h
  | query_bind t k ih =>
    have hd := (Common.isWeightBound_query_bind_iff _ t _ Q).1 (by
      simpa only [bind_assoc] using hX none)
    simp only [bind_assoc] at hX ⊢
    rw [Common.isWeightBound_query_bind_iff]
    refine ⟨by omega, fun u ↦ (ih u (Q := Q - Common.permutationCallCost t) fun cm ↦ ?_).mono
      (by omega)⟩
    exact ((Common.isWeightBound_query_bind_iff _ t _ Q).1 (hX cm)).2 u

/-- **The start of the transfer makes at most `Q + 2^33` calls**, the adversary's `Q` and the
honest commitment's (`Zk.budgetOK_of`). -/
theorem queryCostAtMost_openPrefix (adversary : CompletenessAdversary) {Q : ℕ}
    (hQ : adversary.QueriesAtMost Q) :
    Common.QueryCostAtMost (openPrefix adversary) Common.permutationCallCost
      (Q + 2 ^ 33) := by
  have hF : ∀ x, Common.QueryCostAtMost (Common.queryPermutation x) Common.permutationCallCost 1 :=
    fun x ↦ Common.isWeightBound_query _ (Sum.inr (Common.PermutationQuery.forward x))
  have hcoin : ∀ {δ : Type} (c : ProbComp δ), Common.QueryCostAtMost
      (liftM c : OracleComp Common.RandomPermutationOracles δ) Common.permutationCallCost 0 :=
    fun c ↦ Common.isWeightBound_liftM_probComp _ (fun _ ↦ rfl) c
  unfold openPrefix
  refine queryCostAtMost_stages (Rpm.toOracleComp adversary.chooseWords)
    (fun a cm ↦ Rpm.toOracleComp (adversary.choosePoint a.1 a.2 cm)) _ (fun cm ↦ ?_)
    (fun a Q' hP ↦ ?_)
  · have h := (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hQ cm)
    simp only [Rpm.toOracleComp_bind] at h
    refine (congrArg (Common.QueryCostAtMost · _ _) ?_).mp h
    refine bind_congr fun a ↦ ?_
    obtain ⟨choice, state⟩ := a
    show Rpm.toOracleComp ((fun _ ↦ PUnit.unit) <$> adversary.choosePoint choice state cm) = _
    exact Rpm.toOracleComp_map _ _
  obtain ⟨choice, state⟩ := a
  dsimp only
  have hcommit : ∀ r, Common.QueryCostAtMost
      (Model.Prover.commit Common.queryPermutation choice.shape choice.words r)
      Common.permutationCallCost (2 ^ 33) := fun r ↦ by
    by_cases hv : choice.shape.Valid
    · exact (queryCostAtMost_commit _ hF _ _ r).mono (Zk.budgetOK_of hv).2.1
    · simp only [Model.Prover.commit, hv, ↓reduceIte]
      exact Common.isWeightBound_pure _ _ _
  refine ((hcoin _).bind fun r ↦ (hcommit r).bind (b := Q') fun c ↦ ?_).mono (by omega)
  rcases c with _ | committed
  · exact Common.isWeightBound_pure _ _ _
  · exact ((hP (some committed.commitment)).bind (b := 0) fun _ ↦ (hcoin _).bind (b := 0)
      fun _ ↦ Common.isWeightBound_pure _ _ 0).mono (by omega)

/-! ## The end theorems -/


/-- **Completeness of leanPCS in VCVio.** The verifier rejects a
choice in scope only where the guards fail (`prEvent_realExperiment_le`). The guards move to the
random oracles (`rpmRun_le_det`, `detRun_le_rom`), where each query fails a proof of work or gives
a zero challenge with a small probability (`prEvent_romExperiment_checkV_le`). -/
theorem _root_.LeanPcs.completenessVcv : CompletenessVcv := by
  intro adversary Q hQ
  rw [completenessExperimentVcv, toOracleComp_completenessExperiment]
  refine (prEvent_realExperiment_le adversary).trans ?_
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det (queryCostAtMost_openPrefix adversary hQ)
    checkV fun z ↦ z.2 = false
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A checkV duplexVm_checkV hA
    queryCostAtMost_checkV fun z ↦ z.2 = false
  have h3 := prEvent_romExperiment_checkV_le A' hA' isTotalQueryBound_checkV
  rw [romStep_eq, prEvent_map] at h2
  exact (h1.trans (h2.trans (add_le_add h3 le_rfl))).trans (completenessErrors_le Q)

/-- **Completeness of leanPCS** in the random-permutation model: `LeanPcs.completenessVcv` in the
statement's model. -/
theorem _root_.LeanPcs.completeness : Completeness :=
  completeness_iff_vcv.2 completenessVcv

end

end LeanPcs.Complete
