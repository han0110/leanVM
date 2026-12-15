/-
  LeanPcs.Zk.ZeroKnowledge

  Zero knowledge of leanPCS for `labelSimulator`, in VCVio and in the statement's model, from the
  bound on a hit in the ideal game of `realZkGame`, and that bound from the five estimates.
-/

module

import LeanPcs.Zk.Games.Budget
import LeanPcs.Zk.Games.IdealHop
import LeanPcs.Zk.Hit.Uniform
import LeanPcs.Zk.Hit.TreeIndex
import LeanPcs.Zk.Record.History
import LeanPcs.Zk.Record.Driven
public import LeanPcs.Zk.Record.Queries
import LeanPcs.Zk.Record.Opened
import LeanPcs.Zk.Record.OpenedCut
import LeanPcs.Zk.Record.Block
import LeanPcs.Zk.Record.CutTree
import LeanPcs.Zk.Record.Levels
import LeanPcs.Zk.Record.Assembly
import LeanPcs.Zk.Record.Birth
import LeanPcs.Zk.Record.Estimate
import LeanPcs.Zk.Record.CutNext
import LeanPcs.Model.VerifierEq
public import LeanPcs.Zk.Vcv

/-!
# The hit bound and zero knowledge

Let the adversary make at most `Q` calls of `π` and `π⁻¹` (`adversary.QueriesAtMost Q`). Then
`realZkGame` makes at most `B = Q + 2^34` calls and tree calls (`queryCostAtMost_realZkGame`). The
real experiment in VCVio has the law of the real game of `realZkGame` (`Rpm.Pr_run`,
`pr_run_realExperiment`). The coupling (`prEvent_realGame_idealGame_le`) moves it to the ideal game
of `realZkGame` at the budget `B`, for the probability of a hit in that ideal game and
`B² / 2^1600`. The ideal game has the law of the ideal experiment with `labelSimulator` in VCVio
(`idealGame_realZkGame_eq`, `progGame_words_dummy`). `hitProb_realZkGame_le` bounds the
probability of a hit by `hitBound B`, and `hitBound_add_le` bounds the two terms by
`zeroKnowledgeBoundVcv Q`. The statement's form follows by `Rpm.Pr_run` and `Pr_runProgrammable`
(`zeroKnowledge_iff_vcv`).

* `recordEstimate`: the record estimate at every tree, from the proved bridge statements.
* `hitProb_realZkGame_le`: for an adversary of at most `Q` calls, the probability of a hit in the
  ideal game of `realZkGame` is at most `hitBound (Q + 2^34)`. It is
  `hitProb_realZkGame_le_of_estimates` at `B = Q + 2^34`, which needs `2^34 ≤ B` and at most `B`
  calls and tree calls of `realZkGame` (`queryCostAtMost_realZkGame`). The pair and birth estimates
  come from the proved bridge statements and the algebra (the pair estimate at tree `0` from
  `pairEstimate_zero`), the capacity and inverse estimates from `capacityEstimate` and
  `inverseEstimate`, and the index rule from `treeIndexRule_segments`.
* `zeroKnowledgeVcv_of_hitBound`: zero knowledge for `labelSimulator` in VCVio from the bound on a
  hit.
* `LeanPcs.zeroKnowledge_iff_vcv`: `ZeroKnowledge` is `ZeroKnowledgeVcv`, for every simulator.
* `LeanPcs.zeroKnowledgeVcv`, `LeanPcs.zeroKnowledge`: the end theorem in VCVio and in the
  statement's model.
-/

namespace LeanPcs.Zk

open LeanVM.Semantics LeanPcs LeanPcs.RpmVcv OracleComp
open scoped ENNReal

@[expose] public section


/-! ## The hit bound in the ideal game of `realZkGame` -/

/-- **The record estimate** at every tree. -/
theorem recordEstimate :
    ∀ (adversary : ZeroKnowledgeAdversary) i, RecordEstimate adversary i :=
  fun adversary i ↦
  recordEstimate_of_bridge adversary i historyFactorization queriesByTree
    queryPositions drivenProofSim openedWordsAgreeCut
    (firstBlockOfWords) cutHoldsTree
    cutNextInstall (leafAlgebraRows i)

/-- **The probability of a hit** in the ideal game of `realZkGame` is at most `hitBound (Q + 2^34)`
for an adversary of at most `Q` calls. -/
theorem hitProb_realZkGame_le {adversary : ZeroKnowledgeAdversary}
    {Q : ℕ} (hQ : adversary.QueriesAtMost Q) :
    hitProb (realZkGame adversary) ≤ hitBound (Q + 2 ^ 34) :=
  hitProb_realZkGame_le_of_estimates adversary (Q + 2 ^ 34) (Nat.le_add_left _ _)
    (queryCostAtMost_realZkGame hQ) (recordEstimate adversary)
    (fun i ↦ birthEstimate_of_bridge adversary i historyFactorization queriesByTree
      openedWordsAgree (firstBlockOfWords)
      cutHoldsTree (birthAlgebra i))
    (fun i ↦ match i with
      | 0 => pairEstimate_zero adversary
      | j + 1 => pairEstimate_of_bridge adversary (j + 1) historyFactorization
          queriesByTree drivenPublicLaw openedWordsAgree
          (firstBlockOfWords)
          cutHoldsTree (pairAlgebra j))
    (capacityEstimate (treeIndexRule_segments adversary)) (inverseEstimate adversary)
    (treeIndexRule_segments adversary)

/-! ## Zero knowledge from the hit bound -/

/-- Two nonnegatives differ by at most `b` if and only if each, read in `ℝ≥0∞`, is at most the
other plus `b`. -/
private theorem abs_sub_le_iff_ofReal {x y b : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    Rat.abs (x - y) ≤ b ↔
      ENNReal.ofReal (x : ℝ) ≤ ENNReal.ofReal (y : ℝ) + ENNReal.ofReal (b : ℝ) ∧
        ENNReal.ofReal (y : ℝ) ≤ ENNReal.ofReal (x : ℝ) + ENNReal.ofReal (b : ℝ) := by
  rw [← ENNReal.ofReal_add (by exact_mod_cast hy) (by exact_mod_cast hb),
    ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← ENNReal.ofReal_add (by exact_mod_cast hx) (by exact_mod_cast hb),
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  norm_cast
  unfold Rat.abs
  split_ifs <;> constructor <;> intro h <;> first | exact ⟨by linarith, by linarith⟩ | linarith

/-- The statement's bound, read in `ℝ≥0∞`, is `8 (Q + 2^34)² / 2^384`. -/
private theorem ofReal_zeroKnowledgeBound (Q : ℕ) :
    ENNReal.ofReal (zeroKnowledgeBound Q : ℝ) = ((8 * (Q + 2 ^ 34) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
  rw [show zeroKnowledgeBound Q = ((8 * (Q + 2 ^ 34) ^ 2 : ℕ) : ℚ) / 2 ^ 384 by
      rw [zeroKnowledgeBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_ofNat],
    Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_natCast, div_eq_mul_inv, ENNReal.inv_pow]

/-- The bound in `ℝ≥0∞` is `8 (Q + 2^34)² / 2^384`. -/
private theorem zeroKnowledgeBoundVcv_eq (Q : ℕ) :
    zeroKnowledgeBoundVcv Q = ((8 * (Q + 2 ^ 34) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
  rw [zeroKnowledgeBoundVcv, div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]

/-- **The statement's zero knowledge is VCVio's**, for every simulator. -/
theorem _root_.LeanPcs.zeroKnowledge_iff_vcv (simulator : ZeroKnowledgeSimulator) :
    ZeroKnowledge simulator ↔ ZeroKnowledgeVcv simulator := by
  refine forall_congr' fun adversary ↦ forall_congr' fun Q ↦ forall_congr' fun _ ↦ ?_
  rw [abs_sub_le_iff_ofReal (Rpm.Pr_nonneg _ _) (Rpm.Pr_nonneg _ _)
      (by rw [zeroKnowledgeBound]; positivity),
    Rpm.Pr_run, Pr_runProgrammable, ofReal_zeroKnowledgeBound, ← zeroKnowledgeBoundVcv_eq,
    zeroKnowledgeRealExperimentVcv, zeroKnowledgeIdealExperimentVcv]

/-- **Zero knowledge of leanPCS in VCVio** for `labelSimulator`, if for every adversary of at
most `Q` calls the probability of a hit in the ideal game of `realZkGame` is at most
`hitBound (Q + 2^34)`. -/
theorem zeroKnowledgeVcv_of_hitBound
    (hhit : ∀ (adversary : ZeroKnowledgeAdversary) (Q : ℕ), adversary.QueriesAtMost Q →
      hitProb (realZkGame adversary) ≤ hitBound (Q + 2 ^ 34)) :
    ZeroKnowledgeVcv labelSimulator := by
  intro adversary Q hQ
  have hε : hitProb (realZkGame adversary) +
      (((Q + 2 ^ 34) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card KeccakState ≤ zeroKnowledgeBoundVcv Q := by
    rw [zeroKnowledgeBoundVcv_eq]
    exact (add_le_add (hhit adversary Q hQ) le_rfl).trans (hitBound_add_le _)
  have hreal : Pr{let b ← zeroKnowledgeRealExperimentVcv adversary}[b = true] =
      Pr{let a ← realGame (realZkGame adversary)}[a = true] :=
    (Rpm.Pr_run _ _).symm.trans <| by
      rw [Model.zeroKnowledgeRealExperiment_eq]
      exact pr_run_realExperiment adversary _
  have hideal :
      Pr{let b ← zeroKnowledgeIdealExperimentVcv labelSimulator adversary}[
        b = true] = Pr{let a ← idealGame (realZkGame adversary)}[a = true] :=
    (progGame_words_dummy adversary _).symm.trans
      (idealGame_realZkGame_eq adversary _).symm
  obtain ⟨h₁, h₂⟩ := prEvent_realGame_idealGame_le (realZkGame adversary) (Q + 2 ^ 34)
    (queryCostAtMost_realZkGame hQ) (· = true)
  rw [hreal, hideal]
  exact ⟨h₁.trans (add_le_add le_rfl hε), h₂.trans (add_le_add le_rfl hε)⟩

/-! ## The end theorems -/

/-- **Zero knowledge of leanPCS in VCVio** for the label simulator. -/
theorem _root_.LeanPcs.zeroKnowledgeVcv : ZeroKnowledgeVcv labelSimulator :=
  zeroKnowledgeVcv_of_hitBound fun _ _ ↦ hitProb_realZkGame_le

/-- **Zero knowledge of leanPCS** in the random-permutation model with a programmable simulator,
for the label simulator: `LeanPcs.zeroKnowledgeVcv` in the statement's model. -/
theorem _root_.LeanPcs.zeroKnowledge : ZeroKnowledge labelSimulator :=
  (zeroKnowledge_iff_vcv _).2 zeroKnowledgeVcv

end

end LeanPcs.Zk
