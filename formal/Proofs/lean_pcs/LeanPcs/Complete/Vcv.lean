/-
  LeanPcs.Complete.Vcv

  The experiment of completeness and the completeness statement in VCVio.
-/

module

public import Security.LeanPcsCompleteness
public import Common.FieldLaws
public import Common.Probability
public import VCVio.EvalDist.ProbabilityNotation

/-!
# leanPCS's completeness in VCVio

The statement's experiment (`Security/LeanPcsCompleteness.lean`) is over its own model (`Rpm.Comp`,
probabilities in `Rat`). Here it is read in VCVio and run against VCVio's lazy permutation
(`Common.runWithRandomPermutation`), with bounds in `ℝ≥0∞`, each named with the suffix `Vcv`.
`LeanPcs/Complete/Completeness.lean` proves the statement's form from them
(`completeness_iff_vcv`).

* `completenessExperimentVcv`: the experiment against the lazy permutation.
* `CompletenessVcv`: the verifier rejects words in scope with probability at most
  `completenessBoundVcv Q`.
-/

namespace LeanPcs

open OracleComp
open scoped ENNReal

@[expose] public section

/-- **The completeness experiment**, in VCVio (`completenessExperiment`'s), run against the lazily
sampled permutation. -/
noncomputable def completenessExperimentVcv
    (adversary : CompletenessAdversary) : ProbComp (CompletenessChoice × Bool) :=
  Common.runWithRandomPermutation (Rpm.toOracleComp (completenessExperiment adversary))

/-- The completeness bound in `ℝ≥0∞` (`completenessBound`'s). -/
noncomputable def completenessBoundVcv (Q : ℕ) : ℝ≥0∞ :=
  ((Q : ℝ≥0∞) + 2 ^ 34) * (2 : ℝ≥0∞)⁻¹ ^ 320 + ((Q : ℝ≥0∞) + 2 ^ 34) * (2 : ℝ≥0∞)⁻¹ ^ 191 +
    ((Q : ℝ≥0∞) + 2 ^ 34) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508

/-- **Completeness in the random-permutation model**, in VCVio (`Completeness`'s).
For an adversary of at most `Q` calls (`QueriesAtMost`), the choice is in scope and the verifier
rejects with probability at most `completenessBoundVcv Q`. -/
def CompletenessVcv : Prop :=
  ∀ (adversary : CompletenessAdversary) (Q : ℕ), adversary.QueriesAtMost Q →
    Pr{let outcome ← completenessExperimentVcv adversary}[
        outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBoundVcv Q

end

end LeanPcs
