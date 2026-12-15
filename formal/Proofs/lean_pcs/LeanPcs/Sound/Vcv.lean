/-
  LeanPcs.Sound.Vcv

  The experiment of knowledge soundness and the knowledge-soundness statement in VCVio.
-/

module

public import Security.LeanPcsSoundness
public import Common.FieldLaws
public import Common.Probability
public import VCVio.EvalDist.ProbabilityNotation

/-!
# leanPCS's knowledge soundness in VCVio

The statement's experiment (`Security/LeanPcsSoundness.lean`) is over its own model (`Rpm.Comp`,
probabilities in `Rat`). Here it is read in VCVio and run against VCVio's lazy permutation
(`Common.runWithRandomPermutation`), with bounds in `ℝ≥0∞`, each named with the suffix `Vcv`.
`LeanPcs/Sound/KnowledgeSoundness.lean` proves the statement's form from them
(`knowledgeSoundness_iff_vcv`).

* `knowledgeSoundnessExperimentVcv`: the experiment against the lazy permutation.
* `KnowledgeSoundnessVcv`: the adversary breaks soundness with probability at most
  `knowledgeSoundnessBoundVcv Q`.
-/

namespace LeanPcs

open LeanVM.Protocol.Compile OracleComp
open scoped ENNReal

@[expose] public section

/-- **The knowledge-soundness experiment** at the rate exponent `logInvRate`, in VCVio
(`knowledgeSoundnessExperiment`'s), run against the lazily sampled permutation. -/
noncomputable def knowledgeSoundnessExperimentVcv (logInvRate : ℕ)
    (adversary : KnowledgeSoundnessAdversary) : ProbComp ExperimentOutcome :=
  Common.runWithRandomPermutation
    (Rpm.toOracleComp (knowledgeSoundnessExperiment logInvRate adversary))

/-- The knowledge-soundness bound in `ℝ≥0∞` (`knowledgeSoundnessBound`'s). -/
noncomputable def knowledgeSoundnessBoundVcv (Q : ℕ) : ℝ≥0∞ :=
  ((Q : ℝ≥0∞) + 2 ^ 14) * (2 : ℝ≥0∞)⁻¹ ^ 128 + 5 * ((Q : ℝ≥0∞) + 2 ^ 14) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **Knowledge soundness in the random-permutation model**, in VCVio (`KnowledgeSoundness`'s).
At every rate exponent `logInvRate`, an adversary of at most `Q` calls (`QueriesAtMost`) breaks
soundness with probability at most `knowledgeSoundnessBoundVcv Q`. -/
def KnowledgeSoundnessVcv (extractor : CommitTimeExtractor) : Prop :=
  ∀ (logInvRate : ℕ) (adversary : KnowledgeSoundnessAdversary) (Q : ℕ), adversary.QueriesAtMost Q →
    Pr{let outcome ← knowledgeSoundnessExperimentVcv logInvRate adversary}[
        BreaksKnowledgeSoundness extractor outcome] ≤
      knowledgeSoundnessBoundVcv Q

end

end LeanPcs
