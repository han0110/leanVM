module

public import Spec.Schemes.LeanPcsVerifier
public import Security.Probability

/-!
# leanPCS: knowledge soundness

The end statement on the leanPCS verifier (`leanPcsVerifier π`, `Spec/Schemes/LeanPcsVerifier.lean`)
in the random-permutation model (`Probability.lean`), `LeanPcs.KnowledgeSoundness`, for one opening
of one commitment, proved by `LeanPcs.knowledgeSoundness`. It depends on no honest prover: the
honest prover (`Spec/Schemes/LeanPcsProver.lean`) enters only completeness
(`LeanPcsCompleteness.lean`) and zero knowledge (`LeanPcsZeroKnowledge.lean`).

The adversary chooses the shape (`Shape`): the number of variables `n` and the rate exponent
`logInvRate`. In knowledge soundness the verifier and the extractor use a rate exponent fixed before
the adversary runs. The verifier is written over a permutation `π` in any monad. In the model `π` is
`Rpm.queryPermutation`. With Keccak-f[1600] in `Id` it specifies the protocol. It is not proved
equal to an implementation.
-/

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

/-! ### The experiment -/

/-- **A knowledge-soundness adversary** in two stages over one `π`. `commit` gives a shape, a
commitment and a state. `open` reads the shape and the state and gives a claim on `2^n` words and
a proof. -/
structure KnowledgeSoundnessAdversary where
  /-- The private state that `commit` passes to `open`. -/
  State : Type
  commit : Rpm.Comp ((Shape × Commitment) × State)
  «open» : (shape : Shape) → State → Rpm.Comp (PcsClaim shape.n × Proof)

/-- **The adversary makes at most `Q` calls of `π` and `π⁻¹`** over its two stages together, on
every path (its coins free). -/
def KnowledgeSoundnessAdversary.QueriesAtMost (adversary : KnowledgeSoundnessAdversary)
    (Q : Nat) : Prop :=
  (do
      let ((shape, _), state) ← adversary.commit
      discard (adversary.open shape state)).QueryCostAtMost Rpm.permutationCallCost Q

/-- **The commit stage**: the adversary's `commit`, then, for `16 ≤ n ≤ 32`, the verifier's first
challenge, the two out-of-domain points of `n` and the root (`oodPointsWith`), and none for
another `n`. The log starts empty and records each query and its answer in order
(`Rpm.recordQuery`). -/
def recordedCommitStage (adversary : KnowledgeSoundnessAdversary) :
    Rpm.Comp ((((Shape × Commitment) × adversary.State) × Option (List E × List E)) × Rpm.Log) :=
  ((do
      let ((shape, commitment), state) ← adversary.commit
      let oodPoints ← if minVariables ≤ shape.n ∧ shape.n ≤ maxVariables then
          some <$> oodPointsWith Rpm.queryPermutation shape commitment.root
        else pure none
      return (((shape, commitment), state), oodPoints)).interp Rpm.recordQuery).run []

structure ExperimentOutcome where
  shape : Shape
  commitment : Commitment
  /-- The two out-of-domain points of `n` and the root, none if `n` is not in `16` to `32`,
  where the verifier rejects. -/
  oodPoints : Option (List E × List E)
  claim : PcsClaim shape.n
  /-- Whether the verifier accepted the proof. -/
  accepted : Bool
  /-- The queries of the commit stage and their answers, in order (`Rpm.Log`). -/
  transcript : Rpm.Log

/-- **The knowledge-soundness experiment** at the rate exponent `logInvRate`: the commit stage
(`recordedCommitStage`), then the adversary's `open` and the verifier at `logInvRate` on the bytes
of the claim on the commitment, over `π` (`Rpm.queryPermutation`). The outcome holds the
adversary's shape with its rate exponent set to `logInvRate`, and the extractor reads this shape.
`KnowledgeSoundness` runs it against the lazily sampled permutation (`Rpm.run`). -/
def knowledgeSoundnessExperiment (logInvRate : Nat) (adversary : KnowledgeSoundnessAdversary) :
    Rpm.Comp ExperimentOutcome := do
  let ((((shape, commitment), state), oodPoints), transcript) ← recordedCommitStage adversary
  let (claim, proof) ← adversary.open shape state
  let accepted ←
    leanPcsVerifier Rpm.queryPermutation logInvRate (claimBytes shape commitment claim) proof
  return ⟨{ shape with logInvRate := logInvRate }, commitment, oodPoints, claim, accepted,
    transcript⟩

/-! ### The extractor -/

/-- **A commit-time extractor**: from the shape, the commitment and the log of the commit stage,
`2^n` words, or none. The log (`Rpm.Log`) holds the adversary's coins and calls of `π` and `π⁻¹`
and the calls of `π` that give the two out-of-domain points, with their answers. It gets no
argument of the opening stage and no answer of a later query: the claim and the proof are outputs
of `open`. It neither queries `π` nor runs the adversary again. Its cost is not bounded. -/
abbrev CommitTimeExtractor : Type :=
  (shape : Shape) → Commitment → Rpm.Log → Option (Vector K (2 ^ shape.n))

/-! ### Knowledge soundness -/

/-- **The adversary breaks soundness** for the extractor `extractor`: the verifier accepts its claim
and proof, and the words that `extractor` extracts from the commit stage are not words of which the
claim holds and whose multilinear extension `f` has the values `oodValues` of the commitment at
its out-of-domain points (no words, `none`, is a break). -/
def BreaksKnowledgeSoundness (extractor : CommitTimeExtractor) (outcome : ExperimentOutcome) :
    Prop :=
  outcome.accepted ∧ ¬ ∃ words : Vector K (2 ^ outcome.shape.n),
    extractor outcome.shape outcome.commitment outcome.transcript = some words ∧
      outcome.claim.Holds words ∧ ∃ oodPoints, outcome.oodPoints = some oodPoints ∧
        multilinearEval (words.toList.map ofK) oodPoints.1 = outcome.commitment.oodValues.1 ∧
        multilinearEval (words.toList.map ofK) oodPoints.2 = outcome.commitment.oodValues.2

/-- **The knowledge-soundness bound** for `Q` queries to `π` and `π⁻¹`,
`(Q + 2^14) / 2^128 + 5 (Q + 2^14)² / 2^256`. `Q + 2^14` bounds the adversary's calls and the
calls of the verifier and of the out-of-domain sampling of the commit stage. The round-by-round
error is at most `2^-128` for each verifier message, with the query grinds. The first message is
the pair of out-of-domain points, a challenge from `n` and the root, and the values `oodValues` at
them are the prover's, in its commitment. `5 (Q + 2^14)² / 2^256` bounds the error of building
Keccak-256 and the sponge from one permutation. Its argument follows the root at byte offset `2` of
the claim's bytes and at byte offset `13` of the hash input of an out-of-domain coordinate. The
bound is below `2^-113` at `Q = 0` and below `1` for every `Q ≤ 2^126`. -/
def knowledgeSoundnessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 14) / 2 ^ 128 + 5 * ((Q : Rat) + 2 ^ 14) ^ 2 / 2 ^ 256

/-- **Knowledge soundness in the random-permutation model**, for the extractor `extractor`: for
every rate exponent `logInvRate` of the verifier, an adversary of at most `Q` calls of `π` and
`π⁻¹` over its two stages (`QueriesAtMost`, its coins free) breaks soundness, against the lazily
sampled permutation, with probability at most `knowledgeSoundnessBound Q`. The rate exponent is an
argument of the verifier. It is not in the bytes of the claim or in the seed, so it is fixed before
the adversary runs. Except on this bounded event, acceptance implies that the claim and the two
values of the commitment hold of the `2^n` extracted words. -/
def KnowledgeSoundness (extractor : CommitTimeExtractor) : Prop :=
  ∀ (logInvRate : Nat) (adversary : KnowledgeSoundnessAdversary) (Q : Nat),
      adversary.QueriesAtMost Q →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment logInvRate adversary))
        (BreaksKnowledgeSoundness extractor) ≤
      knowledgeSoundnessBound Q

end LeanPcs

end
