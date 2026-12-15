module

public import Security.LeanPcsSoundness
public import Spec.Schemes.LeanPcsProver

/-!
# leanPCS: completeness

leanPCS's completeness in the random-permutation model (`Probability.lean`), `LeanPcs.Completeness`,
for one opening of one commitment by its honest prover (`LeanPcs.Prover.commit` and
`LeanPcs.Prover.prove`, `Spec/Schemes/LeanPcsProver.lean`), proved by `LeanPcs.completeness`. An
adversary querying `π` and `π⁻¹` chooses the shape, the words and the point. Completeness counts a
rejection only for a valid choice. The soundness side is `LeanPcsSoundness.lean`.

The honest prover's coins are drawn in the model (`Rpm.Coins.toComp`): each word of `K` uniformly,
and an element of `E` as three words, lowest limb first (`Prover.sampleCommitRandomness`,
`Prover.sampleProveRandomness`). The prover is written over a permutation `π` in any monad. In the
model `π` is `Rpm.queryPermutation`. With Keccak-f[1600] in `Id` it specifies the protocol. It is
not proved equal to an implementation, which need not bound its nonce search or replay its proof.
The honest prover gives `none` where it fails: for a shape that is not valid, when a grind finds no
nonce, when every pad weight `β` of a code switch is zero, and when the replay of its proof rejects.
`honestOpen` tries at most `2^25` nonces per grind.
-/

@[expose] public section

namespace Rpm

/-! ### The coins of the honest prover -/

/-- **Coins as a computation of the model**: each coin asked of the model. -/
def Coins.toComp {α : Type} (c : Coins α) : Comp α :=
  c.interp fun n ↦ (Free.ask (Query.coin n) : Comp (Fin (n + 1)))

end Rpm

namespace LeanPcs.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

/-- A uniform word of `K`, from one coin with `2^64` answers. -/
def uniformWord : Rpm.Coins K := (fun i ↦ K.ofBits i.val) <$> Rpm.coin (2 ^ 64 - 1)

/-- `count` draws, in order. -/
def draws {A : Type} (count : Nat) (draw : Rpm.Coins A) : Rpm.Coins (List A) :=
  (List.replicate count draw).mapM id

/-- A uniform element `c_0 + c_1 y + c_2 y²` of `E`, its three words drawn in order. -/
def uniformElement : Rpm.Coins E := do
  let c0 ← uniformWord
  let c1 ← uniformWord
  let c2 ← uniformWord
  return E.ofLimbs c0 c1 c2

/-- **The sampling order of the seeds and the mask coefficients** of a level: for each seed index
from `0` to `ω_i`, one cell for each lane in increasing lane order, then `σ_0, ..., σ_(ℓ_i)`. The
result groups the seed cells by lane. -/
def sampleLaneRandomness {A : Type} (level : Level) (draw : Rpm.Coins A) :
    Rpm.Coins (LaneRandomness A) := do
  let cells ← draws level.seedLen (draws (2 ^ level.fold) draw)
  let sigma ← draws (level.fold + 1) (draws level.maskLen draw)
  let seeds := (List.range (2 ^ level.fold)).map fun u ↦ cells.filterMap (·[u]?)
  return ⟨seeds, sigma⟩

/-- **The coins of `commit`**, all in `K`: the seeds and the mask coefficients of level `0`. With no
first level the two lists are empty. -/
def sampleCommitRandomness (shape : Shape) : Rpm.Coins (LaneRandomness K) :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => sampleLaneRandomness first uniformWord
  | _ => pure ⟨[], []⟩

/-- **The coins of `prove`**: those of each code switch in order, as `SwitchRandomness` lists
them: the `level.padLen` elements of the pad, the seeds and the mask coefficients of the next
level, and the `next.laneLen` elements of `g` if the next level is the last. With no code switch
the result is empty. -/
def sampleProveRandomness (shape : Shape) : Rpm.Coins (List SwitchRandomness) :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  (levels.zip levels.tail).zipIdx.mapM fun ((level, next), i) ↦ do
    let pad ← draws level.padLen uniformElement
    let nextRandomness ← sampleLaneRandomness next uniformElement
    let baseCaseMask ← if i + 2 = levels.length then draws next.laneLen uniformElement
      else pure []
    return ⟨pad, nextRandomness, baseCaseMask⟩

end LeanPcs.Prover

namespace LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

/-! ### Completeness -/

structure CompletenessChoice where
  shape : Shape
  words : Vector K (2 ^ shape.n)

/-- **A choice in scope**: its shape is valid. -/
def CompletenessChoice.Valid (choice : CompletenessChoice) : Prop := choice.shape.Valid

/-- The claim at `point` that holds of the words. -/
def CompletenessChoice.claimAt (choice : CompletenessChoice) (point : Vector E choice.shape.n) :
    PcsClaim choice.shape.n :=
  ⟨point, multilinearEval (choice.words.toList.map ofK) point.toList⟩

/-- **A completeness adversary** in two stages over one `π`. `chooseWords` gives a shape, `2^n`
words and a state. `choosePoint` reads them and the commitment, or none, and gives a point. -/
structure CompletenessAdversary where
  /-- The private state that `chooseWords` passes to `choosePoint`. -/
  State : Type
  chooseWords : Rpm.Comp (CompletenessChoice × State)
  choosePoint : (choice : CompletenessChoice) → State → Option Commitment →
    Rpm.Comp (Vector E choice.shape.n)

/-- **The adversary makes at most `Q` calls of `π` and `π⁻¹`** over its two stages together, on
every path and for each commitment it gets (its coins free). -/
def CompletenessAdversary.QueriesAtMost (adversary : CompletenessAdversary) (Q : Nat) : Prop :=
  ∀ commitment, (do
      let (choice, state) ← adversary.chooseWords
      discard (adversary.choosePoint choice state commitment)).QueryCostAtMost
        Rpm.permutationCallCost Q

/-- **The honest commitment to the words** over `π`, `Prover.commit` with its coins from the model
(`Prover.sampleCommitRandomness`). -/
def honestCommit (choice : CompletenessChoice) :
    Rpm.Comp (Option (Prover.Committed choice.shape)) := do
  let randomness ← (Prover.sampleCommitRandomness choice.shape).toComp
  Prover.commit Rpm.queryPermutation choice.shape choice.words randomness

/-- **The honest opening at a point** over `π`, `Prover.prove` with fresh coins from the model
(`Prover.sampleProveRandomness`), trying at most `2^25` nonces per grind, none without a
commitment. -/
def honestOpen {shape : Shape} (committed : Option (Prover.Committed shape))
    (point : Vector E shape.n) : Rpm.Comp (Option Proof) :=
  match committed with
  | none => pure none
  | some committed => do
    let coins ← (Prover.sampleProveRandomness shape).toComp
    Prover.prove Rpm.queryPermutation committed point coins (2 ^ 25)

def proveAndVerify {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (shape : Shape) (commitment : Option Commitment) (claim : PcsClaim shape.n)
    (prover : m (Option Proof)) : m Bool := do
  match commitment, ← prover with
  | some commitment, some proof =>
    leanPcsVerifier π shape.logInvRate (claimBytes shape commitment claim) proof
  | _, _ => pure false

/-- **The completeness experiment in the random-permutation model**: the adversary's shape and
words, their honest commitment (`honestCommit`), the adversary's point and the honest opening there
(`honestOpen`), all over the same `π` (`Rpm.queryPermutation`). The outcome is the choice and a bit
that is true exactly when a commitment and a proof are made and the verifier accepts the proof on
the bytes of the claim (`proveAndVerify`). -/
def completenessExperiment (adversary : CompletenessAdversary) :
    Rpm.Comp (CompletenessChoice × Bool) := do
  let (choice, state) ← adversary.chooseWords
  let committed ← honestCommit choice
  let commitment := committed.map (·.commitment)
  let point ← adversary.choosePoint choice state commitment
  let accepted ← proveAndVerify Rpm.queryPermutation choice.shape commitment
    (choice.claimAt point) (honestOpen committed point)
  return (choice, accepted)

/-- **The completeness bound** for `Q` queries to `π` and `π⁻¹`,
`(Q + 2^34) / 2^320 + (Q + 2^34) / 2^191 + (Q + 2^34)² / 2^508`. `Q + 2^34` bounds the calls of the
adversary, the honest prover and the verifier. The first two terms bound the probabilities that a
search of `2^25` nonces finds none and that every pad weight `β` of a code switch is zero, as a pad
can have one cell. The last term bounds the error of building Keccak-256 and the sponge from one
permutation. The bound is below `2^-156` at `Q = 0` and below `1` for every `Q ≤ 2^190`. -/
def completenessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 34) / 2 ^ 320 + ((Q : Rat) + 2 ^ 34) / 2 ^ 191 +
    ((Q : Rat) + 2 ^ 34) ^ 2 / 2 ^ 508

/-- **Completeness in the random-permutation model**: an adversary of at most `Q`
calls of `π` and `π⁻¹` (`QueriesAtMost`, its coins free) chooses a shape and `2^n` words, then a
point after it sees the commitment. Against the lazily sampled permutation and with the honest
prover's coins, the probability that the choice is in scope (`CompletenessChoice.Valid`) and that
no proof is made or the verifier rejects it is at most `completenessBound Q`. Each grind tests at
most `2^25` nonces for the `17` zero bits of `Whir.queryGrindingBits`. -/
def Completeness : Prop :=
  ∀ (adversary : CompletenessAdversary) (Q : Nat), adversary.QueriesAtMost Q →
    Rpm.Pr (Rpm.run (completenessExperiment adversary))
        (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤
      completenessBound Q

end LeanPcs

end
