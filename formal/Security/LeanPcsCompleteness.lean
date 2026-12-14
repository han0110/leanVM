module

public import Security.Probability
public import Spec.Schemes.LeanPcsProver

/-!
# leanPCS: completeness

The coins of leanPCS's honest prover (`LeanPcs.Prover.commit` and `LeanPcs.Prover.prove`,
`Spec/Schemes/LeanPcsProver.lean`) in the random-permutation model (`Probability.lean`), as its
completeness draws them.

The honest prover's coins are drawn in the model (`Rpm.Coins.toComp`): each word of `K` uniformly,
and an element of `E` as three words, lowest limb first (`Prover.sampleCommitRandomness`,
`Prover.sampleProveRandomness`).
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

end
