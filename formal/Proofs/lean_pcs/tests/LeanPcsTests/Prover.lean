import LeanPcs.Fast.Prover
import Security.LeanPcsCompleteness
import LeanVMTests.Runs

/-!
# Tests: the honest prover of leanPCS against its verifier

`lean-pcs-diff` checks the prover and the verifier against the Rust's bytes. These tests check them
against their formulas. The parts, in order:

* The code of a lane on its domain: the NTT form (`encode`, compiled as `encode.fast`) is the lane
  polynomial at each point of two small levels.
* The bounds that `ladder` states hold on each of the 68 valid shapes.
* The out-of-domain weight of the carried cells (`carriedOodWeight`) is `λ eq(oodPoint, 2^d + k)` at
  each code switch of each valid shape.
* The two weights of the queries (`inducedWeight`, `inducedAuxWeight`) are the plain sums of their
  docstrings, the first from the coefficients `0`, `1` and `seedMaskLen`, the second at a level
  where an aux cell of the next level holds seed or mask cells and aux cells, and another aux
  cells and pad cells.
* The mask of a lane: `laneMask` at fold `4` on five lanes is the sum of its mask class.
* The runs on `2^16` words, compiled (`lake exe test-runs`): the claim's value is the level-0 claim
  on the lanes, and the honest commitment and proof at the rate exponent `1` are accepted on the
  claim and on its bytes. Mutations rejected: a proof byte and the value.
-/

namespace LeanPcsTests.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs LeanPcs.Prover

/-- A pseudo-random step. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A pseudo-random element of `E`. -/
def el (n : Nat) : E :=
  E.ofLimbs (K.ofBits (n * 2654435761 + 1)) (K.ofBits (n * 40503 + 5)) (K.ofBits (n * 97 + 11))

/-- The coins on a pseudo-random stream from `seed`. -/
def onSeed {α : Type} (coins : Rpm.Coins α) (seed : UInt64) : α :=
  let answer (q : Nat) : StateM UInt64 (Fin (q + 1)) := do
    let s := next (← get)
    set s
    return ⟨(s ^^^ (s >>> 29)).toNat % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  ((Rpm.Free.interp answer coins).run seed).1

/-! ## The code of a lane -/

/-- A level of `2^3` main cells, `3` seed cells, `2` mask cells and an aux cell, at the rate
`2^-2`. -/
def smallLevel : Level := ⟨1, 2, 2, 3, 2, 1, 0⟩

/-- A last level of `2^2` main cells, `7` seed cells, `2` mask cells and `3` aux cells. -/
def lastLevel : Level := ⟨1, 3, 6, 2, 2, 3, 0⟩

/-- A pseudo-random lane of a level. -/
def laneOf (level : Level) : List E := (List.range level.laneLen).map fun c ↦ el (7 * c + 3)

/-- `X_j = Π_(b ∈ bits j) What_b`, from the values `what = What_b(x)`. -/
def novelAt (j : Nat) (what : List K) : K :=
  (what.zipIdx.filter fun (_, b) ↦ j.testBit b).foldl (fun product (value, _) ↦ product * value) 1

/-- The code of the lane is its polynomial `Σ_j coefficients[j] X_j` at each domain point. -/
def codeIsFormula (level : Level) : Bool :=
  (encode level (laneOf level)).toList ==
    (List.range (2 ^ level.logDomain)).map fun x ↦
      sumE ((toCoefficientOrder level (laneOf level)).zipIdx.map fun (c, j) ↦
        c * ofK (novelAt j (subspaceAtLeaf level x)))

/-! ## The ladder -/

/-- The 68 valid shapes. -/
def validShapes : List Shape :=
  (List.range 4).flatMap fun rate ↦ (List.range 17).map fun t ↦ ⟨16 + t, rate + 1⟩

/-- The bounds that `ladder` states: at least three levels, `logDomain ≤ 64` and
`laneLen < 2^logDomain` at each level, and before the last level `seedMaskLen < 2^d` and
`seedMaskAuxLen + padLen = a_(i+1) 2^(ℓ_(i+1)) ≤ 2^d`. -/
def ladderBounds (shape : Shape) : Bool :=
  match ladder shape.n shape.logInvRate with
  | some levels =>
    3 ≤ levels.length &&
      levels.all (fun level ↦ level.logDomain ≤ 64 && level.laneLen < 2 ^ level.logDomain) &&
      (levels.zip levels.tail).all fun (level, next) ↦
        level.seedMaskLen < 2 ^ level.mainVars &&
          level.seedMaskAuxLen + level.padLen == next.auxLen * 2 ^ next.fold &&
          level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars
  | none => false

/-- `carriedOodWeight` at each code switch of `shape` is `λ eq(oodPoint, 2^d + k)` for each carried
cell `k` before the pad. -/
def carriedOodWeightIsEq (shape : Shape) : Bool :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  (levels.dropLast).all fun level ↦
    let oodPoint := (List.range level.logLaneLen).map fun b ↦ el (90 + b)
    carriedOodWeight level oodPoint (el 89) == (List.range level.seedMaskAuxLen).map fun k ↦
      el 89 * eqEval oodPoint (selectorPoint (2 ^ level.mainVars + k) level.logLaneLen)

/-! ## The weights of the queries -/

/-- A level of `2^6` main cells, `5` seed cells, `2` mask cells, `3` aux cells and a pad of `2`
cells, before a level of `2^2` lanes: its carried cells are the aux cells `0` to `2` of the next
level, `4` cells each. Aux cell `1` holds seed or mask cells and aux cells, aux cell `2` aux cells
and pad cells. -/
def switchLevel : Level := ⟨2, 2, 4, 6, 2, 3, 2⟩

/-- Queries of `switchLevel`. -/
def switchQueries : List Nat := [3, 77, 200, 255]

/-- Weights of the queries. -/
def switchWeights : List E := (List.range 4).map fun q ↦ el (40 + q)

/-- `inducedWeight` from the coefficient `start` is
`Σ_q w_q Σ_e eq(point, e) X_(start + e)(K(x_q))`. -/
def inducedWeightIsSum (start : Nat) : Bool :=
  let level := switchLevel
  let point := (List.range level.mainVars).map fun b ↦ el (60 + b)
  let whats := switchQueries.map (subspaceAtLeaf level)
  inducedWeight start whats switchWeights point ==
    sumE (List.zipWith (fun weight what ↦ weight * sumE ((eqKernel point).zipIdx.map fun (eq, e) ↦
      eq * ofK (novelAt (start + e) what))) switchWeights whats)

/-- Entry `e` of `inducedAuxWeight` is `Σ_q w_q Σ_u eq(α, u) X_j(K(x_q))`, `k = e 2^ℓ + u`, over
the carried cells `k` with a coefficient `j`: `k` for a seed or mask cell, `2^d + k` for an aux
cell. -/
def inducedAuxWeightIsSum : Bool :=
  let level := switchLevel
  let alphas := [el 70, el 71]
  let whats := switchQueries.map (subspaceAtLeaf level)
  let coefficient := fun k ↦ if k < level.seedMaskLen then some k
    else if k < level.seedMaskAuxLen then some (2 ^ level.mainVars + k) else none
  let plain := (List.range 3).map fun e ↦
    sumE (List.zipWith (fun weight what ↦ weight * sumE ((eqKernel alphas).zipIdx.map fun (eq, u) ↦
      match coefficient (e * 4 + u) with
      | some j => eq * ofK (novelAt j what)
      | none => 0)) switchWeights whats)
  inducedAuxWeight level whats switchWeights alphas (eqKernel alphas) == plain

/-! ## The mask of a lane

At fold `4` with `σ_j = [2^j, 2^(j+5)]`, the mask of lane `u` is `σ_4` plus `σ_j` for each `j < 4`
whose bits `j` to `3` of `u` are all one (ZOOK Definition 6.1): `σ_4` for lane `0`, `σ_4 + σ_3` for
lane `8`, `σ_4 + σ_2 + σ_3` for lane `12`, `σ_4 + σ_1 + σ_2 + σ_3` for lane `14` and the sum of
all five for lane `15`. -/

/-- The masks `σ_j = [2^j, 2^(j+5)]` for `j ≤ 4`. -/
def sigmaBits : List (List Nat) := (List.range 5).map fun j ↦ [2 ^ j, 2 ^ (j + 5)]

#guard [0, 8, 12, 14, 15].map (laneMask 4 · sigmaBits) ==
  [[16, 512], [24, 768], [28, 896], [30, 960], [31, 992]]

/-! ## The runs on `2^16` words -/

/-- The pseudo-random words of a shape. -/
def wordsOf (shape : Shape) : Vector K (2 ^ shape.n) :=
  Vector.ofFn fun i ↦ K.ofBits (next i.val.toUInt64).toNat

/-- The point of the claim. -/
def pointOf (n : Nat) : Vector E n := Vector.ofFn fun j ↦ el (500 + j.val)

/-- The honest commitment to `wordsOf shape` and the honest proof of its claim at `pointOf`. -/
def honest (shape : Shape) : Option (Committed shape × Proof) := do
  let r := onSeed (sampleCommitRandomness shape) 7
  let s ← Id.run (commit (M := Id) keccakF1600 shape (wordsOf shape) r)
  let coins := onSeed (sampleProveRandomness shape) 8
  let proof ← Id.run
    (Prover.prove (M := Id) keccakF1600 s (pointOf shape.n) coins (2 ^ 64))
  return (s, proof)

/-- The verdict on a claim and a proof. -/
def verifies (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) (proof : Proof) :
    Bool :=
  Id.run (LeanPcs.verifyWith (M := Id) keccakF1600 shape commitment claim proof)

/-- The honest proof is accepted, on the claim and on its bytes. -/
def accepted (shape : Shape) : Bool :=
  match honest shape with
  | some (s, proof) =>
    let claim := s.claimAt (pointOf shape.n)
    verifies shape s.commitment claim proof &&
      Id.run (verifyBytesWith (M := Id) keccakF1600 shape.logInvRate
        (claimBytes shape s.commitment claim) proof)
  | none => false

/-- The verdict on the honest commitment and claim with `change` applied to the honest proof. -/
def withProof (shape : Shape) (change : Proof → Proof) : Bool :=
  match honest shape with
  | some (s, proof) => verifies shape s.commitment (s.claimAt (pointOf shape.n)) (change proof)
  | none => true

/-- The claim's value is `Σ_u ⟨W_u, lane_u⟩` over the lanes of level `0`, with the weights of the
claim alone (`inputWeights`). -/
def claimOnLanes (shape : Shape) : Bool :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) =>
    let r := onSeed (sampleCommitRandomness shape) 7
    let lanes := (levelLanes first (wordsOf shape).toArray r).map (·.map ofK)
    let main := 2 ^ first.mainVars
    let value := multilinearEval ((wordsOf shape).toList.map ofK) (pointOf shape.n).toList
    let weights := inputWeights first [((pointOf shape.n).toList, value)] (el 1)
    let sum := sumE ((weights.zip lanes).map fun (w, lane) ↦ dot (w.take main) (lane.take main))
    sum == value
  | _ => false

/-- The honest proof is rejected on the claim with its value plus one. -/
def wrongValueRejected (shape : Shape) : Bool :=
  match honest shape with
  | some (s, proof) =>
    let claim := s.claimAt (pointOf shape.n)
    !verifies shape s.commitment { claim with value := claim.value + 1 } proof
  | none => false

/-- `2^16` words at the rate exponent `1`. -/
def shape16 : Shape := ⟨16, 1⟩

test_runs runs := [
  ("the code of a lane is its polynomial at each point, at two small levels",
    fun _ ↦ [smallLevel, lastLevel].all codeIsFormula),
  ("the bounds of the ladder hold on the 68 valid shapes", fun _ ↦
    validShapes.length == 68 && validShapes.all ladderBounds),
  ("the out-of-domain weight of the carried cells is λ eq(oodPoint, 2^d + k)", fun _ ↦
    validShapes.all carriedOodWeightIsEq),
  ("the query weight on the main cells is its plain sum", fun _ ↦
    [0, 1, switchLevel.seedMaskLen].all inducedWeightIsSum),
  ("the query weight on the aux cells is its plain sum", fun _ ↦ inducedAuxWeightIsSum),
  ("the claim's value is the level-0 claim on the lanes", fun _ ↦ claimOnLanes shape16),
  ("the honest proof at 2^16 words, rate exponent 1, is accepted", fun _ ↦ accepted shape16),
  ("a flipped proof byte is rejected", fun _ ↦
    !withProof shape16 fun proof ↦ proof.modify 100 (· ^^^ 1)),
  ("a wrong value is rejected", fun _ ↦ wrongValueRejected shape16)]

end LeanPcsTests.Prover
