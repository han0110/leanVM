module

public import Spec.Schemes.LeanPcsProver

/-!
# The whole-vector verifier of leanPCS

The verifier of ZOOK Construction 11.1 that keeps the whole weight of each lane as a vector
(`Claim`) and moves it forward with direct sums, ZOOK eq. (12). The proofs of soundness, zero
knowledge and completeness are on this verifier. The verifier of the statement
(`Spec/Schemes/LeanPcsVerifier.lean`) reads the same transcript and holds the weight on the main
cells as glued claims. The theorems of `LeanPcs/Model/VerifierEq.lean` show that the two accept the
same proofs.

The definitions of the statement that the two verifiers share (`Level`, `levelsFrom`, `PcsProgram`,
`run`, `maskWeight`, `oodPointsWith`, `claimSeedWith`, the claim's bytes) are used as they are.

A lane holds `[f | r | s | v]`. Its polynomial takes the coefficients in ZOOK's order
`[r | s | f | v]` (`position`), and its code is this polynomial on the domain `K(v)`, `v < 2^m`.
-/

@[expose] public section

namespace LeanPcs.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The levels -/

/-- The levels of `2^n` words at the rate exponent `logInvRate` with `queries[i]` queries at
level `i`. -/
def levelsWithQueries (n logInvRate : Nat) (queries : List Nat) : List Level :=
  levelsFrom 0 n 0 (ladderShape n logInvRate) queries

/-- **The levels of `2^n` words** at the rate exponent `logInvRate`, with the tabulated query
counts. The table covers `16 ≤ n ≤ 32` and `1 ≤ logInvRate ≤ 4`. Outside this window there is no
level. -/
def zkLevels (n logInvRate : Nat) : List Level :=
  if minVariables ≤ n ∧ 1 ≤ logInvRate then
    levelsWithQueries n logInvRate
      ((queryTable.getD (logInvRate - 1) []).getD (n - minVariables) [])
  else []

/-! ## The lane layout and the lane polynomial -/

/-- **The coefficient of cell `c`** of a lane in its polynomial, in ZOOK's order `[r | s | f | v]`:
main cell `c < M` at `t + 1 + p + c`, seed and mask cell `M + j` at `j`, aux cells unchanged. -/
def position (level : Level) (c : Nat) : Nat :=
  if c < 2 ^ level.mainVars then level.seedMaskLen + c
  else if c < 2 ^ level.mainVars + level.seedMaskLen then c - 2 ^ level.mainVars
  else c

/-- `What_b(x_v) = V̂_b(x_v)` for `b ≤ m`, the normalized subspace polynomials at the domain
point `x_v = K(v)` of leaf `v` (leanVM Annex D, `lem:subspace`). -/
def whatAt (level : Level) (v : Nat) : List K :=
  subspaceAt level.logDomain (K.ofBits v)

/-- **The novel basis polynomial** `X_j(x) = Π_(b ∈ bits j) What_b(x)` (leanVM Annex D,
`lem:subspace`), at the point with the values `what = What_b(x)`. -/
def novel (j : Nat) (what : List K) : K :=
  (what.zipIdx.filter fun (_, b) ↦ j.testBit b).foldl (fun product (value, _) ↦ product * value) 1

/-- **The lane polynomial** `P(x) = Σ_c lane[c] X_(position c)(x)` of a lane `[f | r | s | v]`
(leanVM `def:enc`, in ZOOK's lane layout), at the point with the values `what = What_b(x)`. -/
def lanePoly (level : Level) (lane : List E) (what : List K) : E :=
  sumE (lane.zipIdx.map fun (cell, c) ↦ cell * ofK (novel (position level c) what))

/-! ## The weights -/

/-- `eq(z, e)`, the bits of `e` lowest first. -/
def eqAt (z : List E) (e : Nat) : E := eqEval z (selectorPoint e z.length)

/-- The claim `μ = Σ_u ⟨W_u, lane_u⟩` that a level opens, ZOOK's `μ_i = ⟨c_i, f_i⟩ + ⟨d_i, v_i⟩`
(eq. (11)): its value and the weight `W_u` of each lane `u` on its cells `[f | r | s | v]`, zero
on the seed and mask cells. -/
structure Claim where
  value : E
  weights : List (List E)

/-- **The lane weights of a level** from the weight of its message: main cell `c` of lane `u`
weighs `message[c 2^k + u]` and aux cell `e` weighs `message[(M + e) 2^k + u]`
(`Level.messageIndex`), the seed and mask cells zero. -/
def laneWeights (level : Level) (message : List E) : List (List E) :=
  let message := message.toArray
  (List.range (2 ^ level.fold)).map fun u ↦
    let cell := fun c ↦ message.getD (level.messageIndex u c) 0
    (List.range (2 ^ level.mainVars)).map cell ++ List.replicate level.seedMaskLen 0 ++
      (List.range level.auxLen).map fun e ↦ cell (2 ^ level.mainVars + e)

/-- **The claim of level `0`** at its batching challenge `ε`: the batch of the claims
`(point, value)` by the powers of `ε`, with the weight `Σ_j ε^j eq(point_j, i)` on word `i`. -/
def inputClaim (level : Level) (claims : List (List E × E)) (epsilon : E) : Claim :=
  let epsilons := powers epsilon claims.length
  let words := 2 ^ (level.fold + level.mainVars)
  let wordWeights := Prover.linearCombination epsilons (claims.map (eqKernel ·.1)) words
  ⟨dot epsilons (claims.map (·.2)), laneWeights level wordWeights⟩

/-- **The weight after the lane sumcheck** of a level, ZOOK eq. (12), on the folded lane
`[f̄ | r̄ | s̄ | v̄]`: `w' = ε Σ_u eq(γ, u) W_u + sl_U(γ, m)`, the mask weight on the mask cells. -/
def foldedWeight (level : Level) (claim : Claim) (epsilon : E) (gammas : List E) : List E :=
  let masks := List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
    maskWeight level.maskLen (sumE gammas) ++ List.replicate level.auxLen 0
  List.zipWith (fun w s ↦ epsilon * w + s)
    (Prover.linearCombination (eqKernel gammas) claim.weights level.laneLen) masks

/-- **The weight of the next message** after the code switch of a level, ZOOK Construction 11.1
step 4. The message is the folded lane `[f̄ | r̄ | s̄ | v̄]`, then the pad `r_ood`. Cell `e` of the
folded lane weighs `w'[e] + λ eq(z, e) + Σ_q λ^(q+2) X_(position e)(x_q)`, and pad cell `j`
weighs `λ β_j`. -/
def messageWeight (level : Level) (weight z betas : List E) (lam : E) (queries : List Nat) :
    List E :=
  let lambdas := powersFrom (lam * lam) lam queries.length
  let whats := queries.map (whatAt level)
  let queryWeight := fun e ↦
    sumE (List.zipWith (fun l what ↦ l * ofK (novel (position level e) what)) lambdas whats)
  (weight.zipIdx.map fun (w, e) ↦ w + lam * eqAt z e + queryWeight e) ++ betas.map (lam * ·)

/-! ## The steps of a level -/

/-- The output of the lane sumcheck of a level: the challenges `γ`, the claim `μ'` and its weight
`w'` on the folded lane (`foldedWeight`). -/
structure Folded where
  gammas : List E
  value : E
  weight : List E

/-- **Steps 1 to 3** of ZOOK Construction 11.1 at a level whose claim at its batching challenge
`ε` is `claimOf ε`. The verifier reads `μ̃`, samples `ε`, and runs `k` sumcheck rounds of degree
two on `μ̃ + ε μ`, lowest lane bit first. -/
def rounds (level : Level) (claimOf : E → Claim) : PcsProgram Folded := do
  let maskSum ← VerifierProgram.readScalar
  let epsilon ← VerifierProgram.sampleChallenge
  let claim := claimOf epsilon
  let (gammas, value) ← sumcheck (maskSum + epsilon * claim.value) 3
    (List.replicate level.fold none)
  return ⟨gammas, value, foldedWeight level claim epsilon gammas⟩

/-- The lanes of an opened leaf, ZOOK's column `f(x)`: one word of `K` a lane at level `0`, one
element of `E`, three words, a lane after. -/
def leafLanes (index : Nat) (leaf : List K) : List E :=
  if index = 0 then leaf.map ofK else extRow leaf

/-- **Step 4** of ZOOK Construction 11.1, the code switch from `level`, commitment `index`, to
`next`. The next claim is `μ_(i+1) = μ' + λ y + Σ_q λ^(q+2) f̄(x_q)`, with the weight
`messageWeight` cut into the lanes of `next` (`laneWeights`). It returns the claim and `β`. -/
def codeSwitch (index : Nat) (level next : Level) (folded : Folded) :
    PcsProgram (Claim × List E) := do
  VerifierProgram.readCommitment next.logDomain (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)
  let z ← VerifierProgram.sampleChallenges level.logLaneLen
  let betas ← VerifierProgram.sampleChallenges level.padLen
  let oodValue ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries level.logDomain level.queries
  let lam ← VerifierProgram.sampleChallenge
  let leaves ← VerifierProgram.queryOpenings index queries
  let folds := leaves.map fun leaf ↦ dot (eqKernel folded.gammas) (leafLanes index leaf)
  let value := folded.value + lam * oodValue + dot (powersFrom (lam * lam) lam queries.length) folds
  let message := messageWeight level folded.weight z betas lam queries
  return (⟨value, laneWeights next message⟩, betas)

/-- **Step 5** of ZOOK Construction 11.1, the base case at the last level, commitment `index`.
`⟨w', answer⟩ = μ* + γ* μ'` is checked by a sumcheck on the main cells, and each opened leaf at
`x` is the row of the proof completed by `g(x) = P_answer(x) + γ* f̄(x)`. -/
def baseCase (index : Nat) (level : Level) (folded : Folded) : PcsProgram Unit := do
  let muStar ← VerifierProgram.readScalar
  let gammaStar ← VerifierProgram.sampleChallenge
  let answer ← VerifierProgram.readScalars level.laneLen
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries level.logDomain level.queries
  let main := 2 ^ level.mainVars
  let (r, claim) ← sumcheck
    (muStar + gammaStar * folded.value + dot (folded.weight.drop main) (answer.drop main)) 3
    (List.replicate level.mainVars none)
  VerifierProgram.require
    (multilinearEval (folded.weight.take main) r * multilinearEval (answer.take main) r = claim)
  let mask := fun v row ↦
    lanePoly level answer (whatAt level v) +
      gammaStar * dot (eqKernel folded.gammas) (extRow row)
  let _ ← PcsProgram.queryOpenings index queries fun v row ↦
    row ++ [(mask v row).c0, (mask v row).c1, (mask v row).c2]

/-- **Level `index` and every level after it**, the claim of the first being `claimOf ε`: the
rounds, then the code switch and the next level, or the base case at the last level. It returns
the pad weights `β` of the code switches in order. -/
def whirLevels : (index : Nat) → List Level → (E → Claim) → PcsProgram (List (List E))
  | _, [], _ => PcsProgram.fail
  | index, level :: rest, claimOf => do
    let folded ← rounds level claimOf
    match rest with
    | [] =>
      baseCase index level folded
      return []
    | next :: _ =>
      let (claim, betas) ← codeSwitch index level next folded
      return betas :: (← whirLevels (index + 1) rest fun _ ↦ claim)

/-- **The verifier's program of the WHIR opening** of `claim` on `commitment` with the
out-of-domain points `oodPoints`: the three claims batched at level `0` (`inputClaim`), then the
levels of the shape (`whirLevels`). It returns `β` of each code switch. -/
def verifyWhir (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (oodPoints : List E × List E) : PcsProgram (List (List E)) :=
  match zkLevels shape.n shape.logInvRate with
  | [] => PcsProgram.fail
  | levels@(first :: _) =>
    whirLevels 0 levels <| inputClaim first
      [(claim.point.toList, claim.value), (oodPoints.1, commitment.oodValues.1),
        (oodPoints.2, commitment.oodValues.2)]

/-! ## The verifier -/

section Verify

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The verifier of an opening** of `claim` on `commitment` at a shape, over `π`. It rejects an
invalid shape, and otherwise runs `verifyWhir` from `claimSeedWith`, the root of level `0` as
commitment `0`. Every byte of the proof must be read. -/
def verifyWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : M Bool :=
  if shape.Valid then
    match zkLevels shape.n shape.logInvRate with
    | [] => pure false
    | first :: _ => do
      let oodPoints ← oodPointsWith π shape commitment.root
      let seed ← claimSeedWith π shape commitment claim
      let program := verifyWhir shape commitment claim oodPoints
      let roots := [(commitment.root, first.logDomain, shape.lanes, shape.lanes)]
      match ← run π program ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
      | some (_, s) => pure s.proof.isEmpty
      | none => pure false
  else pure false

/-- **The verifier on bytes**, over `π`: it decodes the claim at the rate exponent `logInvRate`
(`decodeClaim`) and verifies the opening `proof` of it. -/
def verifyBytesWith (logInvRate : Nat) (claimBytes proof : Bytes) : M Bool :=
  match decodeClaim logInvRate claimBytes with
  | none => pure false
  | some ⟨shape, commitment, claim⟩ => verifyWith π shape commitment claim proof

end Verify

/-- **The two verifiers agree**: over every permutation in every lawful monad, the verifier of
the statement (`LeanPcs.verifyBytesWith`) and the whole-vector verifier give the same verdict on
the same bytes. -/
def VerifierAgrees : Prop :=
  ∀ (M : Type → Type) [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)
    (logInvRate : Nat) (claimBytes proof : Bytes),
    LeanPcs.verifyBytesWith π logInvRate claimBytes proof =
      verifyBytesWith π logInvRate claimBytes proof

end LeanPcs.Model

end
