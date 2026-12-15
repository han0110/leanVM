module

public import LeanPcs.Model.Verifier
public import Security.LeanPcsZeroKnowledge

/-!
# The whole-vector honest prover of leanPCS

The honest prover of ZOOK Construction 11.1 against the whole-vector verifier
(`LeanPcs/Model/Verifier.lean`). The code of a lane is its polynomial `P(x) = Σ_c lane[c]
X_(position c)(x)` at each domain point (`encode`), and the weights of each level are the
verifier's whole vectors (`inputClaim`, `messageWeight`, `laneWeights`). The proofs of zero
knowledge and completeness are on this prover. The theorems of `LeanPcs/Model/ProverEq.lean` show
that it gives the bytes of the prover of the statement (`Spec/Schemes/LeanPcsProver.lean`).

The definitions of the statement that the two provers share (the coins, `sampleLaneRandomness`,
`laneMask`, `cellMajor`, `sumcheckRounds`, `baseCase`, `runFrom`, `Committed`) are used as they
are.
-/

@[expose] public section

namespace LeanPcs.Model.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## The coins -/

/-- **The coins of `commit`**, all in `K`: the seeds and the masks of level `0`. -/
def sampleCommitRandomness (shape : Shape) : Rpm.Coins (LeanPcs.Prover.LaneRandomness K) :=
  match zkLevels shape.n shape.logInvRate with
  | first :: _ => LeanPcs.Prover.sampleLaneRandomness first LeanPcs.Prover.uniformWord
  | [] => pure ⟨[], []⟩

/-- **The coins of `prove`**: those of each code switch in order, as `SwitchRandomness` lists
them: the `level.padLen` elements of the pad, the seeds and the masks of the next level, and the
`next.laneLen` elements of `g` if the next level is the last. -/
def sampleProveRandomness (shape : Shape) :
    Rpm.Coins (List LeanPcs.Prover.SwitchRandomness) :=
  let levels := zkLevels shape.n shape.logInvRate
  (levels.zip levels.tail).zipIdx.mapM fun ((level, next), i) ↦ do
    let pad ← LeanPcs.Prover.draws level.padLen LeanPcs.Prover.uniformElement
    let lanes ← LeanPcs.Prover.sampleLaneRandomness next LeanPcs.Prover.uniformElement
    let baseCaseMask ← if i + 2 = levels.length then
        LeanPcs.Prover.draws next.laneLen LeanPcs.Prover.uniformElement
      else pure []
    return ⟨pad, lanes, baseCaseMask⟩

/-! ## The lanes, the code and the leaves -/

/-- **The lanes of a level** from its message, the words at level `0`: lane `u` of `2^k` lanes is
`[f_u | r_u | s_u | v_u]`, its main cells `message[c 2^k + u]` (`Level.messageIndex`), its seed
`r_u`, its mask `s_u` and its aux cells `message[(M + e) 2^k + u]`. -/
def levelLanes {A : Type} [Zero A] [Add A] (level : Level) (message : Array A)
    (r : LeanPcs.Prover.LaneRandomness A) : List (List A) :=
  (List.range (2 ^ level.fold)).map fun u ↦
    let cell := fun c ↦ message.getD (level.messageIndex u c) 0
    let main := (List.range (2 ^ level.mainVars)).map cell
    let aux := (List.range level.auxLen).map fun e ↦ cell (2 ^ level.mainVars + e)
    main ++ r.seeds.getD u [] ++ LeanPcs.Prover.laneMask level.fold u r.sigma ++ aux

/-- **The code of a lane**, `P(x_v)` at each leaf `v < 2^m` of the level, with the lane polynomial
`P(x) = Σ_c lane[c] X_(position c)(x)` (`lanePoly`) and the domain point `x_v = K(v)`
(`whatAt`). -/
def encode (level : Level) (lane : List E) : Array E :=
  Array.ofFn (n := 2 ^ level.logDomain) fun v ↦ lanePoly level lane (whatAt level v)

/-- **The leaves of level `0`** from the codes of its lanes, which are in `K`: leaf `v` holds one
word of `K` a lane, the code of the lane at `x_v`, in lane order. -/
def firstWord (codes : List (Array E)) : Word := fun v ↦
  codes.map fun code ↦ (code.getD v 0).c0

/-- **The leaves of a later level** from the codes of its lanes, and of `g` at the last level:
leaf `v` holds the three words `c_0, c_1, c_2` of the code of each lane at `x_v`. -/
def levelWord (codes : List (Array E)) : Word := fun v ↦
  codes.flatMap fun code ↦
    let x := code.getD v 0
    [x.c0, x.c1, x.c2]

/-! ## The levels -/

/-- **Step 4 of ZOOK Construction 11.1**, the code switch from `level` to `next`, after the rounds
gave the weight `w'` and the folded lane `F`. It returns the next lanes and their weights, which
are the verifier's (`messageWeight`, `laneWeights`). -/
def codeSwitch (level next : Level) (folded : Array E × Array E)
    (r : LeanPcs.Prover.SwitchRandomness) : Script (List (List E) × List (List E)) := do
  let (weight, foldedLane) := folded
  let message := foldedLane.toList ++ r.pad
  let lanes := levelLanes next message.toArray r.nextRandomness
  let oracle := lanes ++ if r.baseCaseMask = [] then [] else [r.baseCaseMask]
  Script.commitS (levelWord (oracle.map (encode next)))
  let z ← Script.sampleN level.logLaneLen
  let betas ← Script.sampleN level.padLen
  Script.sendE (dot (eqKernel z) foldedLane.toList + dot betas r.pad)
  Script.grindBits Whir.queryGrindingBits
  let queries ← Script.follow (sampleQueries level.logDomain level.queries)
  let lam ← Script.sampleE
  let _ ← Script.queryS
  let message := messageWeight level weight.toList z betas lam queries
  return (lanes, laneWeights next message)

/-- **A level and every level after it**, on the lanes of the first with the claim weights
`weightsOf ε`, with the coins of each code switch and the mask lane `g` of the base case: the
rounds, then the code switch and the next level, or the base case at the last level. -/
def whirLevels :
    List Level → List LeanPcs.Prover.SwitchRandomness → List (List E) → List E →
      (E → List (List E)) → Script Unit
  | [], _, _, _, _ => pure ()
  | [level], _, lanes, g, weightsOf => do
    let folded ← LeanPcs.Prover.sumcheckRounds level lanes weightsOf
    LeanPcs.Prover.baseCase level folded g
  | level :: rest@(next :: _), r :: coins, lanes, _, weightsOf => do
    let folded ← LeanPcs.Prover.sumcheckRounds level lanes weightsOf
    let (nextLanes, weights) ← codeSwitch level next folded r
    whirLevels rest coins nextLanes r.baseCaseMask fun _ ↦ weights
  | _ :: _ :: _, [], _, _, _ => pure ()

/-- **The prover's program of the WHIR opening** on the lanes of level `0`: the three claims
batched as the verifier batches them (`inputClaim`), then the levels (`whirLevels`) with the coins
of the code switches. -/
def proveWhir (levels : List Level) (lanes : List (List K)) (claims : List (List E × E))
    (coins : List LeanPcs.Prover.SwitchRandomness) : Script Unit :=
  match levels with
  | [] => pure ()
  | first :: _ =>
    whirLevels levels coins (lanes.map (·.map ofK)) [] fun epsilon ↦
      (inputClaim first claims epsilon).weights

/-! ## `commit` and `prove` -/

section Prove

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The honest commitment** over `π` to the words with the coins `r`: the tree of the leaves of
level `0` (`firstWord`) and its root with the values of the words' multilinear extension at the
points that the root fixes (`oodPointsWith`). It is none if the shape is not valid or has no
levels. -/
def commit (shape : Shape) (words : Vector K (2 ^ shape.n))
    (r : LeanPcs.Prover.LaneRandomness K) : M (Option (LeanPcs.Prover.Committed shape)) :=
  if shape.Valid then
    match zkLevels shape.n shape.logInvRate with
    | [] => pure none
    | first :: _ => do
      let codes := (levelLanes first words.toArray r).map fun lane ↦ encode first (lane.map ofK)
      let tree ← buildTreeM π first.logDomain (firstWord codes)
      let (z0, z1) ← oodPointsWith π shape tree.root
      let f := words.toList.map ofK
      return some ⟨words, r, ⟨tree.root, (multilinearEval f z0, multilinearEval f z1)⟩, tree⟩
  else pure none

/-- **The honest opening** over `π` of the claim at `point` (`Committed.claimAt`), with the coins
of the code switches, trying at most `fuel` nonces per grind. It runs the prover's program
(`proveWhir`) beside the verifier's program (`verifyWhir`). It is none if the shape is not valid,
if a grind finds no nonce below `fuel`, if a run of `verifyWhir` on the proof rejects, or if every
pad weight `β` that this run samples at one code switch is zero. -/
def prove {shape : Shape} (s : LeanPcs.Prover.Committed shape) (point : Vector E shape.n)
    (coins : List LeanPcs.Prover.SwitchRandomness) (fuel : Nat) : M (Option Proof) :=
  if shape.Valid then
    match zkLevels shape.n shape.logInvRate with
    | [] => pure none
    | levels@(first :: _) => do
      let claim := s.claimAt point
      let (z0, z1) ← oodPointsWith π shape s.commitment.root
      let seed ← claimSeedWith π shape s.commitment claim
      let verifier := verifyWhir shape s.commitment claim (z0, z1)
      let claims := [(point.toList, claim.value), (z0, s.commitment.oodValues.1),
        (z1, s.commitment.oodValues.2)]
      let prover := proveWhir levels (levelLanes first s.words.toArray s.randomness) claims coins
      let trees := [(s.tree, shape.lanes)]
      match ← LeanPcs.Prover.runFrom π fuel verifier (some prover) ⟨seed, [], none⟩ trees with
      | none => pure none
      | some proof =>
        let roots := [(s.commitment.root, first.logDomain, shape.lanes, shape.lanes)]
        match ← LeanPcs.run π verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
        | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
        | none => pure none
  else pure none

end Prove

/-! ## The experiments -/

/-- **The honest commitment to the words** over `π`, `commit` with its coins from the model
(`sampleCommitRandomness`), as the statement's `honestCommit`. -/
def honestCommit (choice : CompletenessChoice) :
    Rpm.Comp (Option (LeanPcs.Prover.Committed choice.shape)) := do
  let randomness ← (sampleCommitRandomness choice.shape).toComp
  commit Rpm.queryPermutation choice.shape choice.words randomness

/-- **The honest opening at a point** over `π`, `prove` with fresh coins from the model
(`sampleProveRandomness`), as the statement's `honestOpen`. -/
def honestOpen {shape : Shape} (committed : Option (LeanPcs.Prover.Committed shape))
    (point : Vector E shape.n) : Rpm.Comp (Option Proof) :=
  match committed with
  | none => pure none
  | some committed => do
    let coins ← (sampleProveRandomness shape).toComp
    prove Rpm.queryPermutation committed point coins (2 ^ 25)

/-- The statement's `proveAndVerify` with the whole-vector verifier (`verifyBytesWith`). -/
def proveAndVerify {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (shape : Shape) (commitment : Option Commitment) (claim : PcsClaim shape.n)
    (prover : m (Option Proof)) : m Bool := do
  match commitment, ← prover with
  | some commitment, some proof =>
    verifyBytesWith π shape.logInvRate (claimBytes shape commitment claim) proof
  | _, _ => pure false

/-- The statement's `completenessExperiment` with the whole-vector prover and verifier. -/
def completenessExperiment (adversary : CompletenessAdversary) :
    Rpm.Comp (CompletenessChoice × Bool) := do
  let (choice, state) ← adversary.chooseWords
  let committed ← honestCommit choice
  let commitment := committed.map (·.commitment)
  let point ← adversary.choosePoint choice state commitment
  let accepted ← proveAndVerify Rpm.queryPermutation choice.shape commitment
    (choice.claimAt point) (honestOpen committed point)
  return (choice, accepted)

/-- The statement's `zeroKnowledgeRealExperiment` with the whole-vector prover. -/
def zeroKnowledgeRealExperiment (adversary : ZeroKnowledgeAdversary) : Rpm.Comp Bool := do
  let (⟨choice, _⟩, state) ← adversary.chooseWords
  let committed ← honestCommit choice
  let (point, state) ← adversary.choosePoint choice state (committed.map (·.commitment))
  let proof ← honestOpen committed point
  adversary.distinguish state proof

end LeanPcs.Model.Prover

end
