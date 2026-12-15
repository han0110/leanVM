/-
  LeanPcs.Zk.Games.Label

  The programmable random permutation read in VCVio, and the zero-knowledge simulator of leanPCS,
  which gives each leaf hash a label.
-/

module

public import LeanPcs.Zk.Games.Coupling
public import LeanPcs.ToVCVio.Uniform
public import LeanPcs.Zk.Hvzk.Coins
public import Security.LeanPcsZeroKnowledge
public import Common.Probability
public import LeanPcs.Model.Prover

/-!
# The label simulator

The ideal experiment of `ZeroKnowledge` runs against the programmable permutation
(`Rpm.runProgrammable`). `progGame` runs a game of `progSpec` against `progImpl`, the same
permutation over VCVio's lazy permutation, and `Pr_runProgrammable` says that both give each event
one probability, as `Rpm.Pr_run` does for `Rpm.run`.

The simulator's `root` (`labelRoot`) reads the shape only. It draws a uniform state for each leaf
of level `0`, the label of the last call of its hash, and builds the tree on their digests with
calls of `π`. Its `open` (`labelOpenOn`) runs the honest opening on the dummy words of the claim
and the two out-of-domain values of the commitment (`dummyWords`), tries to program each call of
the hash of an opened leaf, the last to the label of the leaf, and stops at the first all-zero
group of pad weights (`badBetas`). A programming does nothing if an edge already has its input or
its output (`Rpm.programmablePermutation`).
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section

/-! ## The programmable model in VCVio -/

/-- The oracles of the programmable model. -/
abbrev progSpec : OracleSpec Rpm.ProgrammingQuery := Rpm.ProgrammingQuery.Answer

/-- **The programmable permutation in VCVio**, `Rpm.programmablePermutation` with VCVio's lazy
permutation. -/
noncomputable def progImpl :
    QueryImpl progSpec (StateT (PermutationEdges KeccakState) ProbComp)
  | .model (.coin n) => liftM ($[0..n])
  | .model (.permutation (.forward x)) => lazyRandomPermutation (.forward x)
  | .model (.permutation (.inverse y)) => lazyRandomPermutation (.inverse y)
  | .program x y => StateT.mk fun edges ↦
    pure ((), if edges.any (fun e ↦ decide (e.1 = x ∨ e.2 = y)) then edges else (x, y) :: edges)

/-- A computation of the programmable model read in VCVio. -/
def toProgOracle {β : Type} (c : Rpm.ProgrammingComp β) : OracleComp progSpec β :=
  c.interp fun q ↦ liftM (progSpec.query q)

/-- The game against the programmable permutation, from no edge. -/
noncomputable def progGame {β : Type} (g : OracleComp progSpec β) : ProbComp β :=
  (simulateQ progImpl g).run' []

/-- Each answer of the statement's programmable permutation is VCVio's, in distribution. -/
private theorem programmablePermutation_evalDistEq (q : Rpm.ProgrammingQuery)
    (edges : PermutationEdges KeccakState) :
    (Rpm.liftState (Rpm.programmablePermutation q)).run edges =ᵈ
      (simulateQ progImpl (liftM (progSpec.query q))).run edges := by
  rcases q with q | ⟨x, y⟩
  · have h : (simulateQ progImpl (liftM (progSpec.query (.model q)))).run edges =
        (simulateQ lazyRandomPermutationOracles (Rpm.askOracle q)).run edges := by
      rcases q with n | x | y <;> rfl
    rw [h]
    exact Rpm.lazyPermutation_evalDistEq q edges
  · simp [Rpm.programmablePermutation, progImpl, Rpm.Coins.toProbComp]

/-- **The statement's programmable run is VCVio's** (the analog of `Rpm.Pr_run`). -/
theorem Pr_runProgrammable {β : Type} (game : Rpm.ProgrammingComp β) (p : β → Prop) :
    ENNReal.ofReal (Rpm.Pr (Rpm.runProgrammable game) p) =
      Pr{let a ← progGame (toProgOracle game)}[p a] := by
  have h1 : (Rpm.runProgrammable game).toProbComp =
      Prod.fst <$>
        ((game.interp fun q ↦ Rpm.liftState (Rpm.programmablePermutation q)).run []) := by
    rw [Rpm.runProgrammable, StateT.run'_eq, Rpm.Coins.toProbComp, Rpm.Free.interp_map,
      ← Rpm.Coins.toProbComp]
    congr 1
    exact congrArg (fun x ↦ StateT.run x []) (Rpm.Free.map_interp _ (fun x ↦ Rpm.liftState x)
      Rpm.liftState_pure Rpm.liftState_bind game)
  have h2 : progGame (toProgOracle game) = Prod.fst <$> ((game.interp fun q ↦
      simulateQ progImpl (liftM (progSpec.query q))).run []) := by
    rw [progGame, StateT.run'_eq, toProgOracle,
      Rpm.Free.map_interp _ (simulateQ progImpl) (fun _ ↦ simulateQ_pure _ _)
        (fun _ _ ↦ simulateQ_bind _ _ _)]
  rw [← Rpm.prEvent_toProbComp, h1, h2]
  exact ((Rpm.interp_run_evalDistEq programmablePermutation_evalDistEq game []).map _).prEvent_eq p

/-! ## The simulator -/

/-- A permutation call of the programmable model. -/
def progCall (x : KeccakState) : Rpm.ProgrammingComp KeccakState :=
  (Rpm.queryPermutation x).toProgrammingComp

/-- **The dummy words of three claims**: words whose multilinear extension at each point of
`claims` is its value, if there are such words, else zero. -/
noncomputable def dummyWords (n : ℕ) (claims : List (List E × E)) : Vector K (2 ^ n) :=
  open Classical in
  if h : ∃ words : Vector K (2 ^ n),
      ∀ claim ∈ claims, multilinearEval (words.toList.map ofK) claim.1 = claim.2 then
    h.choose
  else Vector.replicate _ 0

/-- The dummy words of the claims of some words have the values of the claims. -/
theorem dummyWords_spec {n : ℕ} (words : Vector K (2 ^ n))
    {claims : List (List E × E)}
    (hvalue : ∀ claim ∈ claims, multilinearEval (words.toList.map ofK) claim.1 = claim.2) :
    ∀ claim ∈ claims,
      multilinearEval ((dummyWords n claims).toList.map ofK) claim.1 = claim.2 := by
  have h : ∃ words : Vector K (2 ^ n),
      ∀ claim ∈ claims, multilinearEval (words.toList.map ofK) claim.1 = claim.2 :=
    ⟨words, hvalue⟩
  unfold dummyWords
  split
  · next h => exact h.choose_spec
  · next h' => exact absurd h h'

/-- **The state of the simulator from `root` to `open`**: the label of each leaf of level `0` and
the levels of its tree. -/
structure LabelState where
  labels : List KeccakState
  levels : List (Array Digest256)

/-- **The simulator's `root`**. It draws a uniform state for each leaf of level `0`, the label of
the last call of its hash, and builds the tree on their digests with calls of `π`. -/
noncomputable def labelRoot (shape : Shape) : Rpm.ProgrammingComp (Digest256 × LabelState) :=
  match Model.zkLevels shape.n shape.logInvRate with
  | first :: _ => do
    let labels ← (draws (2 ^ first.logDomain) (Rpm.freshState [])).toComp.toProgrammingComp
    let digests := (labels.map fun y ↦
      (#v[Keccak.lane y 0, Keccak.lane y 1, Keccak.lane y 2, Keccak.lane y 3] : Digest256)).toArray
    let levels ← levelsM progCall first.logDomain digests
    let root := (levels.getLast?.map (·.getD 0 default)).getD default
    return (root, ⟨labels, levels⟩)
  | [] => pure (default, ⟨[], []⟩)

/-- **A complete group of pad weights that is all zero** among the challenges `samples`, in the
order of `verifyWhir`. A code switch of `level` reads `ε`, the fold challenges and `z`, then the
group of `level.padLen` pad weights, then the query challenges (`queryCoins`, the first the ground
challenge of the grind) and `λ`. A group that is not complete is not tested. -/
def badBetas : List Level → List E → Bool
  | level :: next :: more, samples =>
    let start := 1 + level.fold + level.logLaneLen
    (start + level.padLen ≤ samples.length &&
        !((samples.drop start).take level.padLen).any (· ≠ 0)) ||
      badBetas (next :: more) (samples.drop
        (start + level.padLen + queryCoins level.logDomain level.queries level.queries + 1))
  | _, _ => false

/-- The empty list of challenges has no complete group of pad weights. -/
theorem badBetas_nil : ∀ levels : List Level, badBetas levels [] = false
  | _ :: next :: more => by simp [badBetas, badBetas_nil (next :: more)]
  | [_] | [] => rfl

/-- **The programming of the calls of Keccak-256** on `data` from `state`, as `absorbWith` makes
them. It tries to program each call to a uniform state, the last to `label`. A programming does
nothing if an edge already has its input or its output, and the next call starts from the drawn
state in both cases. -/
noncomputable def labelLeaf (label : KeccakState) :
    (wholeBlockCount : ℕ) → KeccakState → List UInt8 → Rpm.ProgrammingComp Unit
  | 0, state, data =>
    Rpm.Free.ask (Rpm.ProgrammingQuery.program
      (Id.run (absorbBlockWith pure state (padBlock data))) label)
  | wholeBlockCount + 1, state, data => do
    let y ← (Rpm.freshState []).toComp.toProgrammingComp
    Rpm.Free.ask (Rpm.ProgrammingQuery.program
      (Id.run (absorbBlockWith pure state (data.take rate))) y)
    labelLeaf label wholeBlockCount y (data.drop rate)

/-- **The programming of the opened leaves** of a tree at `positions`. It tries to program each
distinct leaf in the order of `zkInstall` to the label of the leaf (`labelLeaf`). -/
noncomputable def labelLeaves (tree : Tree) (labels : List KeccakState) (positions : List ℕ) :
    Rpm.ProgrammingComp Unit :=
  (positions.map (· % 2 ^ tree.height)).eraseDups.forM fun v ↦
    let data := (tree.word v).flatMap K.toBytes
    labelLeaf (labels.getD v (Vector.replicate 25 0)) (data.length / rate)
      (Vector.replicate 25 0) data

/-- **`runFrom` with labels and the stop.** A commitment draws a uniform label for each leaf and
builds its tree on their digests, a query tries to program the opened leaves of its tree
(`labelLeaves`), and the run gives none at the first challenges where `stop` holds. -/
noncomputable def labelRunFrom (stop : List E → Bool) (fuel : ℕ) {α β : Type} :
    PcsProgram α → Option (Script β) → Sponge → List E →
      List ((Tree × List KeccakState) × ℕ) → Rpm.ProgrammingComp (Option Bytes)
  | .ret _, _, _, _, _ => pure (some [])
  | .fail, _, _, _, _ => pure (some [])
  | .read k, S, sp, samples, cs => do
    let sp' ← absorb progCall sp (Script.msgOf S) dsObserve
    let r ← labelRunFrom stop fuel (k (Script.msgOf S)) (Script.afterSend S) sp' samples cs
    pure (r.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, samples, cs => do
    let r ← squeeze progCall sp
    if stop (samples ++ [r.1]) then pure none
    else labelRunFrom stop fuel (k r.1) (Script.afterSample r.1 S) r.2 (samples ++ [r.1]) cs
  | .grind bits k, S, sp, samples, cs => do
    match ← findNonceM progCall bits sp fuel with
    | none => pure none
    | some n => do
      let r ← absorbNonce progCall sp n
      let t ← labelRunFrom stop fuel k (Script.afterGrind S) r.2 samples cs
      pure (t.map (n.toBytes ++ ·))
  | .commit ht _ row k, S, sp, samples, cs => do
    let labels ← (draws (2 ^ ht) (Rpm.freshState [])).toComp.toProgrammingComp
    let digests := (labels.map fun y ↦
      (#v[Keccak.lane y 0, Keccak.lane y 1, Keccak.lane y 2, Keccak.lane y 3] : Digest256)).toArray
    let levels ← levelsM progCall ht digests
    let tree : Tree := ⟨ht, Script.wordOf S, levels.toArray⟩
    let sp0 ← absorb progCall sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb progCall sp0 (digestHalves tree.root).2 dsObserve
    let r ← labelRunFrom stop fuel k (Script.afterCommit S) sp1 samples
      (cs ++ [((tree, labels), row)])
    pure (r.map (digestBytes tree.root ++ ·))
  | .query i ps _ k, S, sp, samples, cs => match cs[i]? with
    | none => pure (some [])
    | some ((tree, labels), row) => do
      labelLeaves tree labels ps
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      let r ← labelRunFrom stop fuel (k rows) (Script.afterQuery rows S) sp samples cs
      let rowTree := { tree with word := fun q ↦ (tree.word q).take row }
      pure (r.map (· ++ rowTree.openingBytes row ps))

/-- **The simulator's opening on `wordsOf`**: `Model.Prover.prove` on the words `wordsOf claims` of
the three claims (the claim and the two out-of-domain values of the commitment), with fresh coins,
stopped at the first all-zero group of pad weights (`badBetas`). The tree of level `0` has the
levels of `root`. Each tree after level `0` takes a uniform label for the last call of each leaf. At
each query each distinct opened leaf is hashed block by block, and each call is tried as a
programming to a uniform state, the last to its label. The statement's simulator runs it on
`dummyWords`, a hybrid on the words of the adversary. -/
noncomputable def labelOpenOn (shape : Shape)
    (wordsOf : List (List E × E) → Vector K (2 ^ shape.n)) (s : LabelState)
    (commitment : Commitment) (claim : PcsClaim shape.n) : Rpm.ProgrammingComp (Option Proof) :=
  if shape.Valid then
    match Model.zkLevels shape.n shape.logInvRate with
    | [] => pure none
    | levels@(first :: _) => do
      let r ← (Model.Prover.sampleCommitRandomness shape).toComp.toProgrammingComp
      let coins ← (Model.Prover.sampleProveRandomness shape).toComp.toProgrammingComp
      let (z0, z1) ← oodPointsWith progCall shape commitment.root
      let claims := [(claim.point.toList, claim.value), (z0, commitment.oodValues.1),
        (z1, commitment.oodValues.2)]
      let lanes := Model.Prover.levelLanes first (wordsOf claims).toArray r
      let codes := lanes.map fun lane ↦ Model.Prover.encode first (lane.map ofK)
      let tree : Tree := ⟨first.logDomain, Model.Prover.firstWord codes, s.levels.toArray⟩
      let seed ← claimSeedWith progCall shape commitment claim
      let verifier := Model.verifyWhir shape commitment claim (z0, z1)
      let prover := Model.Prover.proveWhir levels lanes claims coins
      match ← labelRunFrom (badBetas levels) (2 ^ 25) verifier (some prover) ⟨seed, [], none⟩ []
          [((tree, s.labels), shape.lanes)] with
      | none => pure none
      | some proof =>
        let roots := [(commitment.root, first.logDomain, shape.lanes, shape.lanes)]
        match ← LeanPcs.run progCall verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
        | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
        | none => pure none
  else pure none

/-- **The zero-knowledge simulator of leanPCS.** -/
noncomputable def labelSimulator : ZeroKnowledgeSimulator where
  State := LabelState
  root := labelRoot
  «open» := fun shape s commitment claim ↦
    labelOpenOn shape (dummyWords shape.n) s commitment claim

end

end LeanPcs.Zk
