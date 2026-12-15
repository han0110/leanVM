module

public import Security.LeanPcsCompleteness

/-!
# leanPCS: zero knowledge

leanPCS's zero knowledge, `LeanPcs.ZeroKnowledge`, for one opening of one commitment by its honest
prover (`honestCommit`, `honestOpen`, `LeanPcsCompleteness.lean`), proved by
`LeanPcs.zeroKnowledge`. The adversary chooses the shape (`Shape`), the words and the point. Zero
knowledge requires a valid choice. The soundness side is `LeanPcsSoundness.lean`.

The zero-knowledge simulator runs in the programmable random-permutation model, defined here over
the model of `Probability.lean` (`Rpm.ProgrammingComp`, `Rpm.runProgrammable`).
-/

@[expose] public section

namespace Rpm

open LeanVM.Semantics (KeccakState)

/-! ### Programming the permutation -/

/-- **A query of the programmable model**: a query of the model, or a request to add an input
and output pair to `π`. -/
inductive ProgrammingQuery where
  /-- A query of the model: a coin, a call of `π` or a call of `π⁻¹`. -/
  | model (q : Query)
  /-- Set `π input = output` if no edge has this input or this output. -/
  | program (input output : KeccakState)

/-- The answers: a query of the model keeps its answer type, and a programming gives `Unit`. -/
@[reducible] def ProgrammingQuery.Answer : ProgrammingQuery → Type
  | .model q => q.Answer
  | .program _ _ => Unit

/-- **A computation in the programmable random-permutation model**, which asks coins, `π` and
`π⁻¹`, and programs `π`. -/
abbrev ProgrammingComp := Free ProgrammingQuery ProgrammingQuery.Answer

/-- **A computation of the model in the programmable model**, each query passed on unchanged. -/
def Comp.toProgrammingComp {α : Type} (c : Comp α) : ProgrammingComp α :=
  c.interp (A := Query.Answer) fun q ↦ (Free.ask (ProgrammingQuery.model q) : ProgrammingComp _)

/-- **The lazily sampled random permutation with programming**, a query of the model as in
`lazyPermutation`. A programming records the edge `(input, output)` unless an edge has this input
or this output, so the edges stay a partial bijection. -/
noncomputable def programmablePermutation : (q : ProgrammingQuery) → StateT Edges Coins q.Answer
  | .model q => lazyPermutation q
  | .program input output => fun edges ↦
    pure ((), if edges.any (fun e ↦ e.1 == input || e.2 == output) then edges
      else (input, output) :: edges)

/-- **A game run against the programmable random permutation**, from an empty table of edges. It
draws the coins of the model, and the edges at the end are dropped. -/
noncomputable def runProgrammable {α : Type} (game : ProgrammingComp α) : Coins α :=
  (game.interp programmablePermutation).run' []

end Rpm

namespace LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

/-! ### Zero knowledge -/

/-- **A zero-knowledge adversary**, a verifier that chooses what is proved, in three
stages over one `π`. `chooseWords` gives a choice in scope and a state. `choosePoint` reads the
choice, the state and the commitment, or none, and gives a point and a state. `distinguish` reads
the state and the proof, or none, and gives a bit. -/
structure ZeroKnowledgeAdversary where
  /-- The adversary's private state between its stages. -/
  State : Type
  chooseWords : Rpm.Comp ({choice : CompletenessChoice // choice.Valid} × State)
  choosePoint : (choice : CompletenessChoice) → State → Option Commitment →
    Rpm.Comp (Vector E choice.shape.n × State)
  distinguish : State → Option Proof → Rpm.Comp Bool

/-- **The adversary makes at most `Q` calls of `π` and `π⁻¹`** over its three stages together, on
every path and for each commitment and proof it gets (its coins free). -/
def ZeroKnowledgeAdversary.QueriesAtMost (adversary : ZeroKnowledgeAdversary) (Q : Nat) : Prop :=
  ∀ commitment proof, (do
      let (⟨choice, _⟩, state) ← adversary.chooseWords
      let (_, state) ← adversary.choosePoint choice state commitment
      adversary.distinguish state proof).QueryCostAtMost Rpm.permutationCallCost Q

/-- **The real experiment**: the adversary chooses a shape and `2^n` words, the honest prover
commits to them (`honestCommit`), the adversary chooses a point, the honest prover opens there
(`honestOpen`), and the adversary gives its bit. -/
def zeroKnowledgeRealExperiment (adversary : ZeroKnowledgeAdversary) : Rpm.Comp Bool := do
  let (⟨choice, _⟩, state) ← adversary.chooseWords
  let committed ← honestCommit choice
  let (point, state) ← adversary.choosePoint choice state (committed.map (·.commitment))
  let proof ← honestOpen committed point
  adversary.distinguish state proof

/-- **A simulator** in two stages over the `π` it programs (`Rpm.ProgrammingComp`). `root` reads the
shape and gives a Merkle root and a state. `open` reads the shape, the state, the commitment and
the claim, and gives a proof, or none. It gets no other argument: not the words, the adversary's
state, the log of the queries or the edges of `π`. It has the access of `Rpm.ProgrammingComp`, and
no more: it draws coins, calls `π` and `π⁻¹`, and programs `π`. Its cost is not bounded. -/
structure ZeroKnowledgeSimulator where
  /-- The private state that `root` passes to `open`. -/
  State : Type
  root : Shape → Rpm.ProgrammingComp (Digest256 × State)
  «open» : (shape : Shape) → State → Commitment → PcsClaim shape.n →
    Rpm.ProgrammingComp (Option Proof)

/-- **The ideal experiment**, the real experiment with the simulator in place of the honest prover,
all over the `π` that the simulator programs. The simulator gives the root first. The experiment
then computes the commitment of the root: the values `oodValues` of the words'
multilinear extension `f` at the two points that the root fixes (`oodPointsWith`). The simulator
opens the claim on this commitment. -/
def zeroKnowledgeIdealExperiment (simulator : ZeroKnowledgeSimulator)
    (adversary : ZeroKnowledgeAdversary) : Rpm.ProgrammingComp Bool := do
  let (⟨choice, _⟩, state) ← adversary.chooseWords.toProgrammingComp
  let (root, simulatorState) ← simulator.root choice.shape
  let oodPoints ← (oodPointsWith Rpm.queryPermutation choice.shape root).toProgrammingComp
  let wordTable := choice.words.toList.map ofK
  let commitment : Commitment :=
    ⟨root, (multilinearEval wordTable oodPoints.1, multilinearEval wordTable oodPoints.2)⟩
  let (point, state) ← (adversary.choosePoint choice state (some commitment)).toProgrammingComp
  let proof ← simulator.open choice.shape simulatorState commitment (choice.claimAt point)
  (adversary.distinguish state proof).toProgrammingComp

/-- **The zero-knowledge bound** for `Q` calls of `π` and `π⁻¹`, `8 (Q + 2^34)² / 2^384`. `Q + 2^34`
counts the calls of the adversary and the at most `2^34` calls of the honest prover. `2^384` is the
number of values of six words of `K`. In the proof's argument on a hidden block, six is a lower
bound on the free `K` coordinates of the first Keccak block of a leaf that the opening does not
open. It is below `2^-312` at `Q = 0` and below `1` for every `Q ≤ 2^190`. -/
def zeroKnowledgeBound (Q : Nat) : Rat :=
  8 * ((Q : Rat) + 2 ^ 34) ^ 2 / 2 ^ 384

/-- **Zero knowledge in the programmable random-permutation model** (`π` with `π⁻¹`) for the
simulator `simulator`, for one opening of one commitment, against a verifier that chooses
the shape, the words and the point. Fiat-Shamir fixes the challenges of the protocol from `π`, and
the distinguisher is any adversary within its query budget. For an adversary of at most `Q` calls
(`QueriesAtMost`), the probabilities of `true` in the real experiment, against the lazily sampled
permutation, and in the ideal experiment, against the programmable one, differ by at most
`zeroKnowledgeBound Q`. The simulator reads the shape, the commitment and the claim, so up to this
error the commitment and the proof show only these: `n`, `logInvRate`, the root, the values
`oodValues` of the commitment, and the point and the value of the claim. Its cost is not bounded. -/
def ZeroKnowledge (simulator : ZeroKnowledgeSimulator) : Prop :=
  ∀ (adversary : ZeroKnowledgeAdversary) (Q : Nat), adversary.QueriesAtMost Q →
    Rat.abs (Rpm.Pr (Rpm.run (zeroKnowledgeRealExperiment adversary)) (· = true) -
        Rpm.Pr (Rpm.runProgrammable (zeroKnowledgeIdealExperiment simulator adversary))
          (· = true)) ≤
      zeroKnowledgeBound Q

end LeanPcs

end
