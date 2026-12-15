/-
  LeanPcs.Zk.Games.Experiment

  The real zero-knowledge experiment as a game of tree calls and installations, and the hybrid
  of the simulator on the adversary's words.
-/

module

public import LeanPcs.Zk.Games.Label
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.OpenPruned
import LeanVM.Protocol.OpenWithHash
import LeanVM.Protocol.WithHashBridge
import LeanPcs.Parameters.Shape

/-!
# The games

The real experiment of `ZeroKnowledge` as a game of `EdgeOp` (`realZkGame`). Every Keccak call of
a leaf hash is a tree call (`reservedTree`), a query installs the edges of its opened leaves
(`zkInstall`), and the opening gives none at the first all-zero group of pad weights (`badBetas`).
`wordsExperiment` is the ideal experiment with the simulator's opening on the adversary's words.

The proof of zero knowledge passes through five games of the adversary's bit. `H_0` is the
statement's real experiment, `H_1` the real game of `realZkGame` (`realGame`), `H_2` its ideal game
(`idealGame`), `H_3` the programmable game of `wordsExperiment`, and `H_4` the programmable game of
the statement's ideal experiment with `labelSimulator`. `pr_run_realExperiment` with
`Model.zeroKnowledgeRealExperiment_eq` gives `H_0 = H_1`, `prEvent_realGame_idealGame_le` bounds
`H_1` against `H_2`, `idealGame_realZkGame_eq` gives `H_2 = H_3`, and `progGame_words_dummy` gives
`H_3 = H_4`.

`pr_run_realExperiment` says that the real experiment of the model's prover, which is the
statement's (`Model.zeroKnowledgeRealExperiment_eq`), has the law of `realGame` of `realZkGame`.
In the real game a tree call is a call and an installation does nothing. After the stop
`Model.Prover.prove` gives none whatever happens next. Its replay fails or reads the same challenges
up to the stop, and from there every result of `verifyWhir` has an all-zero group
(`run_of_splitRun`). The calls after the stop leave the law of the real game
(`realGame_bind_discard`).
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section

/-! ## The real experiment as a game of `EdgeOp` -/

/-- A game of tree calls and installations over Keccak states. -/
abbrev ZkComp := OracleComp (edgeSpec KeccakState)

/-- One operation of a game. -/
def zkAsk (op : EdgeOp KeccakState) : ZkComp op.Answer := liftM ((edgeSpec KeccakState).query op)

/-- An ordinary call `π x`. -/
def zkCall (x : KeccakState) : ZkComp KeccakState := zkAsk (.call (.forward x))

/-- A query of the model as an operation. -/
def zkOfQuery : (q : Rpm.Query) → ZkComp q.Answer
  | .coin n => zkAsk (.coin n)
  | .permutation (.forward x) => zkAsk (.call (.forward x))
  | .permutation (.inverse y) => zkAsk (.call (.inverse y))

/-- A computation of the model as a game. -/
def toZkComp {β : Type} (c : Rpm.Comp β) : ZkComp β := c.interp zkOfQuery

/-- **A tree call that logs its edge**, for the installation. -/
def reserveLogged (x : KeccakState) :
    StateT (List (KeccakState × KeccakState)) ZkComp KeccakState := do
  let y ← (zkAsk (.reserve x) : ZkComp KeccakState)
  modify ((x, y) :: ·)
  pure y

/-- **The leaves of a tree, every Keccak call of a leaf a tree call**, with the edges of each leaf.
The parents are ordinary calls (`levelsM zkCall`). -/
def reservedTree (height : ℕ) (word : Word) :
    ZkComp (Tree × List (List (KeccakState × KeccakState))) := do
  let leaves ← (List.range (2 ^ height)).mapM fun i ↦
    (keccak256With reserveLogged ((word i).flatMap K.toBytes)).run []
  let levels ← levelsM zkCall height (leaves.map (·.1)).toArray
  pure (⟨height, word, levels.toArray⟩, leaves.map (·.2))

/-- A tree of `reservedTree` has its height. -/
theorem height_of_mem_reservedTree {ht : ℕ} {word : Word}
    {te : Tree × List (List (KeccakState × KeccakState))}
    (h : te ∈ support (reservedTree ht word)) : te.1.height = ht := by
  simp only [reservedTree, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  rfl

/-- **The installation of the opened leaves** of a tree, every edge of each distinct leaf. -/
def zkInstall (height : ℕ) (edges : List (List (KeccakState × KeccakState)))
    (positions : List ℕ) : ZkComp Unit :=
  (positions.map (· % 2 ^ height)).eraseDups.forM fun v ↦
    (edges.getD v []).reverse.forM fun (x, y) ↦ discard (zkAsk (.install x y))

/-- **`runFrom` with tree calls, installations and the stop.** A commitment builds its tree with
`reservedTree`, a query installs the opened leaves of its tree, and the run gives none at the first
challenges where `stop` holds. -/
def zkRunFrom (stop : List E → Bool) (fuel : ℕ) {α β : Type} :
    PcsProgram α → Option (Script β) → Sponge → List E →
      List ((Tree × List (List (KeccakState × KeccakState))) × ℕ) → ZkComp (Option Bytes)
  | .ret _, _, _, _, _ => pure (some [])
  | .fail, _, _, _, _ => pure (some [])
  | .read k, S, sp, samples, cs => do
    let sp' ← absorb zkCall sp (Script.msgOf S) dsObserve
    let r ← zkRunFrom stop fuel (k (Script.msgOf S)) (Script.afterSend S) sp' samples cs
    pure (r.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, samples, cs => do
    let r ← squeeze zkCall sp
    if stop (samples ++ [r.1]) then pure none
    else zkRunFrom stop fuel (k r.1) (Script.afterSample r.1 S) r.2 (samples ++ [r.1]) cs
  | .grind bits k, S, sp, samples, cs => do
    match ← findNonceM zkCall bits sp fuel with
    | none => pure none
    | some n => do
      let r ← absorbNonce zkCall sp n
      let t ← zkRunFrom stop fuel k (Script.afterGrind S) r.2 samples cs
      pure (t.map (n.toBytes ++ ·))
  | .commit ht _ row k, S, sp, samples, cs => do
    let (tree, edges) ← reservedTree ht (Script.wordOf S)
    let sp0 ← absorb zkCall sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb zkCall sp0 (digestHalves tree.root).2 dsObserve
    let r ← zkRunFrom stop fuel k (Script.afterCommit S) sp1 samples
      (cs ++ [((tree, edges), row)])
    pure (r.map (digestBytes tree.root ++ ·))
  | .query i ps _ k, S, sp, samples, cs => match cs[i]? with
    | none => pure (some [])
    | some ((tree, edges), row) => do
      zkInstall tree.height edges ps
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      let r ← zkRunFrom stop fuel (k rows) (Script.afterQuery rows S) sp samples cs
      let rowTree := { tree with word := fun q ↦ (tree.word q).take row }
      pure (r.map (· ++ rowTree.openingBytes row ps))

/-- **`Model.Prover.commit` with tree calls**, with the edges of each leaf of level `0`. -/
def zkCommit (shape : Shape) (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) :
    ZkComp (Option (Committed shape × List (List (KeccakState × KeccakState)))) :=
  if shape.Valid then
    match Model.zkLevels shape.n shape.logInvRate with
    | [] => pure none
    | first :: _ => do
      let codes := (Model.Prover.levelLanes first words.toArray r).map fun lane ↦
        Model.Prover.encode first (lane.map ofK)
      let (tree, edges) ← reservedTree first.logDomain (Model.Prover.firstWord codes)
      let (z0, z1) ← oodPointsWith zkCall shape tree.root
      let f := words.toList.map ofK
      return some (⟨words, r, ⟨tree.root, multilinearEval f z0, multilinearEval f z1⟩, tree⟩, edges)
  else pure none

/-- **`Model.Prover.prove` with tree calls, installations and the stop.** The replay of
`Model.Prover.prove` follows a run that did not stop. -/
def zkOpen {shape : Shape} (s : Committed shape)
    (edges : List (List (KeccakState × KeccakState))) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : ℕ) : ZkComp (Option Proof) :=
  if shape.Valid then
    match Model.zkLevels shape.n shape.logInvRate with
    | [] => pure none
    | levels@(first :: _) => do
      let claim := s.claimAt point
      let (z0, z1) ← oodPointsWith zkCall shape s.commitment.root
      let seed ← claimSeedWith zkCall shape s.commitment claim
      let verifier := Model.verifyWhir shape s.commitment claim (z0, z1)
      let claims := [(point.toList, claim.value), (z0, s.commitment.oodValues.1),
        (z1, s.commitment.oodValues.2)]
      let prover := Model.Prover.proveWhir levels
        (Model.Prover.levelLanes first s.words.toArray s.randomness) claims coins
      match ← zkRunFrom (badBetas levels) fuel verifier (some prover) ⟨seed, [], none⟩ []
          [((s.tree, edges), shape.lanes)] with
      | none => pure none
      | some proof =>
        let roots := [(s.commitment.root, first.logDomain, shape.lanes, shape.lanes)]
        match ← LeanPcs.run zkCall verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
        | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
        | none => pure none
  else pure none

/-- **The real experiment as a game**. Its real game is `H_1` and its ideal game `H_2`. -/
def realZkGame (adversary : ZeroKnowledgeAdversary) : ZkComp Bool := do
  let (⟨choice, _⟩, state) ← toZkComp adversary.chooseWords
  let r ← toZkComp (Model.Prover.sampleCommitRandomness choice.shape).toComp
  let commit ← zkCommit choice.shape choice.words r
  let (point, state) ←
    toZkComp (adversary.choosePoint choice state (commit.map (·.1.commitment)))
  let proof ← match commit with
    | none => pure none
    | some (committed, edges) => do
      let coins ← toZkComp (Model.Prover.sampleProveRandomness choice.shape).toComp
      zkOpen committed edges point coins (2 ^ 25)
  toZkComp (adversary.distinguish state proof)

/-- **The hybrid on the words** (`H_3`), the ideal experiment with the simulator's `root` and its
opening on the adversary's words. -/
noncomputable def wordsExperiment (adversary : ZeroKnowledgeAdversary) :
    Rpm.ProgrammingComp Bool := do
  let (⟨choice, _⟩, state) ← adversary.chooseWords.toProgrammingComp
  let (root, s) ← labelRoot choice.shape
  let (z0, z1) ← (oodPointsWith Rpm.queryPermutation choice.shape root).toProgrammingComp
  let f := choice.words.toList.map ofK
  let commitment : Commitment := ⟨root, multilinearEval f z0, multilinearEval f z1⟩
  let (point, state) ← (adversary.choosePoint choice state (some commitment)).toProgrammingComp
  let proof ← labelOpenOn choice.shape (fun _ ↦ choice.words) s commitment
    (choice.claimAt point)
  (adversary.distinguish state proof).toProgrammingComp

/-! ## The real game in VCVio -/

/-- `toZkComp` of a bind is the bind of `toZkComp`. -/
theorem toZkComp_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    toZkComp (c >>= f) = toZkComp c >>= fun a ↦ toZkComp (f a) := by
  simp [toZkComp]

/-- The statement's run of a game is `realGame` of the game. -/
private theorem pr_run_toZkComp {β : Type} (game : Rpm.Comp β) (p : β → Prop) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run game) p) = Pr{let a ← realGame (toZkComp game)}[p a] := by
  rw [Rpm.Pr_run]
  congr 1
  rw [runWithRandomPermutation, RpmVcv.realGame, Rpm.toOracleComp, toZkComp,
    Rpm.Free.map_interp _ (simulateQ lazyRandomPermutationOracles) (fun _ ↦ simulateQ_pure _ _)
      (fun _ _ ↦ simulateQ_bind _ _ _),
    Rpm.Free.map_interp _ (simulateQ realImpl) (fun _ ↦ simulateQ_pure _ _)
      (fun _ _ ↦ simulateQ_bind _ _ _)]
  have h : (fun q ↦ simulateQ lazyRandomPermutationOracles (Rpm.askOracle q)) =
      fun q ↦ simulateQ realImpl (zkOfQuery q) := by
    funext q
    rcases q with n | x | y <;> rfl
  rw [h]

/-- The real game's oracles as calls. A tree call is a call and an installation succeeds. -/
private def realize : QueryImpl (edgeSpec KeccakState) ZkComp
  | .reserve x => zkCall x
  | .install _ _ => pure true
  | op => zkAsk op

private theorem realGame_realize {α : Type} (g : ZkComp α) :
    realGame (simulateQ realize g) = realGame g := by
  rw [RpmVcv.realGame, RpmVcv.realGame, ← QueryImpl.simulateQ_compose]
  congr 2
  funext op
  rcases op with n | q | x | ⟨x, y⟩ <;> simp [realize, zkAsk, zkCall, RpmVcv.realImpl]

/-! ## Monad morphisms -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (F : KeccakState → m KeccakState)

include hpure hbind

private theorem duplex_natural (sp : Sponge) :
    φ (duplex F sp) = duplex (fun x ↦ φ (F x)) sp := by
  simp only [duplex, hbind, hpure]

/-- A map `φ` of monads that keeps `pure` and bind commutes with `Compile.absorb`: an absorption
over the permutation `F` mapped by `φ` is an absorption over `φ ∘ F`. -/
theorem absorb_natural (sp : Sponge) (x : E) (t : ℕ) :
    φ (Compile.absorb F sp x t) = Compile.absorb (fun x ↦ φ (F x)) sp x t := by
  unfold Compile.absorb
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

/-- A map `φ` of monads that keeps `pure` and bind commutes with `squeeze`: a squeeze over the
permutation `F` mapped by `φ` is a squeeze over `φ ∘ F`. -/
theorem squeeze_natural (sp : Sponge) :
    φ (squeeze F sp) = squeeze (fun x ↦ φ (F x)) sp := by
  unfold squeeze
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

/-- A map `φ` of monads that keeps `pure` and bind commutes with `absorbNonce`: the absorption of a
nonce over the permutation `F` mapped by `φ` is the absorption of a nonce over `φ ∘ F`. -/
theorem absorbNonce_natural (sp : Sponge) (nonce : E) :
    φ (absorbNonce F sp nonce) = absorbNonce (fun x ↦ φ (F x)) sp nonce := by
  simp only [absorbNonce, hbind, hpure, absorb_natural φ hpure hbind,
    duplex_natural φ hpure hbind]

private theorem searchM_natural (bits : ℕ) (sp : Sponge) : ∀ (k count : ℕ),
    φ (searchM F bits sp k count) = searchM (fun x ↦ φ (F x)) bits sp k count
  | _, 0 => hpure _
  | k, count + 1 => by
    simp only [searchM, hbind, absorbNonce_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · exact searchM_natural bits sp (k + 1) count

/-- A map `φ` of monads that keeps `pure` and bind commutes with `findNonceM`: the search of a nonce
over the permutation `F` mapped by `φ` is the search of a nonce over `φ ∘ F`. -/
theorem findNonceM_natural (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    φ (findNonceM F bits sp fuel) = findNonceM (fun x ↦ φ (F x)) bits sp fuel :=
  searchM_natural φ hpure hbind F bits sp 0 fuel

/-- A map `φ` of monads that keeps `pure` and bind commutes with `claimSeedWith`: the seed of a
claim over the permutation `F` mapped by `φ` is the seed of a claim over `φ ∘ F`. -/
theorem claimSeedWith_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    φ (claimSeedWith F shape commitment claim) =
      claimSeedWith (fun x ↦ φ (F x)) shape commitment claim := by
  simp only [claimSeedWith, claimIvWith, hbind, keccak256With_natural φ hpure hbind]

variable [LawfulMonad m] [LawfulMonad n]

theorem arrayMapM_natural {α β : Type} (f : α → m β) (xs : Array α) :
    φ (xs.mapM f) = xs.mapM fun a ↦ φ (f a) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList,
    HashSig.OverPermutation.map_natural φ hpure hbind,
    HashSig.OverPermutation.mapM_natural φ hpure hbind]

/-- A map `φ` of monads that keeps `pure` and bind commutes with `levelsM`: the levels of a tree
over the permutation `F` mapped by `φ` is the levels of a tree over `φ ∘ F`. -/
theorem levelsM_natural : ∀ (k : ℕ) (level : Array Digest256),
    φ (levelsM F k level) = levelsM (fun x ↦ φ (F x)) k level
  | 0, _ => hpure _
  | k + 1, level => by
    simp only [levelsM, parentsM, hbind, hpure, arrayMapM_natural φ hpure hbind,
      keccak256With_natural φ hpure hbind, levelsM_natural k]

theorem buildTreeM_natural (height : ℕ) (word : Word) :
    φ (buildTreeM F height word) = buildTreeM (fun x ↦ φ (F x)) height word := by
  simp only [buildTreeM, leafDigestsM, hbind, hpure, arrayMapM_natural φ hpure hbind,
    keccak256With_natural φ hpure hbind, levelsM_natural φ hpure hbind]

theorem runFrom_natural (fuel : ℕ) {α β : Type} (P : PcsProgram α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × ℕ)),
      φ (LeanPcs.Prover.runFrom F fuel P S sp cs) =
        LeanPcs.Prover.runFrom (fun x ↦ φ (F x)) fuel P S sp cs := by
  induction P with
  | ret a => intros; exact hpure _
  | fail => intros; exact hpure _
  | read k ih =>
    intro S sp cs
    simp only [LeanPcs.Prover.runFrom, hbind, hpure, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp cs
    simp only [LeanPcs.Prover.runFrom, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [LeanPcs.Prover.runFrom, hbind, findNonceM_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, hpure, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w row k ih =>
    intro S sp cs
    simp only [LeanPcs.Prover.runFrom, hbind, hpure, buildTreeM_natural φ hpure hbind,
      absorb_natural φ hpure hbind, ih]
  | query i ps c k ih =>
    intro S sp cs
    simp only [LeanPcs.Prover.runFrom]
    split
    · exact hpure _
    · simp only [hbind, hpure, ih]

private theorem openWith_natural (root : Digest256) (height width row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    φ (LeanPcs.openWith F root height width row complete ps bytes) =
      LeanPcs.openWith (fun x ↦ φ (F x)) root height width row complete ps bytes := by
  simp only [LeanPcs.openWith, climbLevels_eq_withHash]
  split
  · exact hpure _
  · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
      climbLevelsWithHash_natural φ hpure hbind, keccak256With_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

/-- A map `φ` of monads that keeps `pure` and bind commutes with `run`: the replay of a program
over the permutation `F` mapped by `φ` is the replay of a program over `φ ∘ F`. -/
theorem run_natural {α : Type} (P : PcsProgram α) :
    ∀ s : VerifierProgramState, φ (LeanPcs.run F P s) = LeanPcs.run (fun x ↦ φ (F x)) P s := by
  induction P with
  | ret a => intro s; exact hpure _
  | fail => intro s; exact hpure _
  | read k ih =>
    intro s
    simp only [LeanPcs.run]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | sample k ih =>
    intro s
    simp only [LeanPcs.run, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro s
    simp only [LeanPcs.run]
    split
    · simp only [hbind, absorbNonce_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _
      · exact hpure _
    · exact hpure _
  | commit height width row k ih =>
    intro s
    simp only [LeanPcs.run]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | query i ps c k ih =>
    intro s
    simp only [LeanPcs.run]
    split
    · simp only [hbind, openWith_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _
      · exact hpure _
    · exact hpure _

/-- A map `φ` of monads that keeps `pure` and bind commutes with `oodPointsWith`: the out-of-domain
points of a root over the permutation `F` mapped by `φ` are the out-of-domain points of a root over
`φ ∘ F`. -/
theorem oodPointsWith_natural (shape : Shape) (root : Digest256) :
    φ (oodPointsWith F shape root) =
      oodPointsWith (fun x ↦ φ (F x)) shape root := by
  simp only [oodPointsWith, hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
    keccak256With_natural φ hpure hbind]

theorem commit_natural (shape : Shape) (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) :
    φ (Model.Prover.commit F shape words r) =
      Model.Prover.commit (fun x ↦ φ (F x)) shape words r := by
  by_cases hv : shape.Valid
  · rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
    · simp only [Model.Prover.commit, hv, hl, ↓reduceIte, hpure]
    · simp only [Model.Prover.commit, hv, hl, ↓reduceIte, hbind, hpure,
        buildTreeM_natural φ hpure hbind, oodPointsWith_natural φ hpure hbind]
  · simp only [Model.Prover.commit, hv, ↓reduceIte, hpure]

end Natural

/-! ## The run up to its stop -/

/-- What is left of a run at its stop, with the verifier's program, the prover's program, the
sponge, the trees, and the bytes before and after what the rest of the run sends. -/
private abbrev Rest (α β : Type) : Type :=
  PcsProgram α × Option (Script β) × Sponge × List (Tree × ℕ) × Bytes × Bytes

/-- `bytes` before the proof of a run or of its rest. -/
private def addFront {α β : Type} (bytes : Bytes) :
    Option Bytes ⊕ Rest α β → Option Bytes ⊕ Rest α β
  | .inl b => .inl (b.map (bytes ++ ·))
  | .inr (P, S, sp, cs, pre, suf) => .inr (P, S, sp, cs, bytes ++ pre, suf)

/-- `bytes` after the proof of a run or of its rest. -/
private def addBack {α β : Type} (bytes : Bytes) :
    Option Bytes ⊕ Rest α β → Option Bytes ⊕ Rest α β
  | .inl b => .inl (b.map (· ++ bytes))
  | .inr (P, S, sp, cs, pre, suf) => .inr (P, S, sp, cs, pre, suf ++ bytes)

section Split

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **`runFrom` up to its stop**. It gives the proof if `stop` never holds at the challenges
sampled so far, else what is left of the run at the first challenge where it holds. -/
private def splitRun (stop : List E → Bool) (fuel : ℕ) {α β : Type} :
    PcsProgram α → Option (Script β) → Sponge → List E → List (Tree × ℕ) →
      m (Option Bytes ⊕ Rest α β)
  | .ret _, _, _, _, _ => pure (.inl (some []))
  | .fail, _, _, _, _ => pure (.inl (some []))
  | .read k, S, sp, samples, cs => do
    let sp' ← Compile.absorb F sp (Script.msgOf S) dsObserve
    addFront (Script.msgOf S).toBytes <$>
      splitRun stop fuel (k (Script.msgOf S)) (Script.afterSend S) sp' samples cs
  | .sample k, S, sp, samples, cs => do
    let r ← squeeze F sp
    if stop (samples ++ [r.1]) then pure (.inr (k r.1, Script.afterSample r.1 S, r.2, cs, [], []))
    else splitRun stop fuel (k r.1) (Script.afterSample r.1 S) r.2 (samples ++ [r.1]) cs
  | .grind bits k, S, sp, samples, cs => do
    match ← findNonceM F bits sp fuel with
    | none => pure (.inl none)
    | some n => do
      let r ← absorbNonce F sp n
      addFront n.toBytes <$> splitRun stop fuel k (Script.afterGrind S) r.2 samples cs
  | .commit ht _ row k, S, sp, samples, cs => do
    let tree ← buildTreeM F ht (Script.wordOf S)
    let sp0 ← Compile.absorb F sp (digestHalves tree.root).1 dsObserve
    let sp1 ← Compile.absorb F sp0 (digestHalves tree.root).2 dsObserve
    addFront (digestBytes tree.root) <$>
      splitRun stop fuel k (Script.afterCommit S) sp1 samples (cs ++ [(tree, row)])
  | .query i ps _ k, S, sp, samples, cs => match cs[i]? with
    | none => pure (.inl (some []))
    | some (tree, row) => do
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      let rowTree := { tree with word := fun q ↦ (tree.word q).take row }
      addBack (rowTree.openingBytes row ps) <$>
        splitRun stop fuel (k rows) (Script.afterQuery rows S) sp samples cs

/-- The rest of a run, then its bytes, or the proof of a run that did not stop. -/
private def joinRest (fuel : ℕ) {α β : Type} : Option Bytes ⊕ Rest α β → m (Option Bytes)
  | .inl b => pure b
  | .inr (P, S, sp, cs, pre, suf) =>
    Option.map (fun x ↦ pre ++ x ++ suf) <$> LeanPcs.Prover.runFrom F fuel P S sp cs

variable [LawfulMonad m]

private theorem joinRest_addFront (fuel : ℕ) {α β : Type} (bytes : Bytes)
    (r : Option Bytes ⊕ Rest α β) :
    joinRest F fuel (addFront bytes r) = Option.map (bytes ++ ·) <$> joinRest F fuel r := by
  rcases r with b | ⟨P, S, sp, cs, pre, suf⟩
  · simp [joinRest, addFront]
  · simp only [joinRest, addFront, Functor.map_map, Option.map_map]
    congr 2
    funext x
    simp

private theorem joinRest_addBack (fuel : ℕ) {α β : Type} (bytes : Bytes)
    (r : Option Bytes ⊕ Rest α β) :
    joinRest F fuel (addBack bytes r) = Option.map (· ++ bytes) <$> joinRest F fuel r := by
  rcases r with b | ⟨P, S, sp, cs, pre, suf⟩
  · simp [joinRest, addBack]
  · simp only [joinRest, addBack, Functor.map_map, Option.map_map]
    congr 2
    funext x
    simp

/-- **A run is its run up to the stop, then the rest.** -/
private theorem runFrom_eq_splitRun (stop : List E → Bool) (fuel : ℕ) {α β : Type}
    (P : PcsProgram α) : ∀ (S : Option (Script β)) (sp : Sponge) (samples : List E)
      (cs : List (Tree × ℕ)),
      LeanPcs.Prover.runFrom F fuel P S sp cs =
        splitRun F stop fuel P S sp samples cs >>= joinRest F fuel := by
  induction P with
  | ret a => intros; simp [LeanPcs.Prover.runFrom, splitRun, joinRest]
  | fail => intros; simp [LeanPcs.Prover.runFrom, splitRun, joinRest]
  | read k ih =>
    intro S sp samples cs
    simp only [LeanPcs.Prover.runFrom, splitRun, bind_assoc]
    refine bind_congr fun sp' ↦ ?_
    simp only [ih _ _ _ samples, bind_map_left, joinRest_addFront, bind_pure_comp, map_bind]
  | sample k ih =>
    intro S sp samples cs
    simp only [LeanPcs.Prover.runFrom, splitRun, bind_assoc]
    refine bind_congr fun r ↦ ?_
    split
    · simp [joinRest]
    · exact ih _ _ _ _ _
  | grind bits k ih =>
    intro S sp samples cs
    simp only [LeanPcs.Prover.runFrom, splitRun, bind_assoc]
    refine bind_congr fun r ↦ ?_
    split
    · simp [joinRest]
    · simp only [bind_assoc]
      refine bind_congr fun r' ↦ ?_
      simp only [ih _ _ samples, bind_map_left, joinRest_addFront, bind_pure_comp, map_bind]
  | commit ht w row k ih =>
    intro S sp samples cs
    simp only [LeanPcs.Prover.runFrom, splitRun, bind_assoc]
    refine bind_congr fun t ↦ bind_congr fun sp0 ↦ bind_congr fun sp1 ↦ ?_
    simp only [ih _ _ samples, bind_map_left, joinRest_addFront, bind_pure_comp, map_bind]
  | query i ps c k ih =>
    intro S sp samples cs
    rcases h : cs[i]? with _ | ⟨tree, row⟩
    · simp [LeanPcs.Prover.runFrom, splitRun, h, joinRest]
    · simp only [LeanPcs.Prover.runFrom, splitRun, h, ih _ _ _ samples, bind_map_left,
        joinRest_addBack,
        bind_pure_comp, map_bind]

end Split

/-! ## The replay of a run that stopped -/

section Replay

variable {α : Type} (bad : α → Prop)

/-- **Every result of the program is bad**, whatever it reads, samples and opens. -/
private def Doomed : PcsProgram α → Prop
  | .ret a => bad a
  | .fail => True
  | .read k => ∀ x, Doomed (k x)
  | .sample k => ∀ c, Doomed (k c)
  | .grind _ k => Doomed k
  | .commit _ _ _ k => Doomed k
  | .query _ _ _ k => ∀ rows, Doomed (k rows)

/-- **The program is doomed from the first challenges where `stop` holds**, `stop` read on the
challenges sampled from here. -/
private def Watch : (List E → Bool) → PcsProgram α → Prop
  | _, .ret _ => True
  | _, .fail => True
  | stop, .read k => ∀ x, Watch stop (k x)
  | stop, .sample k => ∀ c,
    if stop [c] then Doomed bad (k c) else Watch (fun t ↦ stop (c :: t)) (k c)
  | stop, .grind _ k => Watch stop k
  | stop, .commit _ _ _ k => Watch stop k
  | stop, .query _ _ _ k => ∀ rows, Watch stop (k rows)

end Replay

/-- **Two programs make the same moves** until one fails, whatever they read, sample and open. -/
private def Alike {α : Type} : PcsProgram α → PcsProgram α → Prop
  | _, .fail => True
  | .fail, _ => True
  | .ret _, .ret _ => True
  | .read k, .read k' => ∀ x, Alike (k x) (k' x)
  | .sample k, .sample k' => ∀ c, Alike (k c) (k' c)
  | .grind _ k, .grind _ k' => Alike k k'
  | .commit _ _ _ k, .commit _ _ _ k' => Alike k k'
  | .query _ _ _ k, .query _ _ _ k' => ∀ rows rows', Alike (k rows) (k' rows')
  | _, _ => False

private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

private theorem takeScalar_of_prefix {p rest Z : Bytes} {x y : E} (hp : p <+: y.toBytes ++ Z)
    (h : takeScalar p = some (x, rest)) : x = y ∧ rest <+: Z := by
  obtain ⟨pre, hpre, rfl⟩ := takeScalar_eq_some h
  obtain ⟨pre', hpre', hy⟩ := takeScalar_eq_some (takeScalar_toBytes_append y [])
  rw [List.append_nil, List.append_nil] at hy
  have hlen : y.toBytes.length = pre.length := by rw [hy, hpre', hpre]
  have h1 := (List.prefix_append pre rest).trans hp
  rw [List.prefix_iff_eq_take, ← hlen, List.take_left] at h1
  subst h1
  rw [takeScalar_toBytes_append] at h
  exact ⟨(Prod.mk.inj (Option.some.inj h)).1.symm, (List.prefix_append_right_inj _).mp hp⟩

private theorem takeDigest_of_prefix {p rest Z : Bytes} {x y : Digest256}
    (hp : p <+: digestBytes y ++ Z) (h : takeDigest p = some (x, rest)) : x = y ∧ rest <+: Z := by
  obtain ⟨pre, hpre, rfl⟩ := takeDigest_eq_some h
  have h1 := (List.prefix_append pre rest).trans hp
  rw [List.prefix_iff_eq_take, hpre, ← digestBytes_length y, List.take_left] at h1
  subst h1
  rw [takeDigest_digestBytes_append] at h
  exact ⟨(Prod.mk.inj (Option.some.inj h)).1.symm, (List.prefix_append_right_inj _).mp hp⟩

private theorem climbLevelsWithHash_id_frame (H : Bytes → Id Digest256) :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) {bytes rest : Bytes}
      {levels : List (List (ℕ × Digest256 × Digest256))} {top : List (ℕ × Digest256)},
      climbLevelsWithHash (m := Id) H height nodes bytes = some (levels, top, rest) →
        ∃ post, bytes = rest ++ post
  | 0, nodes, bytes, rest, levels, top, h => by
    have h' : some ([], nodes, bytes) = some (levels, top, rest) := h
    cases h'
    exact ⟨[], by simp⟩
  | height + 1, nodes, bytes, rest, levels, top, h => by
    rw [climbLevelsWithHash_succ_id] at h
    split at h
    · cases h
    · rename_i pairs b0 hp
      split at h
      · cases h
      · rename_i levels' top' b1 hc
        obtain rfl : b1 = rest := (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).2
        obtain ⟨p1, rfl⟩ := climbLevelsWithHash_id_frame H height _ hc
        obtain ⟨-, p0, hb⟩ := pairUp_prefix nodes bytes hp
        exact ⟨p1 ++ p0, by rw [hb, List.append_assoc]⟩

private theorem leaves_frame {width row : ℕ} {complete : ℕ → List K → List K} :
    ∀ (qs : List ℕ) (acc : List (ℕ × List K)) (bytes : Bytes) {res : List (ℕ × List K)}
      {rest : Bytes},
    qs.foldlM (m := Option) (init := (acc, bytes)) (fun (acc, bytes) q ↦
      (takeRowBack row bytes).map fun (words, bytes) ↦
        (acc ++ [(q, complete q (List.replicate (width - row) 0 ++ words))], bytes)) =
        some (res, rest) → ∃ post, bytes = rest ++ post
  | [], acc, bytes, res, rest, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨[], by simp⟩
  | q :: qs, acc, bytes, res, rest, h => by
    rw [List.foldlM_cons] at h
    rcases hrow : takeRowBack row bytes with _ | ⟨words, b0⟩
    · simp [hrow, Bind.bind] at h
    simp only [hrow, Option.map_some, Bind.bind, Option.bind_some] at h
    obtain ⟨p1, rfl⟩ := leaves_frame qs _ b0 h
    obtain ⟨-, p0, -, hb, -⟩ := takeRowBack_eq_some hrow
    exact ⟨p1 ++ p0, by rw [hb, List.append_assoc]⟩

/-- **An opening reads from the back of the bytes** in `Id`: what is left is a prefix. -/
private theorem openWith_id_frame (ψ : KeccakState → Id KeccakState) {root : Digest256}
    {height width row : ℕ} {complete : ℕ → List K → List K} {ps : List ℕ} {bytes : Bytes}
    {ops : List Opening} {rest : Bytes}
    (h : LeanPcs.openWith ψ root height width row complete ps bytes = some (ops, rest)) :
    ∃ post, bytes = rest ++ post := by
  simp only [LeanPcs.openWith, climbLevels_eq_withHash] at h
  split at h
  · cases h
  · rename_i leaves b1 hl
    obtain ⟨p1, rfl⟩ := leaves_frame _ _ _ hl
    change (match climbLevelsWithHash (m := Id) (KeccakHash.keccak256With ψ) height
      (Id.run (List.mapM _ leaves)) b1 with
      | none => (none : Option (List Opening × Bytes))
      | some (levels, top, b2) => _) = _ at h
    split at h
    · cases h
    · rename_i levels top b2 hc
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨p2, rfl⟩ := climbLevelsWithHash_id_frame _ height _ hc
        exact ⟨p2 ++ p1, by rw [List.append_assoc]⟩
      · cases h

private theorem run_of_doomed (ψ : KeccakState → Id KeccakState) {α : Type} {bad : α → Prop} :
    ∀ (Q : PcsProgram α), Doomed bad Q → ∀ (st : VerifierProgramState) a st',
      LeanPcs.run ψ Q st = some (a, st') → bad a := by
  intro Q
  induction Q with
  | ret a => intro h st a' st' hr; cases hr; exact h
  | fail => intro _ st a st' hr; cases hr
  | read k ih =>
    intro h st a st' hr
    simp only [LeanPcs.run] at hr
    split at hr
    · exact ih _ (h _) _ _ _ hr
    · cases hr
  | sample k ih =>
    intro h st a st' hr
    exact ih _ (h _) _ _ _ hr
  | grind bits k ih =>
    intro h st a st' hr
    simp only [LeanPcs.run, id_bind] at hr
    split at hr
    · split at hr
      · exact ih h _ _ _ hr
      · cases hr
    · cases hr
  | commit ht w row k ih =>
    intro h st a st' hr
    simp only [LeanPcs.run] at hr
    split at hr
    · exact ih h _ _ _ hr
    · cases hr
  | query i ps c k ih =>
    intro h st a st' hr
    simp only [LeanPcs.run, id_bind] at hr
    split at hr
    · split at hr
      · exact ih _ (h _) _ _ _ hr
      · cases hr
    · cases hr

/-- **The replay of a run that stopped is doomed** in `Id`. The run of `P` stops and its rest
gives the bytes `b`. A replay of a program `Q` of the same moves on a prefix of `b` from the same
sponge fails or reads the same challenges up to the stop, from where `Q` is doomed. -/
private theorem run_of_splitRun (ψ : KeccakState → Id KeccakState) (stop : List E → Bool) (fuel : ℕ)
    {α β : Type} {bad : α → Prop} (P : PcsProgram α) :
    ∀ (Q : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (samples : List E)
      (cs : List (Tree × ℕ)) (rest : Rest α β) (b X : Bytes) (st : VerifierProgramState) a st',
      Alike P Q → Watch bad (fun t ↦ stop (samples ++ t)) Q → st.sponge = sp →
      splitRun ψ stop fuel P S sp samples cs = .inr rest →
      joinRest ψ fuel (.inr rest) = some b → st.proof <+: b ++ X →
      LeanPcs.run ψ Q st = some (a, st') → bad a := by
  induction P with
  | ret a => intro Q S sp samples cs rest b X st a st' _ _ _ hs; cases hs
  | fail => intro Q S sp samples cs rest b X st a st' _ _ _ hs; cases hs
  | read k ih =>
    intro Q S sp samples cs rest b X st a st' hQ hW hsp hs hb hp hr
    cases Q with
    | fail => cases hr
    | read k' =>
      simp only [splitRun, id_bind] at hs
      generalize hR : splitRun ψ stop fuel (k (Script.msgOf S)) (Script.afterSend S)
        (Compile.absorb ψ sp (Script.msgOf S) dsObserve) samples cs = r at hs
      rcases r with _ | R
      · cases hs
      have hs' : addFront (Script.msgOf S).toBytes (.inr R) = .inr rest := hs
      rw [← hs', joinRest_addFront] at hb
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      simp only [LeanPcs.run] at hr
      split at hr
      · rename_i x r0 hx hg
        rw [List.append_assoc] at hp
        obtain ⟨rfl, hr0⟩ := takeScalar_of_prefix hp hx
        exact ih _ (k' _) _ (Compile.absorb ψ sp (Script.msgOf S) dsObserve) _ _ R b' X _ a st'
          (hQ _) (hW _) (by rw [hsp]) hR hb' hr0 hr
      · cases hr
    | _ => exact hQ.elim
  | sample k ih =>
    intro Q S sp samples cs rest b X st a st' hQ hW hsp hs hb hp hr
    cases Q with
    | fail => cases hr
    | sample k' =>
      simp only [splitRun, id_bind] at hs
      simp only [LeanPcs.run, id_bind, hsp] at hr
      have hW' := hW (squeeze ψ sp).1
      split at hs
      · rename_i hstop
        simp only [hstop, ↓reduceIte] at hW'
        exact run_of_doomed ψ _ hW' _ _ _ hr
      · rename_i hstop
        simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hW'
        refine ih _ (k' _) _ _ (samples ++ [(squeeze ψ sp).1]) _ _ b X
          { st with sponge := (squeeze ψ sp).2 } a st' (hQ _) ?_ rfl hs hb hp hr
        simpa only [List.append_assoc, List.singleton_append] using hW'
    | _ => exact hQ.elim
  | grind bits k ih =>
    intro Q S sp samples cs rest b X st a st' hQ hW hsp hs hb hp hr
    cases Q with
    | fail => cases hr
    | grind bits' k' =>
      rcases hn : (findNonceM ψ bits sp fuel : Option E) with _ | n
      · simp only [splitRun, id_bind, hn] at hs
        cases hs
      simp only [splitRun, id_bind, hn] at hs
      generalize hR : splitRun ψ stop fuel k (Script.afterGrind S) (absorbNonce ψ sp n).2 samples cs
        = r at hs
      rcases r with _ | R
      · cases hs
      have hs' : addFront n.toBytes (.inr R) = .inr rest := hs
      rw [← hs', joinRest_addFront] at hb
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      simp only [LeanPcs.run, id_bind] at hr
      split at hr
      · rename_i x r0 hx hg
        rw [List.append_assoc] at hp
        obtain ⟨hxn, hr0⟩ := takeScalar_of_prefix hp hx
        rw [hxn, hsp] at hr
        split at hr
        · exact ih _ _ (absorbNonce ψ sp n).2 _ _ R b' X _ a st' hQ hW rfl hR hb' hr0 hr
        · cases hr
      · cases hr
    | _ => exact hQ.elim
  | commit ht w row k ih =>
    intro Q S sp samples cs rest b X st a st' hQ hW hsp hs hb hp hr
    cases Q with
    | fail => cases hr
    | commit ht' w' row' k' =>
      simp only [splitRun, id_bind] at hs
      generalize hT : buildTreeM ψ ht (Script.wordOf S) = tree at hs
      generalize hR : splitRun ψ stop fuel k (Script.afterCommit S) _ samples _ = r at hs
      rcases r with _ | R
      · cases hs
      have hs' : addFront (digestBytes tree.root) (.inr R) = .inr rest := hs
      rw [← hs', joinRest_addFront] at hb
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      simp only [LeanPcs.run, id_bind] at hr
      split at hr
      · rename_i x0 r0 hx0 hg
        rw [List.append_assoc] at hp
        obtain ⟨rfl, hr0⟩ := takeDigest_of_prefix hp hx0
        exact ih _ _ (Compile.absorb ψ (Compile.absorb ψ sp (digestHalves tree.root).1 dsObserve)
          (digestHalves tree.root).2 dsObserve) _ _ R b' X _ a st' hQ hW (by rw [hsp]) hR hb'
          hr0 hr
      · cases hr
    | _ => exact hQ.elim
  | query i ps c k ih =>
    intro Q S sp samples cs rest b X st a st' hQ hW hsp hs hb hp hr
    cases Q with
    | fail => cases hr
    | query i' ps' c' k' =>
      simp only [splitRun] at hs
      split at hs
      · cases hs
      rename_i tree row hi
      generalize hR : splitRun ψ stop fuel _ _ sp samples cs = r at hs
      rcases r with _ | R
      · cases hs
      have hs' : addBack ({ tree with word := fun q ↦ (tree.word q).take row }.openingBytes row ps)
        (.inr R) = .inr rest := hs
      rw [← hs', joinRest_addBack] at hb
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      simp only [LeanPcs.run, id_bind] at hr
      split at hr
      · split at hr
        · rename_i openings r0 ho
          obtain ⟨post, hpost⟩ := openWith_id_frame ψ ho
          have hr0 : r0 <+: b' ++
              ({ tree with word := fun q ↦ (tree.word q).take row }.openingBytes row ps ++ X) := by
            rw [← List.append_assoc]
            exact (List.prefix_append r0 post).trans (hpost ▸ hp)
          exact ih _ _ _ _ _ _ R b' _ _ a st' (hQ _ _) (hW _) (by exact hsp) hR hb' hr0 hr
        · cases hr
      · cases hr
    | _ => exact hQ.elim

/-! ## The moves of `verifyWhir` -/

/-- **Two stock programs make the same moves** until one fails, whatever they read, sample and
open. -/
private def StockAlike {α : Type} : VerifierProgram α → VerifierProgram α → Prop
  | _, .fail => True
  | .fail, _ => True
  | .ret _, .ret _ => True
  | .read k, .read k' => ∀ x, StockAlike (k x) (k' x)
  | .sample k, .sample k' => ∀ c, StockAlike (k c) (k' c)
  | .grind _ k, .grind _ k' => StockAlike k k'
  | .commit _ _ _ k, .commit _ _ _ k' => StockAlike k k'
  | .query _ _ k, .query _ _ k' => ∀ rows rows', StockAlike (k rows) (k' rows')
  | _, _ => False

private theorem stockAlike_fail {α : Type} (Q : VerifierProgram α) : StockAlike .fail Q := by
  cases Q <;> trivial

private theorem stockAlike_bind {α γ : Type} {P P' : VerifierProgram α}
    {f f' : α → VerifierProgram γ} (h : StockAlike P P') (hf : ∀ a a', StockAlike (f a) (f' a')) :
    StockAlike (P >>= f) (P' >>= f') := by
  show StockAlike (P.bind f) (P'.bind f')
  induction P generalizing P' with
  | ret a => cases P' <;> simp_all [StockAlike, VerifierProgram.bind]
  | fail => exact stockAlike_fail _
  | read k ih => cases P' <;> simp_all [StockAlike, VerifierProgram.bind]
  | sample k ih => cases P' <;> simp_all [StockAlike, VerifierProgram.bind]
  | grind b k ih => cases P' <;> simp_all [StockAlike, VerifierProgram.bind]
  | commit ht w r k ih => cases P' <;> simp_all [StockAlike, VerifierProgram.bind]
  | query i ps k ih => cases P' <;> simp_all [StockAlike, VerifierProgram.bind]

private theorem stockAlike_readScalars : ∀ n : ℕ,
    StockAlike (VerifierProgram.readScalars n) (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => stockAlike_bind (fun _ ↦ trivial) fun _ _ ↦
      stockAlike_bind (stockAlike_readScalars n) fun _ _ ↦ trivial

private theorem stockAlike_sampleChallenges : ∀ n : ℕ,
    StockAlike (VerifierProgram.sampleChallenges n) (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => stockAlike_bind (fun _ ↦ trivial) fun _ _ ↦
      stockAlike_bind (stockAlike_sampleChallenges n) fun _ _ ↦ trivial

/-- The proof of work reads no nonce at zero bits, else one grind. -/
theorem grindProofOfWork_eq (bits : ℕ) : VerifierProgram.grindProofOfWork bits =
    if bits = 0 then .ret () else .grind bits (.ret ()) := rfl

private theorem stockAlike_grind (bits : ℕ) :
    StockAlike (VerifierProgram.grindProofOfWork bits) (VerifierProgram.grindProofOfWork bits) := by
  rw [grindProofOfWork_eq]
  split <;> trivial

private theorem stockAlike_require (c c' : Prop) [Decidable c] [Decidable c'] :
    StockAlike (VerifierProgram.require c) (VerifierProgram.require c') := by
  unfold VerifierProgram.require
  split <;> split <;> trivial

private theorem stockAlike_sumcheck (count : ℕ) : ∀ (l : List (Option E)) (c c' : E),
    StockAlike (sumcheck c count l) (sumcheck c' count l)
  | [], _, _ => trivial
  | e :: l, c, c' => by
    refine stockAlike_bind ?_ fun _ _ ↦ stockAlike_bind (fun _ ↦ trivial) fun _ _ ↦
      stockAlike_bind (stockAlike_sumcheck count l _ _) fun _ _ ↦ ?_
    · cases e
      · exact stockAlike_bind (fun _ ↦ trivial) fun _ _ ↦
          stockAlike_bind (stockAlike_readScalars _) fun _ _ ↦ trivial
      · exact stockAlike_bind (stockAlike_readScalars _) fun _ _ ↦ trivial
    · trivial

private theorem stockAlike_sampleQueriesAux (depth : ℕ) : ∀ fuel remaining : ℕ,
    StockAlike (sampleQueriesAux depth fuel remaining) (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · trivial
    · exact stockAlike_bind (fun _ ↦ trivial) fun _ _ ↦
        stockAlike_bind (stockAlike_sampleQueriesAux depth fuel _) fun _ _ ↦ trivial

private theorem alike_lift {α : Type} (P : VerifierProgram α) :
    ∀ {P' : VerifierProgram α}, StockAlike P P' →
      Alike (PcsProgram.lift P) (PcsProgram.lift P') := by
  induction P with
  | fail => intro P' _; cases P' <;> trivial
  | ret a => intro P' h; cases P' <;> trivial
  | read k ih =>
    intro P' h; cases P' <;> first | trivial | exact fun x ↦ ih x (h x)
  | sample k ih =>
    intro P' h; cases P' <;> first | trivial | exact fun c ↦ ih c (h c)
  | grind b k ih => intro P' h; cases P' <;> first | trivial | exact ih h
  | commit ht w r k ih => intro P' h; cases P' <;> first | trivial | exact ih h
  | query i ps k ih =>
    intro P' h
    cases P' <;> first | trivial | exact fun rows rows' ↦ ih rows (h rows rows')

private theorem alike_fail {α : Type} (Q : PcsProgram α) : Alike .fail Q := by
  cases Q <;> trivial

private theorem alike_bind {α γ : Type} {P P' : PcsProgram α} {f f' : α → PcsProgram γ}
    (h : Alike P P') (hf : ∀ a a', Alike (f a) (f' a')) : Alike (P >>= f) (P' >>= f') := by
  show Alike (P.bind f) (P'.bind f')
  induction P generalizing P' with
  | ret a => cases P' <;> simp_all [Alike, PcsProgram.bind]
  | fail => exact alike_fail _
  | read k ih => cases P' <;> simp_all [Alike, PcsProgram.bind]
  | sample k ih => cases P' <;> simp_all [Alike, PcsProgram.bind]
  | grind b k ih => cases P' <;> simp_all [Alike, PcsProgram.bind]
  | commit ht w r k ih => cases P' <;> simp_all [Alike, PcsProgram.bind]
  | query i ps c k ih => cases P' <;> simp_all [Alike, PcsProgram.bind]

private theorem alike_rounds (level : Level) (claimOf claimOf' : E → Model.Claim) :
    Alike (Model.rounds level claimOf) (Model.rounds level claimOf') :=
  alike_bind (fun _ ↦ trivial) fun _ _ ↦ alike_bind (fun _ ↦ trivial) fun _ _ ↦
    alike_bind (alike_lift _ (stockAlike_sumcheck _ _ _ _)) fun ⟨_, _⟩ ⟨_, _⟩ ↦ trivial

private theorem alike_codeSwitch (index : ℕ) (level next : Level) (folded folded' : Model.Folded) :
    Alike (Model.codeSwitch index level next folded) (Model.codeSwitch index level next folded') :=
  alike_bind trivial fun _ _ ↦ alike_bind (alike_lift _ (stockAlike_sampleChallenges _)) fun _ _ ↦
    alike_bind (alike_lift _ (stockAlike_sampleChallenges _)) fun _ _ ↦
    alike_bind (fun _ ↦ trivial) fun _ _ ↦ alike_bind (alike_lift _ (stockAlike_grind _)) fun _ _ ↦
    alike_bind (alike_lift _ (stockAlike_sampleQueriesAux _ _ _)) fun _ _ ↦
    alike_bind (fun _ ↦ trivial) fun _ _ ↦ alike_bind (fun _ _ ↦ trivial) fun _ _ ↦ trivial

private theorem alike_baseCase (index : ℕ) (level : Level)
    (folded folded' : Model.Folded) :
    Alike (Model.baseCase index level folded) (Model.baseCase index level folded') :=
  alike_bind (fun _ ↦ trivial) fun _ _ ↦ alike_bind (fun _ ↦ trivial) fun _ _ ↦
    alike_bind (alike_lift _ (stockAlike_readScalars _)) fun _ _ ↦
    alike_bind (alike_lift _ (stockAlike_grind _)) fun _ _ ↦
    alike_bind (alike_lift _ (stockAlike_sampleQueriesAux _ _ _)) fun _ _ ↦
    alike_bind (alike_lift _ (stockAlike_sumcheck _ _ _ _)) fun ⟨_, _⟩ ⟨_, _⟩ ↦
    alike_bind (alike_lift _ (stockAlike_require _ _)) fun _ _ ↦
    alike_bind (fun _ _ ↦ trivial) fun _ _ ↦ trivial

private theorem alike_whirLevels :
    ∀ (index : ℕ) (levels : List Level) (claimOf claimOf' : E → Model.Claim),
    Alike (Model.whirLevels index levels claimOf) (Model.whirLevels index levels claimOf')
  | _, [], _, _ => by unfold Model.whirLevels; exact alike_fail _
  | index, [level], claimOf, claimOf' => by
    unfold Model.whirLevels
    exact alike_bind (alike_rounds _ _ _) fun _ _ ↦ alike_bind (alike_baseCase _ _ _ _)
      fun _ _ ↦ trivial
  | index, level :: next :: more, claimOf, claimOf' => by
    unfold Model.whirLevels
    exact alike_bind (alike_rounds _ _ _) fun _ _ ↦ alike_bind (alike_codeSwitch _ _ _ _ _)
      fun ⟨_, _⟩ ⟨_, _⟩ ↦ alike_bind (alike_whirLevels _ (next :: more) _ _)
      fun _ _ ↦ trivial

private theorem alike_verifyWhir (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (oodPoints : List E × List E) :
    Alike (Model.verifyWhir shape commitment claim oodPoints)
      (Model.verifyWhir shape commitment claim oodPoints) := by
  unfold Model.verifyWhir
  split
  · trivial
  · exact alike_whirLevels _ _ _ _

/-! ## The stop of `verifyWhir` -/

/-- **Each path of the stock program `P`**, its challenges `t` and its result `a`, has `R t a`. -/
private def StockPaths {α : Type} : VerifierProgram α → (List E → α → Prop) → Prop
  | .ret a, R => R [] a
  | .fail, _ => True
  | .read k, R => ∀ x, StockPaths (k x) R
  | .sample k, R => ∀ c, StockPaths (k c) fun t a ↦ R (c :: t) a
  | .grind _ k, R => StockPaths k R
  | .commit _ _ _ k, R => StockPaths k R
  | .query _ _ k, R => ∀ rows, StockPaths (k rows) R

private theorem stockPaths_mono {α : Type} (P : VerifierProgram α) :
    ∀ {R R' : List E → α → Prop}, StockPaths P R → (∀ t a, R t a → R' t a) → StockPaths P R' := by
  induction P with
  | ret a => exact fun h hR ↦ hR _ _ h
  | fail => exact fun _ _ ↦ trivial
  | read k ih => exact fun h hR x ↦ ih x (h x) hR
  | sample k ih => exact fun h hR c ↦ ih c (h c) fun t a ↦ hR (c :: t) a
  | grind b k ih => exact fun h hR ↦ ih h hR
  | commit ht w r k ih => exact fun h hR ↦ ih h hR
  | query i ps k ih => exact fun h hR rows ↦ ih rows (h rows) hR

private theorem stockPaths_bind {α γ : Type} (P : VerifierProgram α) :
    ∀ {f : α → VerifierProgram γ} {R : List E → γ → Prop},
      StockPaths P (fun t a ↦ StockPaths (f a) fun u b ↦ R (t ++ u) b) →
        StockPaths (P >>= f) R := by
  show ∀ {f : α → VerifierProgram γ} {R : List E → γ → Prop}, _ → StockPaths (P.bind f) R
  induction P with
  | ret a => exact fun h ↦ h
  | fail => exact fun _ ↦ trivial
  | read k ih => exact fun h x ↦ ih x (h x)
  | sample k ih => exact fun h c ↦ ih c (h c)
  | grind b k ih => exact fun h ↦ ih h
  | commit ht w r k ih => exact fun h ↦ ih h
  | query i ps k ih => exact fun h rows ↦ ih rows (h rows)

@[simp] private theorem stockPaths_pure {α : Type} (a : α) (R : List E → α → Prop) :
    StockPaths (pure a : VerifierProgram α) R ↔ R [] a := Iff.rfl

private theorem stockPaths_sampleChallenges : ∀ n : ℕ,
    StockPaths (VerifierProgram.sampleChallenges n) fun t a ↦ t = a ∧ t.length = n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => stockPaths_bind _ fun c ↦ stockPaths_bind _ (stockPaths_mono _
      (stockPaths_sampleChallenges n) fun t a ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [h2]⟩)

private theorem stockPaths_readScalars :
    ∀ n : ℕ, StockPaths (VerifierProgram.readScalars n) fun t _ ↦ t.length = 0
  | 0 => rfl
  | n + 1 => stockPaths_bind _ fun _ ↦ stockPaths_bind _ (stockPaths_mono _
      (stockPaths_readScalars n) fun t _ h ↦ by simpa using h)

private theorem stockPaths_grind (bits : ℕ) :
    StockPaths (VerifierProgram.grindProofOfWork bits) fun t _ ↦ t.length = 0 := by
  rw [grindProofOfWork_eq]
  split <;> rfl

private theorem stockPaths_sumcheck (count : ℕ) : ∀ (l : List (Option E)) (c : E),
    StockPaths (sumcheck c count l) fun t _ ↦ t.length = l.length
  | [], _ => rfl
  | e :: l, c => by
    refine stockPaths_bind _ (stockPaths_mono _ ?_ fun t _ (ht : t.length = 0) ↦
      stockPaths_bind _ fun c' ↦
      stockPaths_bind _ (stockPaths_mono _ (stockPaths_sumcheck count l _) fun u _ hu ↦ ?_))
    · cases e
      · exact stockPaths_bind _ fun _ ↦ stockPaths_bind _ (stockPaths_mono _
          (stockPaths_readScalars _) fun t _ ht ↦ by simp [ht])
      · exact stockPaths_bind _ (stockPaths_mono _ (stockPaths_readScalars _) fun t _ ht ↦
          by simp [ht])
    · simp [ht, hu]

private theorem stockPaths_sampleQueriesAux (depth : ℕ) : ∀ fuel remaining : ℕ,
    StockPaths (sampleQueriesAux depth fuel remaining) fun t _ ↦
      t.length = queryCoins depth fuel remaining
  | 0, _ => rfl
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · simp [queryCoins, *]
    · refine stockPaths_bind _ fun c ↦ stockPaths_bind _ (stockPaths_mono _
        (stockPaths_sampleQueriesAux depth fuel _) fun t _ ht ↦ ?_)
      simp [queryCoins, *]

/-- **Each path of `P`**, its challenges `t` and its result `a`, has `R t a`. -/
private def Paths {α : Type} : PcsProgram α → (List E → α → Prop) → Prop
  | .ret a, R => R [] a
  | .fail, _ => True
  | .read k, R => ∀ x, Paths (k x) R
  | .sample k, R => ∀ c, Paths (k c) fun t a ↦ R (c :: t) a
  | .grind _ k, R => Paths k R
  | .commit _ _ _ k, R => Paths k R
  | .query _ _ _ k, R => ∀ rows, Paths (k rows) R

private theorem paths_lift {α : Type} (P : VerifierProgram α) :
    ∀ {R : List E → α → Prop}, StockPaths P R → Paths (PcsProgram.lift P) R := by
  induction P with
  | ret a => exact fun h ↦ h
  | fail => exact fun _ ↦ trivial
  | read k ih => exact fun h x ↦ ih x (h x)
  | sample k ih => exact fun h c ↦ ih c (h c)
  | grind b k ih => exact fun h ↦ ih h
  | commit ht w r k ih => exact fun h ↦ ih h
  | query i ps k ih => exact fun h rows ↦ ih rows (h rows)

@[simp] private theorem paths_pure {α : Type} (a : α) (R : List E → α → Prop) :
    Paths (pure a : PcsProgram α) R ↔ R [] a := Iff.rfl

private theorem paths_mono {α : Type} (P : PcsProgram α) : ∀ {R R' : List E → α → Prop},
    Paths P R → (∀ t a, R t a → R' t a) → Paths P R' := by
  induction P with
  | ret a => exact fun h hR ↦ hR _ _ h
  | fail => exact fun _ _ ↦ trivial
  | read k ih => exact fun h hR x ↦ ih x (h x) hR
  | sample k ih => exact fun h hR c ↦ ih c (h c) fun t a ↦ hR (c :: t) a
  | grind b k ih => exact fun h hR ↦ ih h hR
  | commit ht w r k ih => exact fun h hR ↦ ih h hR
  | query i ps c k ih => exact fun h hR rows ↦ ih rows (h rows) hR

private theorem paths_true {α : Type} (P : PcsProgram α) : Paths P fun _ _ ↦ True := by
  induction P with
  | ret a => trivial
  | fail => trivial
  | read k ih => exact ih
  | sample k ih => exact ih
  | grind b k ih => exact ih
  | commit ht w r k ih => exact ih
  | query i ps c k ih => exact ih

private theorem paths_bind {α γ : Type} (P : PcsProgram α) : ∀ {f : α → PcsProgram γ}
    {R : List E → γ → Prop}, Paths P (fun t a ↦ Paths (f a) fun u b ↦ R (t ++ u) b) →
      Paths (P >>= f) R := by
  show ∀ {f : α → PcsProgram γ} {R : List E → γ → Prop}, _ → Paths (P.bind f) R
  induction P with
  | ret a => exact fun h ↦ h
  | fail => exact fun _ ↦ trivial
  | read k ih => exact fun h x ↦ ih x (h x)
  | sample k ih => exact fun h c ↦ ih c (h c)
  | grind b k ih => exact fun h ↦ ih h
  | commit ht w r k ih => exact fun h ↦ ih h
  | query i ps c k ih => exact fun h rows ↦ ih rows (h rows)

private theorem doomed_iff_paths {α : Type} (bad : α → Prop) (P : PcsProgram α) :
    Doomed bad P ↔ Paths P fun _ a ↦ bad a := by
  induction P with
  | ret a => rfl
  | fail => rfl
  | read k ih => exact forall_congr' ih
  | sample k ih => exact forall_congr' ih
  | grind b k ih => exact ih
  | commit ht w r k ih => exact ih
  | query i ps c k ih => exact forall_congr' ih

private theorem watch_congr {α : Type} (bad : α → Prop) (P : PcsProgram α) :
    ∀ {stop stop' : List E → Bool}, (∀ u, stop u = stop' u) → Watch bad stop P →
      Watch bad stop' P := by
  intro stop stop' h hW
  rwa [show stop' = stop from (funext h).symm]

private theorem watch_false {α : Type} (bad : α → Prop) (P : PcsProgram α) :
    ∀ {stop : List E → Bool}, (∀ u, stop u = false) → Watch bad stop P := by
  induction P with
  | ret a => exact fun _ ↦ trivial
  | fail => exact fun _ ↦ trivial
  | read k ih => exact fun h x ↦ ih x h
  | sample k ih =>
    intro stop h c
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact ih c fun u ↦ rfl
  | grind b k ih => exact fun h ↦ ih h
  | commit ht w r k ih => exact fun h ↦ ih h
  | query i ps c k ih => exact fun h rows ↦ ih rows h

/-- **`Watch` through a bind**. No stop holds before the end of a path of `P`. At its end the rest
is watched from the stop read after the path's challenges, or doomed if the stop holds there. -/
private theorem watch_bind {α γ : Type} (bad : γ → Prop) (P : PcsProgram α) :
    ∀ {f : α → PcsProgram γ} {stop : List E → Bool},
      Paths P (fun t a ↦ (∀ i, 0 < i → i < t.length → stop (t.take i) = false) ∧
        if t ≠ [] ∧ stop t = true then Doomed bad (f a)
        else Watch bad (fun u ↦ stop (t ++ u)) (f a)) →
      Watch bad stop (P >>= f) := by
  show ∀ {f : α → PcsProgram γ} {stop : List E → Bool}, _ → Watch bad stop (P.bind f)
  induction P with
  | ret a =>
    intro f stop h
    show Watch bad stop (f a)
    simpa using h.2
  | fail => exact fun _ ↦ trivial
  | read k ih => exact fun h x ↦ ih x (h x)
  | sample k ih =>
    intro f stop h c
    split
    · rename_i hc
      rw [doomed_iff_paths]
      refine paths_bind _ (paths_mono _ (h c) fun t a ht ↦ ?_)
      rw [← doomed_iff_paths]
      rcases t with _ | ⟨d, t⟩
      · simpa [hc] using ht.2
      · have := ht.1 1 one_pos (by simp)
        simp [hc] at this
    · rename_i hc
      refine ih c (paths_mono _ (h c) fun t a ht ↦ ⟨fun i hi hit ↦ ?_, ?_⟩)
      · simpa using ht.1 (i + 1) (by omega) (by simpa using hit)
      · rcases t with _ | ⟨d, t⟩
        · simpa [hc] using ht.2
        · simpa using ht.2
  | grind b k ih => exact fun h ↦ ih h
  | commit ht w r k ih => exact fun h ↦ ih h
  | query i ps c k ih => exact fun h rows ↦ ih rows (h rows)

private theorem watch_quiet {α γ : Type} (bad : γ → Prop) {P : PcsProgram α}
    {f : α → PcsProgram γ} {stop : List E → Bool} {N : ℕ}
    (hP : Paths P fun t _ ↦ t.length = N)
    (hq : ∀ u : List E, 0 < u.length → u.length ≤ N → stop u = false)
    (hf : ∀ t a, t.length = N → Watch bad (fun u ↦ stop (t ++ u)) (f a)) :
    Watch bad stop (P >>= f) := by
  refine watch_bind bad P (paths_mono _ hP fun t a hN ↦ ⟨fun i hi hit ↦ ?_, ?_⟩)
  · exact hq _ (by simp; omega) (by simp; omega)
  · have hs : ¬ (t ≠ [] ∧ stop t = true) := by
      rintro ⟨ht, hs⟩
      rw [hq t (List.length_pos_iff.mpr ht) hN.le] at hs
      cases hs
    simp only [hs, ↓reduceIte]
    exact hf t a hN

private theorem doomed_bind {α γ : Type} (bad : γ → Prop) (P : PcsProgram α)
    {f : α → PcsProgram γ} (h : ∀ a, Doomed bad (f a)) : Doomed bad (P >>= f) := by
  rw [doomed_iff_paths]
  exact paths_bind _ (paths_mono _ (paths_true P) fun _ a _ ↦ (doomed_iff_paths _ _).mp (h a))

private theorem watch_bind_ret {α γ : Type} {bad : α → Prop} {bad' : γ → Prop} {g : α → γ}
    (hg : ∀ a, bad a → bad' (g a)) (Q : PcsProgram α) :
    ∀ {stop : List E → Bool}, Watch bad stop Q → Watch bad' stop (Q >>= fun a ↦ .ret (g a)) := by
  show ∀ {stop : List E → Bool}, _ → Watch bad' stop (Q.bind _)
  induction Q with
  | ret a => exact fun _ ↦ trivial
  | fail => exact fun _ ↦ trivial
  | read k ih => exact fun h x ↦ ih x (h x)
  | sample k ih =>
    intro stop h c
    have hc := h c
    split
    · rename_i hs
      simp only [hs, ↓reduceIte, doomed_iff_paths] at hc
      rw [doomed_iff_paths]
      exact paths_bind _ (paths_mono _ hc fun _ a ha ↦ hg a ha)
    · rename_i hs
      simp only [hs] at hc
      exact ih c hc
  | grind b k ih => exact fun h ↦ ih h
  | commit ht w r k ih => exact fun h ↦ ih h
  | query i ps c k ih => exact fun h rows ↦ ih rows (h rows)

/-- `PcsProgram.bind` is associative. -/
private theorem pcs_bind_assoc {α β γ : Type} (p : PcsProgram α) (f : α → PcsProgram β)
    (g : β → PcsProgram γ) : (p >>= f) >>= g = p >>= fun a ↦ f a >>= g := by
  show (p.bind f).bind g = p.bind fun a ↦ (f a).bind g
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [PcsProgram.bind, ih]
  | sample k ih => simp only [PcsProgram.bind, ih]
  | grind b k ih => simp only [PcsProgram.bind, ih]
  | commit h w r k ih => simp only [PcsProgram.bind, ih]
  | query i ps c k ih => simp only [PcsProgram.bind, ih]

private theorem pcs_pure_bind {α β : Type} (a : α) (f : α → PcsProgram β) :
    (pure a : PcsProgram α) >>= f = f a := rfl

private theorem paths_rounds (level : Level) (claimOf : E → Model.Claim) :
    Paths (Model.rounds level claimOf) fun t _ ↦ t.length = 1 + level.fold :=
  paths_bind _ fun _ ↦ paths_bind _ fun _ ↦ paths_bind _ (paths_mono _
    (paths_lift _ (stockPaths_sumcheck _ _ _)) fun t ⟨_, _⟩ ht ↦ by simp at ht ⊢; omega)

private theorem badBetas_short {level next : Level} {more : List Level} {u : List E}
    (h : u.length < 1 + level.fold + level.logLaneLen + level.padLen) :
    badBetas (level :: next :: more) u = false := by
  have hd : u.drop (1 + level.fold + level.logLaneLen + level.padLen +
      queryCoins level.logDomain level.queries level.queries + 1) = [] :=
    List.drop_eq_nil_of_le (by omega)
  simp only [badBetas, hd, badBetas_nil, Bool.or_false, Bool.and_eq_false_imp, decide_eq_true_eq]
  omega

private theorem badBetas_split {level next : Level} {more : List Level} {u betas : List E}
    (v : List E) (hu : u.length = 1 + level.fold + level.logLaneLen)
    (hb : betas.length = level.padLen) :
    badBetas (level :: next :: more) (u ++ (betas ++ v)) =
      (!betas.any (· ≠ 0) || badBetas (next :: more)
        (v.drop (queryCoins level.logDomain level.queries level.queries + 1))) := by
  have h1 : (u ++ (betas ++ v)).drop (1 + level.fold + level.logLaneLen) = betas ++ v := by
    rw [← hu, List.drop_left]
  have h2 : (u ++ (betas ++ v)).drop (1 + level.fold + level.logLaneLen + level.padLen +
      queryCoins level.logDomain level.queries level.queries + 1) =
      v.drop (queryCoins level.logDomain level.queries level.queries + 1) := by
    rw [← List.append_assoc, show 1 + level.fold + level.logLaneLen + level.padLen +
      queryCoins level.logDomain level.queries level.queries + 1 = (u ++ betas).length +
      (queryCoins level.logDomain level.queries level.queries + 1) by simp [hu, hb]; omega,
      List.drop_append]
    simp
  simp only [badBetas, h1, h2, List.take_left' hb, List.length_append, hu, hb]
  simp

/-- The results of `verifyWhir` that `Model.Prover.prove` rejects, with a group of pad weights all
zero. -/
private def BadResult (betas : List (List E)) : Prop := betas.all (·.any (· ≠ 0)) = false

private theorem watch_whirLevels :
    ∀ (index : ℕ) (levels : List Level) (claimOf : E → Model.Claim),
    (∀ l ∈ levels.dropLast, 0 < l.padLen) →
      Watch BadResult (badBetas levels) (Model.whirLevels index levels claimOf)
  | _, [], _, _ => by unfold Model.whirLevels; trivial
  | _, [_], _, _ => watch_false _ _ fun _ ↦ rfl
  | index, level :: next :: more, claimOf, hpad => by
    have hp : 0 < level.padLen := hpad level (by simp)
    unfold Model.whirLevels
    refine watch_quiet _ (N := 1 + level.fold) (paths_rounds _ _)
      (fun u _ hu ↦ badBetas_short (by omega)) fun t1 folded h1 ↦ ?_
    simp only [Model.codeSwitch, pcs_bind_assoc, pcs_pure_bind]
    refine watch_quiet _ (N := 0) (paths_lift _ rfl) (by intros; omega) fun t4 _ h4 ↦ ?_
    refine watch_quiet _ (N := level.logLaneLen)
      (paths_mono _ (paths_lift _ (stockPaths_sampleChallenges _)) fun t _ h ↦ h.2)
      (fun u _ hu ↦ badBetas_short (by simp; omega)) fun t5 _ h5 ↦ ?_
    have hu : (t1 ++ (t4 ++ t5)).length = 1 + level.fold + level.logLaneLen := by
      simp; omega
    have e : ∀ X, t1 ++ (t4 ++ (t5 ++ X)) = (t1 ++ (t4 ++ t5)) ++ X := fun X ↦ by simp
    simp only [e]
    generalize t1 ++ (t4 ++ t5) = u at hu
    refine watch_bind _ _ (paths_mono _ (paths_lift _ (stockPaths_sampleChallenges _))
      fun betas a ⟨hba, hb⟩ ↦ ⟨fun i hi hit ↦ badBetas_short (by simp; omega), ?_⟩)
    subst hba
    have hs := badBetas_split (more := more) (next := next) [] hu hb
    rw [List.append_nil] at hs
    rw [hs, List.drop_nil, badBetas_nil, Bool.or_false]
    have hne : betas ≠ [] := List.ne_nil_of_length_pos (by omega)
    by_cases hz : betas.any (· ≠ 0) = true
    · simp only [hz, Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte]
      have hafter : ∀ v, badBetas (level :: next :: more) (u ++ (betas ++ v)) =
          badBetas (next :: more)
            (v.drop (queryCoins level.logDomain level.queries level.queries + 1))
          := fun v ↦ by rw [badBetas_split v hu hb, hz, Bool.not_true, Bool.false_or]
      have hq : ∀ v : List E,
          v.length ≤ queryCoins level.logDomain level.queries level.queries + 1 →
          badBetas (level :: next :: more) (u ++ (betas ++ v)) = false := fun v hv ↦ by
        rw [hafter, List.drop_eq_nil_of_le hv, badBetas_nil]
      refine watch_quiet _ (N := 0) (fun _ ↦ rfl) (by intros; omega) fun t6 _ h6 ↦ ?_
      refine watch_quiet _ (N := 0) (paths_lift _ (stockPaths_grind _)) (by intros; omega)
        fun t7 _ h7 ↦ ?_
      refine watch_quiet _ (N := queryCoins level.logDomain level.queries level.queries)
        (paths_lift _ (stockPaths_sampleQueriesAux _ _ _)) (fun v _ hv ↦ hq _ (by simp; omega))
        fun t8 _ h8 ↦ ?_
      refine watch_quiet _ (N := 1) (fun _ ↦ rfl) (fun v _ hv ↦ hq _ (by simp; omega))
        fun t9 _ h9 ↦ ?_
      refine watch_quiet _ (N := 0) (fun _ ↦ rfl) (by intros; omega) fun t10 _ h10 ↦ ?_
      refine watch_bind_ret (fun x hx ↦ by simp_all [BadResult]) _
        (watch_congr _ _ (fun v ↦ ?_) (watch_whirLevels (index + 1) (next :: more) _
          fun l hl ↦ hpad l (by simp_all)))
      rw [show t6 ++ (t7 ++ (t8 ++ (t9 ++ (t10 ++ v)))) = (t6 ++ (t7 ++ (t8 ++ (t9 ++ t10)))) ++ v
        by simp, hafter, List.drop_left' (by simp; omega)]
    · replace hz := Bool.eq_false_iff.mpr hz
      simp only [hz, Bool.not_false, and_self, hne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact doomed_bind _ _ fun _ ↦ doomed_bind _ _ fun _ ↦ doomed_bind _ _ fun _ ↦
        doomed_bind _ _ fun _ ↦ doomed_bind _ _ fun _ ↦ doomed_bind _ _ fun x ↦
          show BadResult (betas :: x) by simp only [BadResult, List.all_cons, hz, Bool.false_and]

private theorem watch_verifyWhir (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (oodPoints : List E × List E) (hs : shape.Valid) :
    Watch BadResult (badBetas (Model.zkLevels shape.n shape.logInvRate))
      (Model.verifyWhir shape commitment claim oodPoints) := by
  unfold Model.verifyWhir
  split
  · trivial
  · rename_i levels first rest hl
    rw [hl]
    exact watch_whirLevels _ _ _ (hl ▸ pad_pos_of_zkLevels hs)

/-! ## Determinism of the real game on calls -/

/-- The oracle of a computation that only calls `π`. -/
private abbrev callSpec : OracleSpec KeccakState := fun _ ↦ KeccakState

/-- A call of `π` in a computation that only calls `π`. -/
private def callQuery (x : KeccakState) : OracleComp callSpec KeccakState :=
  liftM (callSpec.query x)

/-- Calls as ordinary calls of a game. -/
private def callImpl : QueryImpl callSpec ZkComp := fun x ↦ zkCall x

/-- Calls answered by a function. -/
private def idImpl (ψ : KeccakState → KeccakState) : QueryImpl callSpec Id := fun x ↦ ψ x

/-- **A computation of calls in the real game is its run on any function that agrees with the
edges at its end**, and the edges only grow. -/
private theorem run_callImpl {β : Type} (c : OracleComp callSpec β) :
    ∀ (E E' : PermutationEdges KeccakState) (v : β),
      (v, E') ∈ support ((simulateQ realImpl (simulateQ callImpl c)).run E) →
      (∀ x y, forwardLookup E x = some y → forwardLookup E' x = some y) ∧
        ∀ ψ : KeccakState → KeccakState, (∀ x y, forwardLookup E' x = some y → ψ x = y) →
          simulateQ (idImpl ψ) c = v := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro E E' v h
    simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ _ h ↦ h, fun _ _ ↦ rfl⟩
  | query_bind x k ih =>
    intro E E' v h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, callImpl, zkCall, zkAsk] at h
    obtain ⟨⟨y, E₁⟩, hp, hv⟩ := (mem_support_bind_iff _ _ _).mp h
    have hstep : forwardLookup E₁ x = some y ∧
        ∀ x' y', forwardLookup E x' = some y' → forwardLookup E₁ x' = some y' := by
      simp only [RpmVcv.realImpl, lazyRandomPermutation, StateT.run_mk] at hp
      split at hp
      · rename_i y₀ hy₀
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨hy₀, fun _ _ h ↦ h⟩
      · rename_i hnone
        simp only [support_map, Set.mem_image, Prod.mk.injEq] at hp
        obtain ⟨y', -, rfl, rfl⟩ := hp
        refine ⟨by simp [forwardLookup], fun x' y' h ↦ ?_⟩
        simp only [forwardLookup]
        split_ifs with hx
        · subst hx
          rw [hnone] at h
          cases h
        · exact h
    obtain ⟨hext, hrun⟩ := ih y E₁ E' v hv
    refine ⟨fun x' y' h ↦ hext _ _ (hstep.2 _ _ h), fun ψ hψ ↦ ?_⟩
    have hx : ψ x = y := hψ _ _ (hext _ _ hstep.1)
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, idImpl]
    rw [hx]
    exact hrun ψ hψ

/-! ## The opening, cut at the stop -/

/-- The inputs of an opening, the shape, the prover's state, the point and the coins. -/
private abbrev OpenInput : Type :=
  (shape : Shape) × Committed shape × Vector E shape.n × List SwitchRandomness

/-- An opening at the end of its run up to the stop, with its program, seed, roots and run. -/
private abbrev OpenRun : Type := PcsProgram (List (List E)) × KeccakState ×
  List (Digest256 × ℕ × ℕ × ℕ) × (Option Bytes ⊕ Rest (List (List E)) Unit)

/-- The proof of a run that did not stop. -/
private def stopOf {α β : Type} : Option Bytes ⊕ Rest α β → Option Bytes
  | .inl b => b
  | .inr _ => none

section Opening

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The replay of `Model.Prover.prove`** on the bytes of its run. -/
private def replay (program : PcsProgram (List (List E))) (seed : KeccakState)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Option Bytes → m (Option Proof)
  | none => pure none
  | some proof => do
    match ← LeanPcs.run F program ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
    | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
    | none => pure none

/-- **`Model.Prover.prove` up to its stop** at the first all-zero group of pad weights. -/
private def openUntilStop (fuel : ℕ) : Option OpenInput → m (Option OpenRun)
  | some ⟨shape, s, point, coins⟩ =>
    if shape.Valid then
      match Model.zkLevels shape.n shape.logInvRate with
      | [] => pure none
      | levels@(first :: _) => do
        let claim := s.claimAt point
        let (z0, z1) ← oodPointsWith F shape s.commitment.root
        let seed ← claimSeedWith F shape s.commitment claim
        let verifier := Model.verifyWhir shape s.commitment claim (z0, z1)
        let claims :=
          [(point.toList, claim.value), (z0, s.commitment.oodValues.1),
            (z1, s.commitment.oodValues.2)]
        let prover := Model.Prover.proveWhir levels
          (Model.Prover.levelLanes first s.words.toArray s.randomness) claims coins
        let r ← splitRun F (badBetas levels) fuel verifier (some prover) ⟨seed, [], none⟩ []
          [(s.tree, shape.lanes)]
        pure (some (verifier, seed,
          [(s.commitment.root, first.logDomain, shape.lanes, shape.lanes)], r))
    else pure none
  | none => pure none

/-- The rest of the run, then the replay. -/
private def openFull (fuel : ℕ) : Option OpenRun → m (Option Proof)
  | none => pure none
  | some (program, seed, roots, r) => joinRest F fuel r >>= replay F program seed roots

/-- The replay of a run that did not stop, none at the stop. -/
private def openStop : Option OpenRun → m (Option Proof)
  | none => pure none
  | some (program, seed, roots, r) => replay F program seed roots (stopOf r)

private theorem prove_eq_openUntilStop [LawfulMonad m] {shape : Shape}
    (s : Committed shape) (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ) :
    Model.Prover.prove F s point coins fuel =
      openUntilStop F fuel (some ⟨shape, s, point, coins⟩) >>= openFull F fuel := by
  by_cases hv : shape.Valid
  · rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
    · simp [Model.Prover.prove, openUntilStop, openFull, hv, hl]
    · simp only [Model.Prover.prove, openUntilStop, hv, hl, ↓reduceIte, bind_assoc,
      pure_bind, openFull]
      refine bind_congr fun z ↦ bind_congr fun seed ↦ ?_
      rw [runFrom_eq_splitRun F (badBetas _) _ _ _ _ [], bind_assoc]
      refine bind_congr fun r ↦ bind_congr fun o ↦ ?_
      rcases o with _ | proof
      · rfl
      · rfl
  · simp [Model.Prover.prove, openUntilStop, openFull, hv]

end Opening

/-- **A stopped opening gives none** in `Id`, whatever `π` answers. The replay fails or reads the
same challenges up to the stop, where the program is doomed. -/
private theorem openFull_eq_none (ψ : KeccakState → Id KeccakState)
    (fuel : ℕ) {io : Option OpenInput}
    {program : PcsProgram (List (List E))} {seed : KeccakState}
    {roots : List (Digest256 × ℕ × ℕ × ℕ)} {rest : Rest (List (List E)) Unit}
    (h : openUntilStop ψ fuel io = some (program, seed, roots, .inr rest)) :
    openFull ψ fuel (some (program, seed, roots, .inr rest)) = none := by
  rcases io with _ | ⟨shape, s, point, coins⟩
  · cases h
  simp only [openUntilStop] at h
  split at h
  · rename_i hv
    split at h
    · cases h
    · rename_i levels first more hl
      simp only [id_bind] at h
      obtain ⟨h1, h⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨h2, h⟩ := Prod.mk.inj h
      obtain ⟨h3, hs⟩ := Prod.mk.inj h
      subst h1 h2 h3
      simp only [openFull, id_bind]
      rcases hj : (joinRest ψ fuel (.inr rest) : Option Bytes) with _ | proof
      · rfl
      simp only [replay, id_bind]
      rcases hr : (LeanPcs.run ψ _ _ : Option (List (List E) × VerifierProgramState)) with
        _ | ⟨betas, st'⟩
      · rfl
      have hbad := run_of_splitRun (bad := BadResult) ψ _ fuel _ _ _ _ [] _ rest proof [] _ betas
        st' ?_ ?_ rfl hs hj (List.prefix_append _ _) hr
      · simp only [BadResult] at hbad
        simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        rfl
      · exact alike_verifyWhir _ _ _ _
      · rw [← hl]
        exact watch_verifyWhir _ _ _ _ hv
  · cases h

section NaturalOpen

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (F : KeccakState → m KeccakState)

include hpure hbind

private theorem splitRun_natural (stop : List E → Bool) (fuel : ℕ) {α β : Type}
    (P : PcsProgram α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (samples : List E) (cs : List (Tree × ℕ)),
      φ (splitRun F stop fuel P S sp samples cs) =
        splitRun (fun x ↦ φ (F x)) stop fuel P S sp samples cs := by
  have hmap : ∀ {γ δ : Type} (f : γ → δ) (x : m γ), φ (f <$> x) = f <$> φ x :=
    fun f x ↦ HashSig.OverPermutation.map_natural φ hpure hbind f x
  induction P with
  | ret a => intros; exact hpure _
  | fail => intros; exact hpure _
  | read k ih =>
    intro S sp samples cs
    simp only [splitRun, hbind, hmap, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp samples cs
    simp only [splitRun, hbind, squeeze_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · exact ih _ _ _ _ _
  | grind bits k ih =>
    intro S sp samples cs
    simp only [splitRun, hbind, findNonceM_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, hmap, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w row k ih =>
    intro S sp samples cs
    simp only [splitRun, hbind, hmap, buildTreeM_natural φ hpure hbind,
      absorb_natural φ hpure hbind, ih]
  | query i ps c k ih =>
    intro S sp samples cs
    simp only [splitRun]
    split
    · exact hpure _
    · simp only [hmap, ih]

private theorem replay_natural (program : PcsProgram (List (List E))) (seed : KeccakState)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) (b : Option Bytes) :
    φ (replay F program seed roots b) = replay (fun x ↦ φ (F x)) program seed roots b := by
  rcases b with _ | proof
  · exact hpure _
  · simp only [replay, hbind, run_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split <;> exact hpure _

private theorem openUntilStop_natural (fuel : ℕ) (io : Option OpenInput) :
    φ (openUntilStop F fuel io) = openUntilStop (fun x ↦ φ (F x)) fuel io := by
  rcases io with _ | ⟨shape, s, point, coins⟩
  · exact hpure _
  by_cases hv : shape.Valid
  · rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
    · simp only [openUntilStop, hv, hl, ↓reduceIte, hpure]
    · simp only [openUntilStop, hv, hl, ↓reduceIte, hbind, hpure,
        oodPointsWith_natural φ hpure hbind, claimSeedWith_natural φ hpure hbind,
        splitRun_natural φ hpure hbind]
  · simp only [openUntilStop, hv, ↓reduceIte, hpure]

private theorem openFull_natural (fuel : ℕ) (y : Option OpenRun) :
    φ (openFull F fuel y) = openFull (fun x ↦ φ (F x)) fuel y := by
  rcases y with _ | ⟨program, seed, roots, r⟩
  · exact hpure _
  simp only [openFull, hbind, replay_natural φ hpure hbind]
  congr 1
  rcases r with b | ⟨P, S, sp, cs, pre, suf⟩
  · exact hpure _
  · simp only [joinRest, HashSig.OverPermutation.map_natural φ hpure hbind,
      runFrom_natural φ hpure hbind]

private theorem prove_natural {shape : Shape} (s : Committed shape)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ) :
    φ (Model.Prover.prove F s point coins fuel) =
      Model.Prover.prove (fun x ↦ φ (F x)) s point coins fuel := by
  rw [prove_eq_openUntilStop, prove_eq_openUntilStop, hbind, openUntilStop_natural φ hpure hbind]
  exact bind_congr fun y ↦ openFull_natural φ hpure hbind F fuel y

end NaturalOpen

/-! ## The stop in the real game -/

/-- A run that stopped. -/
private def stopped : Option OpenRun → Bool
  | some (_, _, _, .inr _) => true
  | _ => false

private theorem realGame_bind_congr_support {γ α : Type} (g : ZkComp γ) {K K' : γ → ZkComp α}
    (h : ∀ z ∈ support (RpmVcv.realGame g), K z = K' z) :
    RpmVcv.realGame (g >>= K) =ᵈ RpmVcv.realGame (g >>= K') := by
  simp only [RpmVcv.realGame, OracleComp.run'_simulateQ_bind]
  refine EvalDistEq.bind_congr_of_support _ fun w hw ↦ ?_
  rw [h w.1 (by
    simp only [RpmVcv.realGame, StateT.run'_eq, support_map, Set.mem_image]
    exact ⟨w, hw, rfl⟩)]

private theorem simulateQ_callImpl_callQuery (x : KeccakState) :
    simulateQ callImpl (callQuery x) = zkCall x := by
  simp [callQuery, callImpl]

private theorem simulateQ_idImpl_callQuery (ψ : KeccakState → KeccakState) (x : KeccakState) :
    simulateQ (idImpl ψ) (callQuery x) = ψ x := by
  simp [callQuery, idImpl]

/-- **In the real game a stopped opening gives none**. The replay of its proof fails or reads its
challenges again. -/
private theorem openFull_eq_none_of_mem_support {γ : Type} (pre : ZkComp γ)
    (io : γ → Option OpenInput) (fuel : ℕ)
    (z : γ × Option OpenRun × Option Proof)
    (hz : z ∈ support (RpmVcv.realGame (do
      let a ← pre
      let y ← openUntilStop zkCall fuel (io a)
      let p ← openFull zkCall fuel y
      pure (a, y, p))))
    (hs : stopped z.2.1 = true) : z.2.2 = none := by
  have hcall : (fun x ↦ simulateQ callImpl (callQuery x)) = zkCall :=
    funext simulateQ_callImpl_callQuery
  have hU : ∀ io,
      openUntilStop zkCall fuel io =
        simulateQ callImpl (openUntilStop callQuery fuel io) :=
    fun io ↦ by
      rw [openUntilStop_natural (simulateQ callImpl) (fun _ ↦ simulateQ_pure _ _)
        (fun _ _ ↦ simulateQ_bind _ _ _), hcall]
  have hW : ∀ y, openFull zkCall fuel y = simulateQ callImpl (openFull callQuery fuel y) :=
    fun y ↦ by
      rw [openFull_natural (simulateQ callImpl) (fun _ ↦ simulateQ_pure _ _)
        (fun _ _ ↦ simulateQ_bind _ _ _), hcall]
  simp only [RpmVcv.realGame, StateT.run'_eq, support_map, Set.mem_image] at hz
  obtain ⟨⟨z', E₂⟩, hz', rfl⟩ := hz
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, hU, hW] at hz'
  obtain ⟨⟨a, E₀⟩, -, hz'⟩ := (mem_support_bind_iff _ _ _).mp hz'
  obtain ⟨⟨y, E₁⟩, hy, hz'⟩ := (mem_support_bind_iff _ _ _).mp hz'
  obtain ⟨⟨p, E₂'⟩, hp, hz'⟩ := (mem_support_bind_iff _ _ _).mp hz'
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hz'
  obtain ⟨rfl, rfl⟩ := hz'
  simp only at hs hy hp ⊢
  obtain ⟨-, hrun₁⟩ := run_callImpl _ _ _ _ hy
  obtain ⟨hext₂, hrun₂⟩ := run_callImpl _ _ _ _ hp
  let ψ : KeccakState → KeccakState := fun x ↦ (forwardLookup E₂ x).getD default
  have hψ : ∀ x y, forwardLookup E₂ x = some y → ψ x = y := fun x y h ↦ by simp [ψ, h]
  have hid : (fun x ↦ simulateQ (idImpl ψ) (callQuery x)) = ψ :=
    funext (simulateQ_idImpl_callQuery ψ)
  have hy' := hrun₁ ψ fun x y h ↦ hψ x y (hext₂ x y h)
  have hp' := hrun₂ ψ hψ
  rw [openUntilStop_natural (simulateQ (idImpl ψ)) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _), hid] at hy'
  rw [openFull_natural (simulateQ (idImpl ψ)) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _), hid] at hp'
  rcases y with _ | ⟨program, seed, roots, _ | rest⟩
  · cases hs
  · cases hs
  rw [← hp']
  exact openFull_eq_none ψ fuel hy'

/-- **The stop is exact in the real game**. An opening that stops gives none at once, and the
calls of its rest and of its replay leave the real game's law (`realGame_bind_discard`). -/
private theorem realGame_openFull {γ α : Type} (pre : ZkComp γ) (io : γ → Option OpenInput)
    (fuel : ℕ) (K : γ → Option Proof → ZkComp α) :
    RpmVcv.realGame (do
      let a ← pre
      let y ← openUntilStop zkCall fuel (io a)
      let p ← openFull zkCall fuel y
      K a p) =ᵈ
    RpmVcv.realGame (do
      let a ← pre
      let y ← openUntilStop zkCall fuel (io a)
      let p ← openStop zkCall y
      K a p) := by
  have h1 := realGame_bind_congr_support (do
      let a ← pre
      let y ← openUntilStop zkCall fuel (io a)
      let p ← openFull zkCall fuel y
      pure (a, y, p)) (K := fun z ↦ K z.1 z.2.2)
    (K' := fun z ↦ K z.1 (if stopped z.2.1 then none else z.2.2)) fun z hz ↦ by
      split
      · rename_i hs
        rw [openFull_eq_none_of_mem_support pre io fuel z hz hs]
      · rfl
  have h2 := realGame_bind_discard (do
      let a ← pre
      let y ← openUntilStop zkCall fuel (io a)
      pure (a, y)) (fun b ↦ if stopped b.2 then openFull zkCall fuel b.2 else pure none)
    (fun b ↦ if stopped b.2 then K b.1 none else openFull zkCall fuel b.2 >>= K b.1)
  simp only [bind_assoc, pure_bind] at h1 h2
  refine h1.trans (EvalDistEq.trans ?_ (h2.trans ?_))
  · convert EvalDistEq.rfl using 2
    refine bind_congr fun a ↦ bind_congr fun y ↦ ?_
    split <;> simp
  · convert EvalDistEq.rfl using 2
    refine bind_congr fun a ↦ bind_congr fun y ↦ ?_
    rcases y with _ | ⟨program, seed, roots, b | rest⟩ <;> simp [stopped, openFull, openStop,
      joinRest, stopOf, replay]

/-! ## `realize` on the game's parts -/

private theorem simulateQ_realize_zkCall (x : KeccakState) :
    simulateQ realize (zkCall x) = zkCall x := by
  simp [zkCall, zkAsk, realize]

private theorem simulateQ_realize_toZkComp {β : Type} (c : Rpm.Comp β) :
    simulateQ realize (toZkComp c) = toZkComp c := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    simp only [toZkComp, Rpm.Free.interp_query, simulateQ_bind] at ih ⊢
    refine congrArg₂ _ ?_ (funext ih)
    rcases q with n | x | y <;> simp [zkOfQuery, zkAsk, realize]

private theorem simulateQ_realize_reserve (x : KeccakState) :
    simulateQ realize (zkAsk (.reserve x)) = zkCall x := by
  simp [zkAsk, realize]

/-- A logged tree call is a tree call that adds its edge to the log. -/
theorem run_reserveLogged (x : KeccakState) (l : List (KeccakState × KeccakState)) :
    (reserveLogged x).run l = (fun y ↦ (y, (x, y) :: l)) <$> zkAsk (.reserve x) := by
  simp [reserveLogged]

private theorem simulateQ_realize_absorbWith : ∀ (blocks : ℕ) (st : KeccakState) (d : List UInt8)
    (l : List (KeccakState × KeccakState)),
    Prod.fst <$> simulateQ realize ((absorbWith reserveLogged blocks st d).run l) =
      absorbWith zkCall blocks st d
  | 0, st, d, l => by
    simp [absorbWith, absorbBlockWith, run_reserveLogged, zkAsk, realize, zkCall]
  | blocks + 1, st, d, l => by
    simp only [absorbWith, absorbBlockWith, StateT.run_bind, run_reserveLogged, bind_map_left,
      simulateQ_bind, map_bind]
    rw [simulateQ_realize_reserve]
    exact bind_congr fun y ↦ simulateQ_realize_absorbWith blocks _ _ _

private theorem simulateQ_realize_keccak256With (d : List UInt8)
    (l : List (KeccakState × KeccakState)) :
    Prod.fst <$> simulateQ realize ((KeccakHash.keccak256With reserveLogged d).run l) =
      KeccakHash.keccak256With zkCall d := by
  simp only [KeccakHash.keccak256With, StateT.run_bind, StateT.run_pure, simulateQ_bind,
    simulateQ_pure, map_bind, map_pure]
  rw [← simulateQ_realize_absorbWith _ _ _ l, bind_map_left]

private theorem mapM_map_fst {α β γ : Type} (f : α → ZkComp (β × γ)) :
    ∀ l : List α, List.map Prod.fst <$> l.mapM f = l.mapM fun a ↦ Prod.fst <$> f a
  | [] => by simp
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, ← mapM_map_fst f l]
    simp

private theorem simulateQ_realize_reservedTree (height : ℕ) (word : Word) :
    Prod.fst <$> simulateQ realize (reservedTree height word) = buildTreeM zkCall height word := by
  have hl := levelsM_natural (simulateQ realize) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _) zkCall
  simp only [simulateQ_realize_zkCall] at hl
  simp only [reservedTree, buildTreeM, leafDigestsM, simulateQ_bind, simulateQ_pure, hl,
    map_bind, map_pure, Array.mapM_eq_mapM_toList, Array.toList_range]
  rw [HashSig.OverPermutation.mapM_natural (simulateQ realize) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  have h := mapM_map_fst (fun i ↦ simulateQ realize
    ((KeccakHash.keccak256With reserveLogged ((word i).flatMap K.toBytes)).run []))
    (List.range (2 ^ height))
  simp only [simulateQ_realize_keccak256With] at h
  rw [← h, bind_map_left, bind_map_left]

private theorem simulateQ_realize_zkInstall (height : ℕ)
    (edges : List (List (KeccakState × KeccakState))) (positions : List ℕ) :
    simulateQ realize (zkInstall height edges positions) = pure () := by
  have hforM : ∀ {α : Type} (f : α → ZkComp Unit), (∀ a, simulateQ realize (f a) = pure ()) →
      ∀ l : List α, simulateQ realize (l.forM f) = pure () := fun f hf l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih =>
      show simulateQ realize (f a >>= fun _ ↦ l.forM f) = pure ()
      rw [simulateQ_bind, hf, pure_bind, ih]
  exact hforM _ (fun v ↦ hforM _ (fun e ↦ by simp [zkAsk, realize, discard, Functor.mapConst]) _) _

private theorem stopOf_addFront {α β : Type} (bytes : Bytes) (r : Option Bytes ⊕ Rest α β) :
    stopOf (addFront bytes r) = (stopOf r).map (bytes ++ ·) := by
  rcases r with _ | _ <;> rfl

private theorem stopOf_addBack {α β : Type} (bytes : Bytes) (r : Option Bytes ⊕ Rest α β) :
    stopOf (addBack bytes r) = (stopOf r).map (· ++ bytes) := by
  rcases r with _ | _ <;> rfl

/-- **`zkRunFrom` in the real game's terms** is `splitRun` cut at the stop. A tree call is a call
and an installation does nothing. -/
private theorem simulateQ_realize_zkRunFrom (stop : List E → Bool) (fuel : ℕ) {α β : Type}
    (P : PcsProgram α) : ∀ (S : Option (Script β)) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)),
      simulateQ realize (zkRunFrom stop fuel P S sp samples cs) =
        stopOf <$> splitRun zkCall stop fuel P S sp samples (cs.map fun c ↦ (c.1.1, c.2)) := by
  have hφ : (fun x ↦ simulateQ realize (zkCall x)) = zkCall := funext simulateQ_realize_zkCall
  have hp : ∀ {γ : Type} (a : γ), simulateQ realize (pure a : ZkComp γ) = pure a :=
    fun _ ↦ simulateQ_pure _ _
  have hb : ∀ {γ δ : Type} (x : ZkComp γ) (f : γ → ZkComp δ),
      simulateQ realize (x >>= f) = simulateQ realize x >>= fun a ↦ simulateQ realize (f a) :=
    fun _ _ ↦ simulateQ_bind _ _ _
  have habsorb := fun sp x t ↦ (absorb_natural (simulateQ realize) hp hb zkCall sp x t).trans
    (by rw [hφ])
  have hsqueeze := fun sp ↦ (squeeze_natural (simulateQ realize) hp hb zkCall sp).trans
    (by rw [hφ])
  have hnonce := fun sp n ↦ (absorbNonce_natural (simulateQ realize) hp hb zkCall sp n).trans
    (by rw [hφ])
  have hfind := fun bits sp fuel ↦
    (findNonceM_natural (simulateQ realize) hp hb zkCall bits sp fuel).trans (by rw [hφ])
  induction P with
  | ret a => intros; simp [zkRunFrom, splitRun, stopOf]
  | fail => intros; simp [zkRunFrom, splitRun, stopOf]
  | read k ih =>
    intro S sp samples cs
    simp only [zkRunFrom, splitRun, hb, habsorb, ih, map_bind,
      Functor.map_map, stopOf_addFront, bind_pure_comp, simulateQ_map]
  | sample k ih =>
    intro S sp samples cs
    simp only [zkRunFrom, splitRun, hb, hsqueeze, map_bind]
    refine bind_congr fun r ↦ ?_
    split
    · simp [stopOf]
    · exact ih _ _ _ _ _
  | grind bits k ih =>
    intro S sp samples cs
    simp only [zkRunFrom, splitRun, hb, hfind, map_bind]
    refine bind_congr fun r ↦ ?_
    split
    · simp [stopOf]
    · simp only [hb, hnonce, ih, map_bind, stopOf_addFront, bind_pure_comp,
        Functor.map_map, simulateQ_map]
  | commit ht w row k ih =>
    intro S sp samples cs
    simp only [zkRunFrom, splitRun, hb, hp, habsorb, ih, List.map_append, List.map_cons,
      List.map_nil]
    rw [← simulateQ_realize_reservedTree, bind_map_left]
    simp only [map_bind, bind_pure_comp, Functor.map_map, stopOf_addFront]
  | query i ps c k ih =>
    intro S sp samples cs
    simp only [zkRunFrom, splitRun, List.getElem?_map]
    rcases cs[i]? with _ | ⟨⟨tree, edges⟩, row⟩
    · simp [stopOf]
    · simp only [Option.map_some, hb, simulateQ_realize_zkInstall, pure_bind, ih,
        stopOf_addBack, bind_pure_comp, Functor.map_map, simulateQ_map]

private theorem simulateQ_realize_zkCommit (shape : Shape)
    (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K) :
    Option.map Prod.fst <$> simulateQ realize (zkCommit shape words r) =
      Model.Prover.commit zkCall shape words r := by
  have hφ : (fun x ↦ simulateQ realize (zkCall x)) = zkCall := funext simulateQ_realize_zkCall
  by_cases hv : shape.Valid
  · rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
    · simp [zkCommit, Model.Prover.commit, hv, hl]
    · simp only [zkCommit, Model.Prover.commit, hv, hl, ↓reduceIte, simulateQ_bind, map_bind]
      rw [← simulateQ_realize_reservedTree, bind_map_left]
      refine bind_congr fun t ↦ ?_
      rw [oodPointsWith_natural (simulateQ realize) (fun _ ↦ simulateQ_pure _ _)
        (fun _ _ ↦ simulateQ_bind _ _ _), hφ]
      refine bind_congr fun z ↦ ?_
      simp
  · simp [zkCommit, Model.Prover.commit, hv]

private theorem simulateQ_realize_zkOpen {shape : Shape} (s : Committed shape)
    (edges : List (List (KeccakState × KeccakState))) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : ℕ) :
    simulateQ realize (zkOpen s edges point coins fuel) =
      openUntilStop zkCall fuel (some ⟨shape, s, point, coins⟩) >>= openStop zkCall := by
  have hφ : (fun x ↦ simulateQ realize (zkCall x)) = zkCall := funext simulateQ_realize_zkCall
  have hp : ∀ {γ : Type} (a : γ), simulateQ realize (pure a : ZkComp γ) = pure a :=
    fun _ ↦ simulateQ_pure _ _
  have hb : ∀ {γ δ : Type} (x : ZkComp γ) (f : γ → ZkComp δ),
      simulateQ realize (x >>= f) = simulateQ realize x >>= fun a ↦ simulateQ realize (f a) :=
    fun _ _ ↦ simulateQ_bind _ _ _
  by_cases hv : shape.Valid
  · rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
    · simp [zkOpen, openUntilStop, openStop, hv, hl]
    · simp only [zkOpen, openUntilStop, hv, hl, ↓reduceIte, hb, bind_assoc, pure_bind, openStop]
      rw [oodPointsWith_natural (simulateQ realize) hp hb, hφ]
      refine bind_congr fun z ↦ ?_
      rw [claimSeedWith_natural (simulateQ realize) hp hb, hφ]
      refine bind_congr fun seed ↦ ?_
      rw [simulateQ_realize_zkRunFrom, bind_map_left]
      refine bind_congr fun r ↦ ?_
      rcases stopOf r with _ | proof
      · simp [replay]
      · simp only [replay, hb, run_natural (simulateQ realize) hp hb, hφ]
        refine bind_congr fun o ↦ ?_
        split <;> simp
  · simp [zkOpen, openUntilStop, openStop, hv]

/-! ## The real experiment -/

/-- The real experiment over `zkCall` with the opening `O`. -/
private def withOpen (adversary : ZeroKnowledgeAdversary)
    (O : (shape : Shape) → Committed shape → Vector E shape.n → List SwitchRandomness →
      ZkComp (Option Proof)) :
    ZkComp Bool := do
  let (⟨choice, _⟩, state) ← toZkComp adversary.chooseWords
  let r ← toZkComp (Model.Prover.sampleCommitRandomness choice.shape).toComp
  let commit ← Model.Prover.commit zkCall choice.shape choice.words r
  let (point, state) ←
    toZkComp (adversary.choosePoint choice state (commit.map (·.commitment)))
  let proof ← match commit with
    | none => pure none
    | some committed => do
      let coins ← toZkComp (Model.Prover.sampleProveRandomness choice.shape).toComp
      O choice.shape committed point coins
  toZkComp (adversary.distinguish state proof)

private theorem toZkComp_queryPermutation :
    (fun x ↦ toZkComp (Rpm.queryPermutation x)) = zkCall := by
  funext x
  simp [toZkComp, Rpm.queryPermutation, Rpm.Free.ask, zkOfQuery, zkCall]

private theorem toZkComp_realExperiment
    (adversary : ZeroKnowledgeAdversary) :
    toZkComp (Model.Prover.zeroKnowledgeRealExperiment adversary) =
      withOpen adversary fun _ s point coins ↦
        Model.Prover.prove zkCall s point coins (2 ^ 25) := by
  have hp : ∀ {γ : Type} (a : γ), toZkComp (pure a : Rpm.Comp γ) = pure a := fun _ ↦ rfl
  have hb : ∀ {γ δ : Type} (x : Rpm.Comp γ) (f : γ → Rpm.Comp δ),
      toZkComp (x >>= f) = toZkComp x >>= fun a ↦ toZkComp (f a) := fun _ _ ↦ toZkComp_bind _ _
  simp only [Model.Prover.zeroKnowledgeRealExperiment, Model.Prover.honestCommit,
    Model.Prover.honestOpen, withOpen, hb, bind_assoc]
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨⟨choice, hv⟩, state⟩
  refine bind_congr fun r ↦ ?_
  rw [commit_natural toZkComp hp hb, toZkComp_queryPermutation]
  refine bind_congr fun commit ↦ ?_
  refine bind_congr fun y ↦ ?_
  rcases y with ⟨point, state⟩
  rcases commit with _ | committed
  · rfl
  · simp only [hb, bind_assoc, prove_natural toZkComp hp hb, toZkComp_queryPermutation]

private theorem simulateQ_realize_realZkGame
    (adversary : ZeroKnowledgeAdversary) :
    simulateQ realize (realZkGame adversary) =
      withOpen adversary fun shape s point coins ↦
        openUntilStop zkCall (2 ^ 25) (some ⟨shape, s, point, coins⟩) >>=
          openStop zkCall := by
  simp only [realZkGame, withOpen, simulateQ_bind, simulateQ_realize_toZkComp]
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨⟨choice, hv⟩, state⟩
  refine bind_congr fun r ↦ ?_
  rw [← simulateQ_realize_zkCommit, bind_map_left]
  refine bind_congr fun commit ↦ ?_
  rcases commit with _ | ⟨committed, edges⟩
  · simp [simulateQ_realize_toZkComp]
  · simp only [Option.map_some, simulateQ_bind, simulateQ_realize_toZkComp]
    refine bind_congr fun y ↦ ?_
    rcases y with ⟨point, state⟩
    simp only [simulateQ_realize_zkOpen]

/-- The real experiment with an opening cut at its stop, as a prefix, the run, the rest and the
distinguisher. -/
private theorem withOpen_eq (adversary : ZeroKnowledgeAdversary)
    (fuel : ℕ) (W : Option OpenRun → ZkComp (Option Proof)) (hW : W none = pure none) :
    withOpen adversary (fun shape s point coins ↦
      openUntilStop zkCall fuel (some ⟨shape, s, point, coins⟩) >>= W) = (do
      let a ← (do
        let (⟨choice, _⟩, state) ← toZkComp adversary.chooseWords
        let r ← toZkComp (Model.Prover.sampleCommitRandomness choice.shape).toComp
        let commit ← Model.Prover.commit zkCall choice.shape choice.words r
        let (point, state) ←
          toZkComp (adversary.choosePoint choice state (commit.map (·.commitment)))
        let io ← match commit with
          | none => pure none
          | some committed => do
            let coins ← toZkComp (Model.Prover.sampleProveRandomness choice.shape).toComp
            pure (some (⟨choice.shape, committed, point, coins⟩ : OpenInput))
        pure (state, io))
      let y ← openUntilStop zkCall fuel a.2
      let p ← W y
      toZkComp (adversary.distinguish a.1 p)) := by
  simp only [withOpen, bind_assoc]
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨⟨choice, hv⟩, state⟩
  refine bind_congr fun r ↦ bind_congr fun commit ↦ bind_congr fun y ↦ ?_
  rcases y with ⟨point, state⟩
  rcases commit with _ | committed
  · simp [openUntilStop, hW]
  · simp

/-- **`H_0 = H_1`.** The real experiment of the model's prover has the law of the real game. A tree
call is a call there, an installation does nothing, and the calls after the stop move past the
adversary (`realGame_bind_discard`). -/
theorem pr_run_realExperiment (adversary : ZeroKnowledgeAdversary) (p : Bool → Prop) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (Model.Prover.zeroKnowledgeRealExperiment adversary)) p) =
      Pr{let a ← realGame (realZkGame adversary)}[p a] := by
  rw [pr_run_toZkComp, toZkComp_realExperiment, ← realGame_realize (realZkGame adversary),
    simulateQ_realize_realZkGame]
  have hfull : (fun shape (s : Committed shape) point coins ↦
      Model.Prover.prove zkCall s point coins (2 ^ 25)) =
      fun shape s point coins ↦ openUntilStop zkCall (2 ^ 25)
        (some ⟨shape, s, point, coins⟩) >>= openFull zkCall (2 ^ 25) :=
    funext fun _ ↦ funext fun s ↦ funext fun point ↦ funext fun coins ↦
      prove_eq_openUntilStop zkCall s point coins _
  rw [hfull, withOpen_eq _ _ _ rfl, withOpen_eq _ _ _ rfl]
  exact (realGame_openFull _ _ _ _).prEvent_eq p

end

end LeanPcs.Zk
