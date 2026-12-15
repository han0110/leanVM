/-
  LeanPcs.Zk.Hit.Defs

  The log of the ideal game of the real experiment, its public projections, the estimates on
  hidden leaves and the reduction of a hit to them.
-/

module

public import LeanPcs.Zk.Games.Experiment
import LeanVM.Protocol.Compile.Rom.Encoding

/-!
# The hit

The coupling (`prEvent_realGame_idealGame_le`) costs the probability of a hit in the ideal game of
`realZkGame` (`hitProb`). This module states the reduction of that probability to estimates on
leaves that the adversary has not seen.

* `loggedZkRun`: the ideal game with the log of each operation and its answer, and the shape of
  the words that the adversary chooses (`sizedZkGame`, the same game with its shape).
* `treeShapes`, `treeCallIndex`: the owner of each tree call of a run, read from its index among
  the tree calls. A run makes the tree calls of the trees in order, of the leaves of a tree in
  order and of the calls of a leaf hash in order.
* `firstBlock`, `LeafHidden`: the first Keccak block of a leaf, a leaf whose labels are the output
  of no installation of the record.
* `publicRecord`, `digestRecord`, `visiblePrefix`, `beforeTree`: the projections of the log that
  the estimates condition on. A prefix counts the entries of the log without its coins
  (`birthLog`).
* `RecordEstimate`, `BirthEstimate`, `PairEstimate`: the estimates that the algebra of the hidden
  leaves gives. `CapacityEstimate`, `InverseEstimate`: the estimates that the uniform answers of
  tree calls give.
* `hitBound`: the bound of the reduction.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The logged game -/

/-- The log of a run, a list of entries, each an operation with its answer. -/
abbrev ZkLog : Type := List ((op : EdgeOp KeccakState) × op.Answer)

/-- **The ideal game's oracles with a log**: each operation and its answer at the end. -/
noncomputable def logImpl :
    QueryImpl (edgeSpec KeccakState) (StateT (Table KeccakState × ZkLog) ProbComp) :=
  fun op ↦ StateT.mk fun s ↦ (fun z ↦ (z.1, z.2, s.2 ++ [⟨op, z.1⟩])) <$> (idealImpl op).run s.1

/-- **The ideal game with its log**, from the empty table. -/
noncomputable def loggedIdealRun {α : Type} (g : ZkComp α) : ProbComp (α × ZkLog) :=
  (fun z ↦ (z.1, z.2.2)) <$> (simulateQ logImpl g).run ([], [])

/-- **A run extends its log.** -/
theorem prefix_of_mem_support {α : Type} (g : ZkComp α) (s : Table KeccakState × ZkLog)
    {z : α × Table KeccakState × ZkLog} (hz : z ∈ support ((simulateQ logImpl g).run s)) :
    s.2 <+: z.2.2 := by
  induction g using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact List.prefix_refl _
  | query_bind op k ih =>
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    refine List.IsPrefix.trans ?_ (ih p.1 p.2 hz)
    simp only [OracleQuery.input_query, monadLift_self, logImpl, StateT.run_mk, support_map] at hp
    obtain ⟨w, -, rfl⟩ := hp
    exact List.prefix_append _ _

/-- The tree of `reservedTree` has its height and its word. -/
theorem reservedTree_height_word (height : ℕ) (word : Word)
    (s : Table KeccakState × ZkLog) {z : (Tree × List (List (KeccakState × KeccakState))) ×
      Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (reservedTree height word)).run s)) :
    z.1.1.height = height ∧ z.1.1.word = word := by
  simp only [reservedTree, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  exact ⟨rfl, rfl⟩

/-- **The real game after the choice of the words**, with the shape of the words. -/
def sizedTail (adversary : ZeroKnowledgeAdversary) (choice : CompletenessChoice)
    (state : adversary.State) : ZkComp (Bool × Shape) := do
  let r ← toZkComp (Model.Prover.sampleCommitRandomness choice.shape).toComp
  let commit ← zkCommit choice.shape choice.words r
  let (point, state) ←
    toZkComp (adversary.choosePoint choice state (commit.map (·.1.commitment)))
  let proof ← match commit with
    | none => pure none
    | some (committed, edges) => do
      let coins ← toZkComp (Model.Prover.sampleProveRandomness choice.shape).toComp
      zkOpen committed edges point coins (2 ^ 25)
  let bit ← toZkComp (adversary.distinguish state proof)
  pure (bit, choice.shape)

/-- **The real game with the shape** of the words that the adversary chooses. -/
def sizedZkGame (adversary : ZeroKnowledgeAdversary) : ZkComp (Bool × Shape) :=
  toZkComp adversary.chooseWords >>= fun p ↦ sizedTail adversary p.1.1 p.2

/-- **The logged ideal game of the real experiment**: its bit and shape, and its log. -/
noncomputable def loggedZkRun (adversary : ZeroKnowledgeAdversary) :
    ProbComp ((Bool × Shape) × ZkLog) :=
  loggedIdealRun (sizedZkGame adversary)

/-- **`sizedZkGame` without its shape** is `realZkGame`. -/
theorem map_fst_sizedZkGame (adversary : ZeroKnowledgeAdversary) :
    Prod.fst <$> sizedZkGame adversary = realZkGame adversary := by
  simp only [sizedZkGame, sizedTail, realZkGame, map_bind]
  congr; funext ⟨⟨_, _⟩, _⟩; congr; funext r; congr; funext commit; congr; funext point
  cases commit <;> simp

/-- **The erasure of the shape**: the logged run without the shape is the logged run of
`realZkGame`. -/
theorem map_loggedZkRun (adversary : ZeroKnowledgeAdversary) :
    (fun z ↦ (z.1.1, z.2)) <$> loggedZkRun adversary =
      loggedIdealRun (realZkGame adversary) := by
  rw [loggedZkRun, loggedIdealRun, loggedIdealRun, ← map_fst_sizedZkGame, simulateQ_map,
    StateT.run_map, Functor.map_map, Functor.map_map]

/-! ## The owners of the tree calls -/

/-- **The words of `K` in a leaf of the tree of level `i`** of `levels`: a word of each of the
`2^k` lanes at level `0`, the three words of each lane after it, with `g` at the last level. -/
def leafWords (levels : List Level) (i : ℕ) (level : Level) : ℕ :=
  if i = 0 then 2 ^ level.fold
  else 3 * (2 ^ level.fold + if i + 1 = levels.length then 1 else 0)

/-- **A leaf of level `0` has `2^k` words**, one of each lane. -/
theorem length_firstWord (level : Level) (message : Array K) (r : LaneRandomness K) (v : ℕ) :
    (Model.Prover.firstWord ((Model.Prover.levelLanes level message r).map fun lane ↦
      Model.Prover.encode level (lane.map ofK)) v).length = 2 ^ level.fold := by
  simp [Model.Prover.firstWord, Model.Prover.levelLanes]

/-- **The trees of a run of shape `shape`**, one for each level: the height of the tree and the
Keccak calls of the hash of each leaf, the whole blocks of its eight bytes a word and the padded
last block. -/
def treeShapes (shape : Shape) : List (ℕ × ℕ) :=
  let levels := Model.zkLevels shape.n shape.logInvRate
  levels.zipIdx.map fun (level, i) ↦ (level.logDomain, 8 * leafWords levels i level / rate + 1)

/-- **The index among the tree calls of a run** of call `b` of the hash of leaf `v` of tree `i`.
The trees come in order, the leaves of a tree in order, the calls of a leaf hash in order. -/
def treeCallIndex (shape : Shape) (i v b : ℕ) : ℕ :=
  (((treeShapes shape).take i).map fun (height, calls) ↦ 2 ^ height * calls).sum +
    v * ((treeShapes shape).getD i (0, 0)).2 + b

/-- **The entry of call `b` of leaf `v` of tree `i`** in a list of the tree calls of a run in
order, none if the call is not in the list or not in the trees. -/
def treeCallAt {α : Type} (shape : Shape) (calls : List α) (i v b : ℕ) : Option α :=
  match (treeShapes shape)[i]? with
  | some (height, count) =>
    if v < 2 ^ height ∧ b < count then calls[treeCallIndex shape i v b]? else none
  | none => none

/-- The edges of the tree calls of a log, in order. -/
def treeCalls (log : ZkLog) : List (KeccakState × KeccakState) :=
  log.filterMap fun
    | ⟨.reserve x, y⟩ => some (x, y)
    | _ => none

/-- The tree calls of two logs. -/
theorem treeCalls_append (l₁ l₂ : ZkLog) : treeCalls (l₁ ++ l₂) = treeCalls l₁ ++ treeCalls l₂ :=
  List.filterMap_append

/-- **The input of call `b` of the hash of leaf `v` of tree `i`** in a log. -/
def blockInput (shape : Shape) (log : ZkLog) (i v b : ℕ) : Option KeccakState :=
  (treeCallAt shape (treeCalls log) i v b).map Prod.fst

/-- **The answer of call `b` of the hash of leaf `v` of tree `i`** in a log, its label. -/
def blockOutput (shape : Shape) (log : ZkLog) (i v b : ℕ) : Option KeccakState :=
  (treeCallAt shape (treeCalls log) i v b).map Prod.snd

/-- **The first Keccak block of leaf `v` of tree `i`** of a log, the input of its first tree call,
none if the log has none. -/
def firstBlock (shape : Shape) (log : ZkLog) (i v : ℕ) : Option KeccakState :=
  blockInput shape log i v 0

/-! ## The projections of the log -/

/-- **A public entry of the log**: a call with its answer, the answer of a tree call without its
input, an installation. Coins and the inputs of tree calls, which hold the leaves, are not
public. -/
inductive PublicEntry where
  | call (q : PermutationQuery KeccakState) (answer : KeccakState)
  | label (y : KeccakState)
  | install (x y : KeccakState)

/-- The public entry of an entry of the log. -/
def publicEntry : ((op : EdgeOp KeccakState) × op.Answer) → Option PublicEntry
  | ⟨.call q, a⟩ => some (.call q a)
  | ⟨.reserve _, y⟩ => some (.label y)
  | ⟨.install x y, _⟩ => some (.install x y)
  | ⟨.coin _, _⟩ => none

/-- **The public record of a log**, the projection for the first block of a leaf. -/
def publicRecord (log : ZkLog) : List PublicEntry := log.filterMap publicEntry

/-- The labels of a record, the answers of its tree calls in order. -/
def recordLabels (h : List PublicEntry) : List KeccakState :=
  h.filterMap fun
    | .label y => some y
    | _ => none

/-- **The labels of a record** are the answers of its tree calls. -/
theorem recordLabels_publicRecord (L : ZkLog) :
    recordLabels (publicRecord L) = (treeCalls L).map Prod.snd := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨op, a⟩ := e
    cases op <;> simp_all [recordLabels, publicRecord, publicEntry, treeCalls, List.filterMap_cons]

/-- **Leaf `v` of tree `i` is hidden in the record `h`**: no installation in `h` has the label of
a call of the leaf hash in `h` as its output. An installation of the leaf, tried with success or
not, has it. -/
def LeafHidden (shape : Shape) (h : List PublicEntry) (i v : ℕ) : Prop :=
  ∀ b y, treeCallAt shape (recordLabels h) i v b = some y → ∀ x, PublicEntry.install x y ∉ h

/-- The digest part of a state: its first four lanes, the others zero. -/
def digestPart (y : KeccakState) : KeccakState := Vector.ofFn fun j ↦ if j.val < 4 then y[j] else 0

/-- A public entry with the digest part of its label only. -/
def PublicEntry.digestLabel : PublicEntry → PublicEntry
  | .label y => .label (digestPart y)
  | e => e

/-- **The record with the digest part of each label**, the projection for the later blocks and
the inverse calls. A label shows only its digest, at the leaf of a tree. -/
def digestRecord (log : ZkLog) : List PublicEntry := (publicRecord log).map PublicEntry.digestLabel

/-- **The log without its coins**. The coins hold the seeds of the trees that are not born, which
the log of the calls and tree calls does not fix. -/
def birthLog (log : ZkLog) : ZkLog :=
  log.filter fun e ↦ match e.1 with
    | .coin _ => false
    | _ => true

/-- **The first `k` entries of a log without its coins**, the prefix that the record estimates
condition on. A coin takes no index, so each call of a run has exactly one index. -/
def visiblePrefix (log : ZkLog) (k : ℕ) : ZkLog := (birthLog log).take k

/-- The entries of a log before its tree call of index `m`, the whole log if it has no such call. -/
def beforeReserve : ℕ → ZkLog → ZkLog
  | _, [] => []
  | m, e :: rest => match e with
    | ⟨.reserve _, _⟩ => if m = 0 then [] else e :: beforeReserve (m - 1) rest
    | _ => e :: beforeReserve m rest

/-- **The log before the birth of tree `i`**, the projection for the birth estimate: the log
without its coins up to the first tree call of the tree, all of it if that call does not come. -/
def beforeTree (shape : Shape) (i : ℕ) (log : ZkLog) : ZkLog :=
  beforeReserve (treeCallIndex shape i 0 0) (birthLog log)

/-! ## The estimates -/

/-- **The record estimate at the first block** of a leaf of tree `i`. In the logged game, the shape
is `shape`, the public record of the first `k` entries without coins is `h`, and the first block
of a leaf that `h` leaves hidden is `x`, with at most the probability of the first two times
`|K|^-6`. The proof shifts the seeds of the lanes of the tree by a seed polynomial that is zero
at the installed positions and one at the leaf, which keeps the record, as no live edge reads a
hidden leaf. -/
def RecordEstimate (adversary : ZeroKnowledgeAdversary) (i : ℕ) : Prop :=
  ∀ (shape : Shape) (k v : ℕ) (h : List PublicEntry) (x : KeccakState), LeafHidden shape h i v →
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ publicRecord (visiblePrefix z.2 k) = h ∧
        firstBlock shape z.2 i v = some x] ≤
      Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ publicRecord (visiblePrefix z.2 k) = h] *
        ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹

/-- **The estimate at the birth of tree `i`**. In the logged game, the shape is `shape`, the log
without coins before the first tree call of the tree is `L`, and the first block of a leaf of the
tree is `x`, with at most the probability of the first two times `|K|^-6`. Nothing before the
birth reads the seeds of the tree, and they do not decide whether the birth comes, so each lane
is uniform at each position. -/
def BirthEstimate (adversary : ZeroKnowledgeAdversary) (i : ℕ) : Prop :=
  ∀ (shape : Shape) (v : ℕ) (L : ZkLog) (x : KeccakState),
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ beforeTree shape i z.2 = L ∧
        firstBlock shape z.2 i v = some x] ≤
      Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ beforeTree shape i z.2 = L] *
        ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹

/-- **The estimate for two leaves of tree `i`**: the shape is `shape` and two leaves at distinct
positions have one first block, with at most the probability of the first times `|K|^-6`. A seed
polynomial that is one at `v` and zero at `w` moves the first block of `v` alone. -/
def PairEstimate (adversary : ZeroKnowledgeAdversary) (i : ℕ) : Prop :=
  ∀ (shape : Shape) (v w : ℕ), v ≠ w →
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ (firstBlock shape z.2 i v).isSome ∧
        firstBlock shape z.2 i v = firstBlock shape z.2 i w] ≤
      Pr{let z ← loggedZkRun adversary}[z.1.2 = shape] * ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹

/-- **The estimate at a later block** of a hidden leaf: the shape is `shape`, the record with
digests of the first `k` entries without coins is `h`, the leaf is hidden, and the input of call
`b > 0` of its hash is `x`, with at most the probability of the first two times `2^-512`. The
capacity of the input is that of the answer of the call before, which no digest and no live
edge shows. -/
def CapacityEstimate (adversary : ZeroKnowledgeAdversary) : Prop :=
  ∀ (shape : Shape) (k i v b : ℕ) (h : List PublicEntry) (x : KeccakState), 0 < b →
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ digestRecord (visiblePrefix z.2 k) = h ∧
        LeafHidden shape (publicRecord (visiblePrefix z.2 k)) i v ∧
        blockInput shape z.2 i v b = some x] ≤
      Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧
        digestRecord (visiblePrefix z.2 k) = h] / 2 ^ 512

/-- **The estimate at a label** of a hidden leaf: the shape is `shape`, the record with digests
of the first `k` entries without coins is `h`, the leaf is hidden, and the answer of call `b` of
its hash is `y`, with at most the probability of the first two times `2^-1344`. The `21` lanes
after the digest of the answer are uniform, and no digest and no live edge shows them. -/
def InverseEstimate (adversary : ZeroKnowledgeAdversary) : Prop :=
  ∀ (shape : Shape) (k i v b : ℕ) (h : List PublicEntry) (y : KeccakState),
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ digestRecord (visiblePrefix z.2 k) = h ∧
        LeafHidden shape (publicRecord (visiblePrefix z.2 k)) i v ∧
        blockOutput shape z.2 i v b = some y] ≤
      Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧
        digestRecord (visiblePrefix z.2 k) = h] / 2 ^ 1344

/-! ## The reduction -/

/-- **The hit bound** at `B` calls and tree calls, a term for each class of a first hit: a call
at the first block of a hidden leaf, a tree call at a first block, two leaves of one tree with one
first block (`|K|^-6`, `B²` pairs each); a call at a later block of a hidden leaf, a tree call at
or against a later block (`2^-512`); an inverse call at a label of a hidden leaf (`2^-1344`); a
fresh answer at an endpoint of the table (`2^-1599`), which a blocked installation before any
earlier hit needs. -/
noncomputable def hitBound (B : ℕ) : ℝ≥0∞ :=
  ((3 * B ^ 2 : ℕ) : ℝ≥0∞) * ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ +
    ((3 * B ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((B ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 1344 +
    ((B ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 1599

/-- **The sum of the terms**, the hit and the coupling's `B² / 2^1600`, at most `8 B² / 2^384`. -/
theorem hitBound_add_le (B : ℕ) :
    hitBound B + ((B ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card KeccakState ≤
      ((8 * B ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
  have low : ∀ (a m : ℕ), 386 ≤ m → (a : ℝ≥0∞) / 2 ^ m ≤ (a : ℝ≥0∞) / 2 ^ 386 := fun _ _ hm ↦
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) hm) _
  have four : (2 : ℝ≥0∞) ^ 386 = 2 ^ 384 * 4 := by
    rw [show 386 = 384 + 2 from rfl, pow_add]; congr 1; norm_num
  have first : ((3 * B ^ 2 : ℕ) : ℝ≥0∞) * ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ =
      ((3 * B ^ 2 * 4 : ℕ) : ℝ≥0∞) / 2 ^ 386 := by
    rw [Rom.card_K, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv, four,
      Nat.cast_mul (3 * B ^ 2) 4, Nat.cast_ofNat,
      ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  rw [hitBound, first, Rom.card_vec 25 _, Nat.cast_pow 2 (64 * 25), Nat.cast_ofNat]
  calc _ ≤ ((3 * B ^ 2 * 4 : ℕ) : ℝ≥0∞) / 2 ^ 386 + ((3 * B ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 386 +
        ((B ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 386 + ((B ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 386 +
        ((B ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 386 := by
        refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_ <;>
          exact low _ _ (by norm_num)
    _ = ((18 * B ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 386 := by
        simp only [ENNReal.div_add_div_same, ← Nat.cast_add]
        congr 2
        ring
    _ ≤ ((8 * B ^ 2 * 4 : ℕ) : ℝ≥0∞) / 2 ^ 386 :=
        ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
    _ = _ := by
        rw [Nat.cast_mul, Nat.cast_ofNat, four,
          ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]

/-! ## The definitions are not vacuous -/

/-- The trees of `2^16` words at the rate exponent `1`: one call a leaf at level `0`, three at level
`1`, four at the last level, with `g`. -/
example : treeShapes ⟨16, 1⟩ = [(13, 1), (12, 3), (11, 4)] := by decide +kernel

/-- The tree calls of an honest run on `2^32` words at the rate exponent `1`, below `2^30`. -/
example :
    ((treeShapes ⟨32, 1⟩).map fun (height, calls) ↦ 2 ^ height * calls).sum = 935329792 := by
  decide +kernel

/-! ## The facts of the projections -/

/-- **Dropping the coins keeps the tree calls**, so the owner of a tree call by its index is the
same in the log and in its prefixes without coins. -/
theorem treeCalls_birthLog (log : ZkLog) : treeCalls (birthLog log) = treeCalls log := by
  induction log with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨op, a⟩ := e
    cases op <;> simp_all [birthLog, treeCalls]

/-- **Dropping the coins keeps the public record.** -/
theorem publicRecord_birthLog (log : ZkLog) : publicRecord (birthLog log) = publicRecord log := by
  induction log with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨op, a⟩ := e
    cases op <;> simp_all [birthLog, publicRecord, publicEntry, List.filterMap_cons]

/-- **The record of a visible prefix is a prefix of the record**: the record of the first `k`
entries without coins is the first `k` entries of the record, with exactly `k` entries when the
log has at least `k` entries that are not coins. -/
theorem publicRecord_visiblePrefix (log : ZkLog) (k : ℕ) :
    publicRecord (visiblePrefix log k) = (publicRecord log).take k := by
  rw [visiblePrefix]
  induction log generalizing k with
  | nil => simp [birthLog, publicRecord]
  | cons e rest ih =>
    obtain ⟨op, a⟩ := e
    cases op
    case coin => simpa [birthLog, publicRecord, publicEntry, List.filterMap_cons] using ih k
    all_goals cases k <;> simp_all [birthLog, publicRecord, publicEntry]

/-- **Two labels with one digest have one entry in the digest record.** -/
theorem digestPart_eq {y y' : KeccakState} (h : ∀ j : Fin 25, j.val < 4 → y[j] = y'[j]) :
    digestPart y = digestPart y' := by
  ext j hj
  simp only [digestPart, Vector.getElem_ofFn]
  split_ifs with h4
  · exact h ⟨j, hj⟩ h4
  · rfl

end

end LeanPcs.Zk
