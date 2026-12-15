/-
  LeanPcs.Parameters.Budget

  The call budget of the honest prover at every size and rate exponent in scope.
-/

module

public import LeanPcs.Parameters.Shape
import Mathlib.Data.Nat.Notation

/-!
# The call budget of the honest prover

`Zk/Games/Budget.lean` bounds the calls of the honest commitment and opening by the weights of
their programs. This module holds those weights and checks the budget `2^34` at every size and
rate exponent in scope with one kernel evaluation (`budgetOK_all`).

* `levelsCalls`: the weight of the levels of an opening at the weights of a run.
* `runWeights`, `replayWeights`: the weights of the run of the honest program and of the replay.
* `commitCalls`, `openCalls`: the calls of the honest commitment and opening of `2^n` words.
* `openFits`: the commitments of the levels fit the heights and widths of the weights.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **The weights of a run.** A grind weighs `grind`, a commitment of height `h` weighs
`commit h`, an opening weighs `query` for each position, a read and a sample weigh one. -/
structure Weights where
  grind : ℕ
  commit : ℕ → ℕ
  query : ℕ

/-- **The weight of the levels** (`whirLevels`) at the weights `w`. Each level weighs its mask
sum, `ε` and its rounds, then the base case or the code switch. The out-of-domain point of a code
switch weighs `log2 N_i`, at least its `⌈log₂ laneLen⌉` coordinates (`levelsFit`). -/
def levelsCalls (w : Weights) : List Level → ℕ
  | [] => 0
  | [level] => 2 + 3 * level.fold + 2 + level.laneLen + w.grind + level.queries +
      w.query * level.queries + 3 * level.mainVars
  | level :: next :: rest => 2 + 3 * level.fold + w.commit next.logDomain +
      level.logDomain + level.padLen + 1 + w.grind + level.queries + 1 +
      w.query * level.queries + levelsCalls w (next :: rest)

/-- The commitments of the levels after the first have height at most `height` and rows of at
most `width` words, and each level before the last has a lane of at most `N_i` cells. -/
def levelsFit (height width : ℕ) : List Level → Bool
  | level :: next :: rest =>
    decide (level.laneLen ≤ 2 ^ level.logDomain ∧ next.logDomain ≤ height ∧
      3 * 2 ^ next.fold ≤ width) &&
      levelsFit height width (next :: rest)
  | _ => true

/-- **The weights of the run of the honest program**, bounds on its calls. A grind searches at most
`fuel` nonces, a tree with rows of at most `width` words costs at most its leaf hashes, its levels
and two absorptions of its root, and an installation is free. -/
def runWeights (fuel width : ℕ) : Weights :=
  ⟨2 * fuel + 2, fun h ↦ 2 ^ h * (8 * width / rate + 2) + 2, 0⟩

/-- **The weights of the replay**, bounds on its calls. A grind and a commitment absorb two
scalars, and each position of an opening hashes a completed leaf of at most `width + 3` words and
at most `height` pairs of digests. -/
def replayWeights (height width : ℕ) : Weights :=
  ⟨2, fun _ ↦ 2, (1 + height) * (8 * (width + 3) / rate + 1)⟩

/-- A bound on the words of a row of each level after the first: the largest `3 (2^k + 1)` over
them, `k` the fold of the level. -/
def tailWidth (levels : List Level) : ℕ :=
  (levels.tail.map fun level ↦ 3 * (2 ^ level.fold + 1)).foldr max 0

/-- The width of the replay of `2^n` words: the lanes of level `0` and the rows after it. -/
def openWidth (n : ℕ) (levels : List Level) : ℕ :=
  max (2 ^ firstFold n) (tailWidth levels)

/-- **The levels of `2^n` words fit the bounds of `openCalls`** at the rate exponent
`logInvRate`. -/
def openFits (n logInvRate : ℕ) : Bool :=
  match Model.zkLevels n logInvRate with
  | first :: rest =>
    levelsFit first.logDomain (openWidth n (first :: rest)) (first :: rest) &&
      rest.all fun next ↦ decide (3 * (2 ^ next.fold + 1) ≤ tailWidth (first :: rest))
  | [] => true

/-- **The calls of the honest commitment** of `2^n` words: the tree of level `0`, with leaves of
at most `2^k_0` words, and the `2 n` hashes of the out-of-domain points. -/
def commitCalls (n logInvRate : ℕ) : ℕ :=
  match Model.zkLevels n logInvRate with
  | first :: _ => 2 ^ first.logDomain * (8 * 2 ^ firstFold n / rate + 2) + 2 * n
  | [] => 0

/-- **The calls of the honest opening** of `2^n` words over `fuel` nonces per grind: the
out-of-domain points, the seed (a hash of at most `106 + 24 n` bytes and one call), the run of
the honest program and the replay. -/
def openCalls (n logInvRate fuel : ℕ) : ℕ :=
  match Model.zkLevels n logInvRate with
  | first :: rest =>
    2 * n + ((106 + 24 * n) / rate + 2) +
      levelsCalls (runWeights fuel (tailWidth (first :: rest))) (first :: rest) +
      levelsCalls (replayWeights first.logDomain (openWidth n (first :: rest))) (first :: rest)
  | [] => 0

/-- **The budget of every size and rate exponent in scope**: the levels fit, and the honest
commitment and the opening each make at most `2^33` calls at `2^25` nonces per grind. -/
theorem budgetOK_all : ∀ n < maxVariables + 1, ∀ logInvRate < 5, minVariables ≤ n → 1 ≤ logInvRate →
    openFits n logInvRate = true ∧ commitCalls n logInvRate ≤ 2 ^ 33 ∧
      openCalls n logInvRate (2 ^ 25) ≤ 2 ^ 33 := by
  decide +kernel

/-- The budget of a size and rate exponent in scope. -/
theorem budgetOK_of {shape : Shape} (h : shape.Valid) :
    openFits shape.n shape.logInvRate = true ∧ commitCalls shape.n shape.logInvRate ≤ 2 ^ 33 ∧
      openCalls shape.n shape.logInvRate (2 ^ 25) ≤ 2 ^ 33 :=
  budgetOK_all shape.n (Nat.lt_succ_of_le h.2.1) shape.logInvRate (Nat.lt_succ_of_le h.2.2.2)
    h.1 h.2.2.1

end

end LeanPcs.Zk
