import Security.LeanPcsSoundness
import Security.LeanPcsCompleteness
import Security.LeanPcsZeroKnowledge
import LeanPcs.Fast.Verifier
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Tests: the end statements of leanPCS

The checks that the end statements of leanPCS (`Security/LeanPcsSoundness.lean`,
`Security/LeanPcsCompleteness.lean`, `Security/LeanPcsZeroKnowledge.lean`) mean something, in
order:

* The scope is not empty: one valid shape, one choice in scope, and one adversary of each
  experiment that meets its query budget (`QueriesAtMost`).
* The rejected cases: an invalid shape, which `decodeClaim` and the verifier reject, next to a
  valid shape that `decodeClaim` accepts.
* The extraction relation: `BreaksKnowledgeSoundness` on accepted outcomes with the zero words,
  a break exactly where a value of the commitment at an out-of-domain point does not match or the
  points are missing, and no break on an outcome that is not accepted.
* The bounds: an upper bound on each at `Q = 0`, and each below `1` on the range its docstring
  states.
* The constants of the bounds, one kernel evaluation over all `68` sizes and rates: upper bounds on
  the calls of `π` of the verifier and of the honest prover, the pad cells of each code switch, and
  a combinatorial estimate of the free words of the first Keccak block of a leaf. The probabilistic
  claim on these words is the proofs' work.
-/

namespace LeanPcsTests.Security

open LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-! ## The scope is not empty -/

/-- The shape of `2^16` words at the rate `1/2`. -/
def shape16 : Shape := ⟨16, 1⟩

/-- **`shape16` is valid.** -/
theorem shape16_valid : shape16.Valid := by decide

/-- The zero words on a shape. -/
def zeroChoice (shape : Shape) : CompletenessChoice := ⟨shape, Vector.replicate _ 0⟩

/-- **The zero words on a valid shape are in scope.** -/
theorem zeroChoice_valid {shape : Shape} (h : shape.Valid) : (zeroChoice shape).Valid := h

/-- **A choice in scope.** -/
example : (zeroChoice shape16).Valid := zeroChoice_valid shape16_valid

/-- A root of zeros. -/
def zeroRoot : Digest256 := Vector.replicate 4 0

/-- The claim `f(0) = 0` on `2^n` words. -/
def zeroClaim (n : Nat) : PcsClaim n := ⟨Vector.replicate n 0, 0⟩

/-- **A knowledge-soundness adversary of one call**: `π x`, then the zero root and the zero claim on
`shape16`, with an empty proof. -/
def oneQueryKnowledgeSoundness (x : KeccakState) : KnowledgeSoundnessAdversary where
  State := KeccakState
  commit := (fun y ↦ ((shape16, ⟨zeroRoot, 0, 0⟩), y)) <$> Rpm.queryPermutation x
  «open» := fun shape _ ↦ pure (zeroClaim shape.n, [])

theorem oneQueryKnowledgeSoundness_queries (x : KeccakState) :
    (oneQueryKnowledgeSoundness x).QueriesAtMost 1 :=
  ⟨Nat.le_refl 1, fun _ ↦ trivial⟩

/-- **A completeness adversary of one call**: `π x`, then the zero words on `shape16` and the zero
point. -/
def oneQueryCompleteness (x : KeccakState) : CompletenessAdversary where
  State := KeccakState
  chooseWords := (fun y ↦ (zeroChoice shape16, y)) <$> Rpm.queryPermutation x
  choosePoint := fun choice _ _ ↦ pure (Vector.replicate choice.shape.n 0)

theorem oneQueryCompleteness_queries (x : KeccakState) :
    (oneQueryCompleteness x).QueriesAtMost 1 :=
  fun _ ↦ ⟨Nat.le_refl 1, fun _ ↦ trivial⟩

/-- **A zero-knowledge adversary of one call**: `π x`, then the zero words on `shape16`, the zero
point, and the bit that says whether a proof came. -/
def oneQueryZeroKnowledge (x : KeccakState) : ZeroKnowledgeAdversary where
  State := KeccakState
  chooseWords := (fun y ↦ (⟨zeroChoice shape16, zeroChoice_valid shape16_valid⟩, y)) <$>
    Rpm.queryPermutation x
  choosePoint := fun choice state _ ↦ pure (Vector.replicate choice.shape.n 0, state)
  distinguish := fun _ proof ↦ pure proof.isSome

theorem oneQueryZeroKnowledge_queries (x : KeccakState) :
    (oneQueryZeroKnowledge x).QueriesAtMost 1 :=
  fun _ _ ↦ ⟨Nat.le_refl 1, fun _ ↦ trivial⟩

/-! ## The rejected cases -/

/-- Keccak-f[1600] in `Id`. -/
def keccakF (state : KeccakState) : Id KeccakState := pure (keccakF1600 state)

/-! `decodeClaim` rejects the invalid shape `n = 15` on the bytes of the zero claim, and accepts
`n = 16`. The verifier rejects the invalid shape. -/

#guard (decodeClaim 1 (claimBytes ⟨15, 1⟩ ⟨zeroRoot, 0, 0⟩ (zeroClaim 15))).isNone
#guard (decodeClaim 1 (claimBytes ⟨16, 1⟩ ⟨zeroRoot, 0, 0⟩ (zeroClaim 16))).isSome

#guard !(Id.run
  (leanPcsVerifier keccakF 1 (claimBytes ⟨15, 1⟩ ⟨zeroRoot, 0, 0⟩ (zeroClaim 15)) []))

/-! ## The extraction relation -/

/-- The extractor that gives the zero words. -/
def zeroExtractor : CommitTimeExtractor := fun shape _ _ ↦ some (Vector.replicate (2 ^ shape.n) 0)

/-- An outcome on `2^1` words with the zero claim, the out-of-domain points `oodPoints`, the values
`y_0`, `y_1` of the commitment and the verdict `accepted`. -/
def smallOutcome (oodPoints : Option (List E × List E)) (y0 y1 : E) (accepted : Bool) :
    ExperimentOutcome :=
  ⟨⟨1, 1⟩, ⟨zeroRoot, y0, y1⟩, oodPoints, zeroClaim 1, accepted, []⟩

/-- The value of the zero words at the point `[0]` is `0`. -/
theorem zeroWords_eval :
    LeanVM.Protocol.Verifier.multilinearEval ((Vector.replicate (2 ^ 1) (0 : K)).toList.map ofK)
      [0] = 0 := by
  decide

/-- **Matching values, no break.** -/
example : ¬ BreaksKnowledgeSoundness zeroExtractor (smallOutcome (some ([0], [0])) 0 0 true) :=
  fun h ↦ h.2 ⟨_, rfl, zeroWords_eval, ([0], [0]), rfl, zeroWords_eval, zeroWords_eval⟩

/-- **A wrong value `y_0`, a break.** -/
example : BreaksKnowledgeSoundness zeroExtractor (smallOutcome (some ([0], [0])) 1 0 true) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, ⟨⟩, -, _, ⟨⟩, h, -⟩
  exact absurd (zeroWords_eval.symm.trans h) (by decide : (0 : E) ≠ 1)

/-- **A wrong value `y_1`, a break.** -/
example : BreaksKnowledgeSoundness zeroExtractor (smallOutcome (some ([0], [0])) 0 1 true) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, ⟨⟩, -, _, ⟨⟩, -, h⟩
  exact absurd (zeroWords_eval.symm.trans h) (by decide : (0 : E) ≠ 1)

/-- **No out-of-domain points, a break.** -/
example : BreaksKnowledgeSoundness zeroExtractor (smallOutcome none 0 0 true) :=
  ⟨rfl, fun ⟨_, _, _, _, h, _⟩ ↦ nomatch h⟩

/-- **A rejected outcome, no break.** -/
example : ¬ BreaksKnowledgeSoundness zeroExtractor (smallOutcome (some ([0], [0])) 1 1 false) :=
  fun h ↦ nomatch h.1

/-! ## The bounds

An upper bound on each bound at `Q = 0`. -/

#guard knowledgeSoundnessBound 0 < 1 / 2 ^ 113
#guard completenessBound 0 < 1 / 2 ^ 156
#guard zeroKnowledgeBound 0 < 1 / 2 ^ 312

/-- **The knowledge-soundness bound is below `1`** for every `Q ≤ 2^126`. -/
theorem knowledgeSoundnessBound_lt_one {Q : Nat} (hQ : Q ≤ 2 ^ 126) :
    knowledgeSoundnessBound Q < 1 := by
  have h : (Q : Rat) ≤ 2 ^ 126 := by exact_mod_cast hQ
  unfold knowledgeSoundnessBound
  calc _ ≤ ((2 : Rat) ^ 126 + 2 ^ 14) / 2 ^ 128 +
        5 * ((2 : Rat) ^ 126 + 2 ^ 14) ^ 2 / 2 ^ 256 := by gcongr
    _ < 1 := by norm_num

set_option exponentiation.threshold 512 in
/-- **The completeness bound is below `1`** for every `Q ≤ 2^190`. -/
theorem completenessBound_lt_one {Q : Nat} (hQ : Q ≤ 2 ^ 190) : completenessBound Q < 1 := by
  have h : (Q : Rat) ≤ 2 ^ 190 := by exact_mod_cast hQ
  unfold completenessBound
  calc _ ≤ ((2 : Rat) ^ 190 + 2 ^ 34) / 2 ^ 320 + ((2 : Rat) ^ 190 + 2 ^ 34) / 2 ^ 191 +
        ((2 : Rat) ^ 190 + 2 ^ 34) ^ 2 / 2 ^ 508 := by gcongr
    _ < 1 := by norm_num

set_option exponentiation.threshold 512 in
/-- **The zero-knowledge bound is below `1`** for every `Q ≤ 2^190`. -/
theorem zeroKnowledgeBound_lt_one {Q : Nat} (hQ : Q ≤ 2 ^ 190) : zeroKnowledgeBound Q < 1 := by
  have h : (Q : Rat) ≤ 2 ^ 190 := by exact_mod_cast hQ
  unfold zeroKnowledgeBound
  calc _ ≤ 8 * ((2 : Rat) ^ 190 + 2 ^ 34) ^ 2 / 2 ^ 384 := by gcongr
    _ < 1 := by norm_num

/-! ## The constants of the bounds

Upper bounds on the calls of `π`, from the structure of the verifier and the honest prover: an
absorbed scalar costs at most one call, a squeeze one, a check of a proof of work two
(`absorbNonce`), a search of `fuel` nonces `2 fuel + 2`, a hash of `b` bytes `b / 136 + 1`, a tree
of `2^h` leaves of `w` words its leaves and its `2^h - 1` inner nodes, an opening of `t` queries at
most `t` leaves and `min(t, 2^(h - l - 1))` nodes at each level `l`. -/

/-- The calls of a Keccak-256 hash of `bytes` bytes. -/
def hashCalls (bytes : Nat) : Nat := bytes / rate + 1

/-- The calls of a Merkle tree of `2^height` leaves of `words` words. -/
def treeCalls (height words : Nat) : Nat := 2 ^ height * hashCalls (8 * words) + (2 ^ height - 1)

/-- An upper bound on the calls of an opening of `queries` leaves of `words` words in a tree of
`2^height` leaves. -/
def openingCalls (height words queries : Nat) : Nat :=
  queries * hashCalls (8 * words) +
    ((List.range height).map fun l ↦ min queries (2 ^ (height - l - 1))).sum

/-- The words of a leaf of level `i` of `levels`: one a lane at level `0`, three a lane after it,
with the lane `g` at the last level. -/
def leafWords (levels : List Level) (i : Nat) (level : Level) : Nat :=
  if i = 0 then 2 ^ level.fold
  else 3 * 2 ^ level.fold + if i + 1 = levels.length then 3 else 0

/-- An upper bound on the calls of the sponge and the openings of `verifyWhir` at level `i`
(`sumcheckRounds`, then `codeSwitch` or `baseCase`). -/
def levelCalls (levels : List Level) (i : Nat) (level : Level) : Nat :=
  let querySamples := (level.queries + 192 / level.logDomain - 1) / (192 / level.logDomain)
  let opening := openingCalls level.logDomain (leafWords levels i level) level.queries
  2 + 3 * level.fold + opening + 3 + querySamples +
    if i + 1 < levels.length then 2 + level.logLaneLen + level.padLen + 1 + 1
    else 2 + level.laneLen + 3 * level.mainVars

/-- An upper bound on the calls of `verifyWhir` of a shape. -/
def programCalls (shape : Shape) : Nat :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  (levels.zipIdx.map fun (level, i) ↦ levelCalls levels i level).sum

/-- The calls of the out-of-domain points and of the seed of an opening. -/
def seedCalls (shape : Shape) : Nat :=
  2 * shape.n + hashCalls (2 + 32 + 48 + 24 * shape.n + 24) + 1

/-- **An upper bound on the calls of the verifier** (`verifyWith`). -/
def verifierCalls (shape : Shape) : Nat :=
  seedCalls shape + programCalls shape

/-- **An upper bound on the calls of the honest commitment** (`Prover.commit`): the tree of level
`0` and the out-of-domain points. -/
def commitCalls (shape : Shape) : Nat :=
  match (ladder shape.n shape.logInvRate).getD [] with
  | first :: _ => treeCalls first.logDomain (2 ^ first.fold) + 2 * shape.n
  | [] => 0

/-- **An upper bound on the calls of the honest opening** (`Prover.prove`) at `2^25` nonces per
grind: the points and the seed, the trees of the later levels, a search at each level, the prover's
run (`runFrom`) and the check run (`run`), each at most the calls of `verifyWhir`. -/
def openCalls (shape : Shape) : Nat :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  seedCalls shape +
    ((levels.zipIdx.drop 1).map fun (level, i) ↦
      treeCalls level.logDomain (leafWords levels i level)).sum +
    levels.length * (2 * 2 ^ 25 + 2) + 2 * programCalls shape

/-- A combinatorial estimate of the free words of the first Keccak block (`17` words) of a level-0
leaf that the opening does not open: one word of each of the first `min shape.lanes 17` lanes, less
`3` for the mask sum. -/
def firstBlockFreeWords (shape : Shape) : Nat := min shape.lanes 17 - 3

/-- A combinatorial estimate of the free words of the first Keccak block of a leaf of a later level:
three words of each lane in the block (at most `5` lanes) less one lane. -/
def laterBlockFreeWords (level : Level) : Nat := 3 * (min (2 ^ level.fold) (17 / 3) - 1)

/-- **The constants of one shape**: at least one level, at most `2^14` calls of the verifier and the
out-of-domain sampling of the commit stage, at most `2^34` calls of the honest commitment, opening
and verifier, at most `6` code switches, each with at least one pad cell, at least `6` free words in
the first block of a level-0 leaf and `12` in that of a later leaf. -/
def constantsOK (shape : Shape) : Bool :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  !levels.isEmpty && decide (verifierCalls shape + 2 * shape.n ≤ 2 ^ 14) &&
    decide (commitCalls shape + openCalls shape + verifierCalls shape ≤ 2 ^ 34) &&
    decide (levels.length ≤ 7) && levels.dropLast.all (fun level ↦ decide (1 ≤ level.padLen)) &&
    decide (6 ≤ firstBlockFreeWords shape) &&
    (levels.drop 1).all fun level ↦ decide (12 ≤ laterBlockFreeWords level)

/-- **The constants hold at every valid shape.** -/
theorem constantsOK_all :
    ∀ n < maxVariables + 1, ∀ logInvRate < 5, minVariables ≤ n → 1 ≤ logInvRate →
      constantsOK ⟨n, logInvRate⟩ = true := by
  decide +kernel

/-! The maxima of these upper bounds, at `2^32` words: the verifier at the rate `1/2`, the honest
prover and the verifier at the rate `1/16`. A code switch with one pad cell, at `2^16` words and the
rate `1/16`. -/

#guard verifierCalls ⟨32, 1⟩ = 9633
#guard commitCalls ⟨32, 4⟩ + openCalls ⟨32, 4⟩ + verifierCalls ⟨32, 4⟩ = 10083122274
#guard ((ladder 16 4).getD []).dropLast.map (·.padLen) = [1, 8]

end LeanPcsTests.Security
