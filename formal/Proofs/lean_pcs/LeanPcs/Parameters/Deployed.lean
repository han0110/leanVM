/-
  LeanPcs.Parameters.Deployed

  The codes of the levels of every size and rate exponent in scope at the thresholds of the query
  search, and the numerical facts of the soundness chain.
-/

module

public import LeanPcs.Parameters.Johnson
public import LeanPcs.Parameters.Shape
public import LeanPcs.Sound.Spec
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.AffineLines.JohnsonBridge
import LeanVM.Protocol.Field
import LeanVM.Protocol.Whir.Params.Deployed

/-!
# The deployed codes of the opening

Level `i` of `2^n` words at the rate exponent `logInvRate` is the code `zkCodes n logInvRate i`: the
level of `zkLevels n logInvRate` with ArkLib's Johnson threshold `A_i` at the multiplicity `mult_i`
of `zkSlackTable` (`Parameters/Johnson.lean`). The table is untrusted data, written by
`scripts/GenSlacks.lean`. The exception count `zkExc n logInvRate i` is ArkLib's
`johnsonExceptionCount` at `A_i`, the count of ArkLib's `lineExactAgreementBound_johnson`.

`zkCheck n logInvRate logE bits` checks these facts in natural numbers at `|E| = 2^logE`.

* Each level has `3 ≤ mult_i`, `1 ≤ dim_i − 1`, `dim_i + 1 ≤ N_i`, `A_i ≤ N_i`, `1 ≤ t_i`, the
  Johnson gap and a domain in `K` (`levelCertOK`).
* Each row of `zkErrors` is at most `2^-bits` (`rowsOK`), with the fold rows
  `(2^(k_i − j) ⌊B_i⌋ + 2 L_i) / |E|` of leanVM's `eFold`.
* The commitment row has at most `2^26` pairs of list members.
* The query table has one count for each level, there are at least three levels, and each level
  before the last has `seedMaskAuxLen + padLen ≤ 2^(d_i)` (`ladderRoomOK`).

`zkCheck_all` runs it by one kernel evaluation on every size and rate exponent in scope at
`|E| = cardE` and `securityBits`. From it come `zkErrMax_le`, `zkNumOK`, `eCommit_le`, and
`zkLadderOK_of_line`, whose one hypothesis is the line-exact bound at `(A_i, B_i)`. `johnson_hyps`
gives the hypotheses of `lineExactAgreementBound_johnson` at each level, and
`lineExactAgreementBound_zkCodes` the bound.
-/

namespace LeanPcs.Params

open LeanVM.Parameters LeanPcs.Sound ReedSolomon.HiddenDerivative
open LeanVM.Protocol.Compile (securityBits)
open scoped ENNReal

@[expose] public section

/-! ## The levels and their thresholds -/

/-- The multiplicities of the levels, entry `logInvRate - 1`, `n - minVariables` for the levels of
`Model.zkLevels n logInvRate` (`scripts/GenSlacks.lean`). -/
def zkSlackTable : List (List (List Nat)) := [
  [[292, 50, 30], [292, 50, 30], [292, 50, 30], [246, 41, 60], [245, 21, 16, 29], [191, 27, 21, 8],
   [174, 139, 23, 8], [225, 63, 9, 9], [188, 49, 7, 7, 4], [174, 45, 41, 23, 4],
   [168, 43, 30, 8, 3], [110, 42, 26, 6, 3], [109, 41, 25, 5, 6, 5], [109, 41, 24, 5, 4, 5],
   [82, 41, 24, 5, 3, 3], [82, 41, 23, 4, 3, 3], [66, 41, 23, 4, 3, 3, 3]],
  [[131, 18, 12], [131, 18, 12], [131, 18, 12], [98, 58, 12], [191, 15, 8, 15], [114, 51, 6, 8],
   [95, 31, 9, 6], [87, 26, 6, 4], [84, 24, 59, 4, 16], [83, 23, 30, 9, 4], [82, 22, 24, 5, 4],
   [81, 22, 22, 4, 7], [81, 22, 21, 4, 3, 3], [41, 22, 21, 4, 3, 3], [41, 22, 21, 4, 3, 3],
   [41, 22, 21, 4, 3, 3], [41, 22, 4, 4, 3, 3, 3]],
  [[123, 22, 13], [123, 22, 13], [123, 22, 13], [56, 42, 29], [44, 16, 8, 44], [40, 12, 10, 8],
   [38, 10, 5, 38], [37, 10, 38, 16], [37, 10, 19, 4, 3], [37, 10, 15, 19, 18], [36, 9, 13, 8, 3],
   [36, 9, 13, 6, 4], [36, 9, 13, 5, 3, 3], [36, 9, 12, 5, 3, 4], [36, 9, 12, 5, 3, 3],
   [36, 9, 12, 5, 3, 3], [36, 9, 12, 5, 3, 3, 3]],
  [[102, 21, 8], [102, 21, 8], [102, 21, 8], [58, 9, 9], [48, 7, 7, 4], [44, 40, 23, 4],
   [42, 30, 8, 3], [41, 26, 6, 3], [41, 25, 5, 6, 5], [41, 24, 5, 4, 5], [41, 24, 5, 3, 3],
   [41, 23, 4, 3, 3], [41, 23, 4, 3, 3, 3], [14, 23, 4, 3, 3, 3], [14, 6, 4, 3, 3, 3],
   [14, 6, 4, 3, 3, 3], [14, 6, 4, 3, 3, 3, 3]]]

/-- The multiplicity `mult_i` of level `i` of `2^n` words at the rate exponent `logInvRate`. -/
def multOf (n logInvRate i : ℕ) : ℕ :=
  ((zkSlackTable.getD (logInvRate - 1) []).getD (n - minVariables) []).getD i 0

/-- A level that no size in scope has. -/
def junkLevel : Level := ⟨0, 2, 0, 0, 0, 0, 0⟩

/-- The threshold `A_i` of `level` at the multiplicity `m`, ArkLib's Johnson threshold. -/
def thresholdOf (level : Level) (m : ℕ) : ℕ :=
  agreement (2 ^ level.logDomain) (level.laneLen - 1) m

/-- Level `i` of `2^n` words at the rate exponent `logInvRate` with its threshold. -/
def certOf (n logInvRate i : ℕ) : Level × ℕ :=
  ((Model.zkLevels n logInvRate).getD i junkLevel,
    thresholdOf ((Model.zkLevels n logInvRate).getD i junkLevel) (multOf n logInvRate i))

/-- The list bound `L = jl(N, A, dim − 1)` of a level with its threshold. -/
def listOf (c : Level × ℕ) : ℕ :=
  LeanVM.Protocol.Whir.jl (2 ^ c.1.logDomain) c.2 (c.1.laneLen - 1)

/-- `⌊B_i⌋₊` of level `i` of `2^n` words at the rate exponent `logInvRate`. -/
def excOf (n logInvRate i : ℕ) : ℕ :=
  exceptions (2 ^ (certOf n logInvRate i).1.logDomain) ((certOf n logInvRate i).1.laneLen - 1)
    (multOf n logInvRate i) (certOf n logInvRate i).2

/-! ## The check -/

/-- The facts of a level at the multiplicity `m`: a domain in `K`, `dim < N`, the Johnson gap, a
mask weight for each mask cell, `3 ≤ m`, `1 ≤ dim − 1`, `dim + 1 ≤ N`, `A ≤ N` and `1 ≤ t`. -/
def levelCertOK (level : Level) (m : ℕ) : Bool :=
  decide (level.logDomain < 64) && decide (level.laneLen < 2 ^ level.logDomain) &&
    decide (2 ^ level.logDomain * (level.laneLen - 1) <
      thresholdOf level m * thresholdOf level m) &&
    decide (level.maskLen = 2 ∨ level.maskLen = 6) && decide (3 ≤ m) &&
    decide (1 ≤ level.laneLen - 1) &&
    decide (level.laneLen - 1 + 2 ≤ 2 ^ level.logDomain) &&
    decide (thresholdOf level m ≤ 2 ^ level.logDomain) && decide (1 ≤ level.queries)

/-- The facts of `levelCertOK`. -/
theorem levelCertOK_facts {level : Level} {m : ℕ} (h : levelCertOK level m = true) :
    level.logDomain < 64 ∧ level.laneLen < 2 ^ level.logDomain ∧
      2 ^ level.logDomain * (level.laneLen - 1) < thresholdOf level m * thresholdOf level m ∧
      (level.maskLen = 2 ∨ level.maskLen = 6) ∧ 3 ≤ m ∧ 1 ≤ level.laneLen - 1 ∧
      level.laneLen - 1 + 2 ≤ 2 ^ level.logDomain ∧ thresholdOf level m ≤ 2 ^ level.logDomain ∧
      1 ≤ level.queries := by
  simp only [levelCertOK, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

/-- A count over `|E| = 2^logE` is at most `2^-bits`. -/
def countOK (logE bits c : ℕ) : Bool := c * 2 ^ bits ≤ 2 ^ logE

/-- The positions of a level with threshold `A` after their grind with `c` roots over
`|E| = 2^logE` are at most `2^-bits`, `2^-g (((A − 1)/N)^t + c/|E|) ≤ 2^-bits`. -/
def queryOK (logE bits : ℕ) (c : Level × ℕ) (roots : ℕ) : Bool :=
  ((c.2 - 1) ^ c.1.queries * 2 ^ logE + roots * 2 ^ (c.1.logDomain * c.1.queries)) * 2 ^ bits ≤
    2 ^ (Whir.queryGrindingBits + c.1.logDomain * c.1.queries + logE)

/-- The rows of `zkErrors` from level `i` with the levels and thresholds `cs` and `⌊B_j⌋₊ ≤ ex j`
are at most `2^-bits`. -/
def rowsOK (logE bits : ℕ) (cs : ℕ → Level × ℕ) (ex : ℕ → ℕ) : ℕ → List Level → Bool
  | _, [] => true
  | i, _ :: rest =>
    countOK logE bits (if i = 0 then 3 * listOf (cs i) else listOf (cs i)) &&
      (List.range (cs i).1.fold).all (fun j ↦ countOK logE bits
        (2 ^ ((cs i).1.fold - (j + 1)) * ex i + 2 * listOf (cs i))) &&
      match rest with
      | [] => countOK logE bits (ex i + listOf (cs i)) && queryOK logE bits (cs i) 0 &&
        countOK logE bits 2
      | _ :: _ =>
        countOK logE bits (listOf (cs (i + 1)) * (listOf (cs (i + 1)) - 1) / 2 *
          ((cs i).1.logLaneLen + 1)) &&
        queryOK logE bits (cs i) (((cs i).1.queries + 1) * listOf (cs (i + 1))) &&
        rowsOK logE bits cs ex (i + 1) rest

/-- The facts of the levels of `2^n` words at the rate exponent `logInvRate` that the statement's
`ladder` states and `levelCertOK` does not check: the query table has one count for each level,
there are at least three levels, and each level before the last has
`seedMaskAuxLen + padLen ≤ 2^(d_i)`. -/
def ladderRoomOK (n logInvRate : ℕ) : Bool :=
  decide ((ladderShape n logInvRate).length =
      ((queryTable.getD (logInvRate - 1) []).getD (n - minVariables) []).length) &&
    decide (3 ≤ (Model.zkLevels n logInvRate).length) &&
    (Model.zkLevels n logInvRate).dropLast.all fun level ↦
      decide (level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars)

/-- **The check of `2^n` words at the rate exponent `logInvRate`** at `|E| = 2^logE` and the level
`bits`. -/
def zkCheck (n logInvRate logE bits : ℕ) : Bool :=
  ((List.range (Model.zkLevels n logInvRate).length).all fun i ↦
      levelCertOK (certOf n logInvRate i).1 (multOf n logInvRate i)) &&
    rowsOK logE bits (certOf n logInvRate) (excOf n logInvRate) 0 (Model.zkLevels n logInvRate) &&
    decide (listOf (certOf n logInvRate 0) * (listOf (certOf n logInvRate 0) - 1) / 2 ≤ 2 ^ 26) &&
    ladderRoomOK n logInvRate

/-- **Every size and rate exponent in scope passes**, at `|E| = cardE` and `securityBits`. -/
theorem zkCheck_all : ∀ n < maxVariables + 1, ∀ logInvRate < 5, minVariables ≤ n → 1 ≤ logInvRate →
    zkCheck n logInvRate (8 * (elementBytes 0).length) securityBits = true := by
  decide +kernel

/-- A size and rate exponent in scope pass. -/
theorem zkCheck_of {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    zkCheck n logInvRate (8 * (elementBytes 0).length) securityBits = true :=
  zkCheck_all n (Nat.lt_succ_of_le h.2.1) logInvRate (Nat.lt_succ_of_le h.2.2.2) h.1 h.2.2.1

/-- The facts of level `i` of a size and rate exponent in scope. -/
theorem levelCertOK_of {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {i : ℕ}
    (hi : i < (Model.zkLevels n logInvRate).length) :
    levelCertOK (certOf n logInvRate i).1 (multOf n logInvRate i) = true := by
  have hc := zkCheck_of h
  simp only [zkCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  exact hc.1.1.1 i hi

/-- The facts of `ladderRoomOK` of a size and rate exponent in scope. -/
theorem ladderRoomOK_facts {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    (ladderShape n logInvRate).length =
        ((queryTable.getD (logInvRate - 1) []).getD (n - minVariables) []).length ∧
      3 ≤ (Model.zkLevels n logInvRate).length ∧
      ∀ level ∈ (Model.zkLevels n logInvRate).dropLast,
        level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars := by
  have hc := zkCheck_of h
  simp only [zkCheck, ladderRoomOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  exact ⟨hc.2.1.1, hc.2.1.2, hc.2.2⟩

/-! ## The codes -/

/-- The code of `level` at the multiplicity `m`, with the threshold `thresholdOf level m`, or a
junk code if the facts of the level fail. -/
def mkCode (level : Level) (m : ℕ) : ZkCode :=
  if h : levelCertOK level m = true then
    have hf := levelCertOK_facts h
    ⟨level, thresholdOf level m, hf.1, hf.2.1, hf.2.2.1,
      length_maskWeight hf.2.2.2.1⟩
  else ⟨junkLevel, 3, by decide, by decide, by decide,
    fun _ ↦ by simp [maskWeight, junkLevel]⟩

/-- **The code of level `i`** of `2^n` words at the rate exponent `logInvRate`. -/
def zkCodes (n logInvRate i : ℕ) : ZkCode :=
  mkCode (certOf n logInvRate i).1 (multOf n logInvRate i)

/-- **The exception count `B_i`** of level `i`, ArkLib's at the threshold `A_i`. -/
noncomputable def zkExc (n logInvRate i : ℕ) : ℝ :=
  johnsonExceptionCount (zkCodes n logInvRate i).n (zkCodes n logInvRate i).deg
    (zkCodes n logInvRate i).A
    (eta (zkCodes n logInvRate i).n (zkCodes n logInvRate i).deg (multOf n logInvRate i))

/-- The code of level `i` in scope has the level and the threshold of `certOf`. -/
theorem zkCodes_eq {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {i : ℕ}
    (hi : i < (Model.zkLevels n logInvRate).length) :
    (zkCodes n logInvRate i).level = (certOf n logInvRate i).1 ∧
      (zkCodes n logInvRate i).A = (certOf n logInvRate i).2 := by
  rw [zkCodes, mkCode, dite_eq_left (levelCertOK_of h hi)]
  exact ⟨rfl, rfl⟩

/-- The list bound of a code with the level and the threshold of `c` is `listOf c`. -/
theorem listMax_eq {C : ZkCode} {c : Level × ℕ} (h : C.level = c.1 ∧ C.A = c.2) :
    C.listMax = listOf c := by
  simp only [ZkCode.listMax, ZkCode.n, ZkCode.deg, h.1, h.2, listOf]

/-- The level of a code in scope is the level of `zkLevels`. -/
theorem zkCodes_level {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {i : ℕ}
    (hi : i < (Model.zkLevels n logInvRate).length) :
    (zkCodes n logInvRate i).level = (Model.zkLevels n logInvRate)[i] := by
  rw [(zkCodes_eq h hi).1]
  simp only [certOf]
  exact List.getD_eq_getElem _ _ hi

/-- `|E| = cardE`. -/
theorem card_E_eq : Fintype.card E = 2 ^ (8 * (elementBytes 0).length) :=
  LeanVM.Protocol.card_E.trans (by decide +kernel)

/-! ## The rows -/

/-- `2^a · 2^-(a + b) = 2^-b`. -/
private theorem two_pow_mul_inv_pow (a b : ℕ) :
    (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ (a + b) = (2 : ℝ≥0∞)⁻¹ ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

/-- A count `c' ≤ c` over `|E| = 2^logE` that passes `countOK` is at most `2^-bits`. -/
theorem count_le {logE bits c c' : ℕ} (hE : Fintype.card E = 2 ^ logE) (hc : c' ≤ c)
    (h : countOK logE bits c = true) : (c' : ℝ≥0∞) / Fintype.card E ≤ 2⁻¹ ^ bits := by
  rw [hE, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  exact LeanVM.Protocol.Whir.Params.natMul_inv_pow_le
    ((Nat.mul_le_mul_right _ hc).trans (of_decide_eq_true h))

/-- The positions of a code with the level and threshold `c` that pass `queryOK` with `roots`
roots are at most `2^-bits`. -/
theorem query_le {logE bits roots : ℕ} (hE : Fintype.card E = 2 ^ logE) {C : ZkCode}
    {c : Level × ℕ} (hc : C.level = c.1 ∧ C.A = c.2) (h : queryOK logE bits c roots = true) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      ((((C.A - 1 : ℕ) : ℝ≥0∞) / (C.n : ℝ≥0∞)) ^ C.level.queries +
        (roots : ℝ≥0∞) / Fintype.card E) ≤ 2⁻¹ ^ bits := by
  obtain ⟨hl, hA⟩ := hc
  simp only [ZkCode.n, hl, hA]
  set g := Whir.queryGrindingBits
  set t := c.1.queries
  set M := c.1.logDomain * t
  have e1 := two_pow_mul_inv_pow logE (g + M)
  have e2 := two_pow_mul_inv_pow M (g + logE)
  have key : ((((c.2 - 1) ^ t * 2 ^ logE + roots * 2 ^ M : ℕ)) : ℝ≥0∞) * 2⁻¹ ^ (g + M + logE) =
      2⁻¹ ^ g * ((((c.2 - 1 : ℕ) : ℝ≥0∞) / ((2 ^ c.1.logDomain : ℕ) : ℝ≥0∞)) ^ t +
        (roots : ℝ≥0∞) / Fintype.card E) := by
    simp only [hE, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow, mul_pow,
      ← pow_mul]
    calc _ = ((c.2 - 1 : ℕ) : ℝ≥0∞) ^ t * (2 ^ logE * 2⁻¹ ^ (logE + (g + M))) +
          (roots : ℝ≥0∞) * (2 ^ M * 2⁻¹ ^ (M + (g + logE))) := by
          push_cast
          ring
      _ = _ := by
          rw [e1, e2]
          ring
  rw [← key]
  exact LeanVM.Protocol.Whir.Params.natMul_inv_pow_le (of_decide_eq_true h)

/-- **The rows of `zkErrors` that pass `rowsOK`** are at most `2^-bits`. -/
theorem zkErrors_le {logE bits : ℕ} (hE : Fintype.card E = 2 ^ logE) {codes : ℕ → ZkCode}
    {cs : ℕ → Level × ℕ} {Bexc : ℕ → ℝ} {ex : ℕ → ℕ} : ∀ (l : List Level) (i : ℕ),
      rowsOK logE bits cs ex i l = true →
      (∀ j < l.length, (codes (i + j)).level = (cs (i + j)).1 ∧
        (codes (i + j)).A = (cs (i + j)).2 ∧ ⌊Bexc (i + j)⌋₊ ≤ ex (i + j)) →
      ∀ e ∈ zkErrors codes Bexc i l, e ≤ 2⁻¹ ^ bits
  | [], _, _, _ => by simp [zkErrors]
  | _ :: rest, i, h, hB => by
    obtain ⟨hl0, hA0, hB0⟩ : (codes i).level = (cs i).1 ∧ (codes i).A = (cs i).2 ∧
        ⌊Bexc i⌋₊ ≤ ex i := by simpa using hB 0 (by simp)
    have hL0 := listMax_eq ⟨hl0, hA0⟩
    have hfold : ∀ j ∈ List.range (codes i).level.fold,
        eFold (codes i) (Bexc i) (j + 1) ≤ 2⁻¹ ^ bits := fun j hj ↦ by
      simp only [rowsOK, Bool.and_eq_true, List.all_eq_true] at h
      rw [hl0] at hj
      exact count_le hE (by rw [hl0, hL0]; gcongr) (h.1.2 j hj)
    have hbatch : (if i = 0 then eBatchZero (codes i) else eBatch (codes i)) ≤ 2⁻¹ ^ bits := by
      simp only [rowsOK, Bool.and_eq_true] at h
      split_ifs at h ⊢ with h0
      · exact count_le hE (by rw [hL0]) h.1.1
      · exact count_le hE (by rw [hL0]) h.1.1
    intro e he
    rw [rowsOK.eq_def] at h
    rcases rest with _ | ⟨next, more⟩
    · simp only [Bool.and_eq_true] at h
      simp only [zkErrors, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
        or_false] at he
      rcases he with (rfl | ⟨j, hj, rfl⟩) | rfl | rfl | rfl
      · exact hbatch
      · exact hfold j hj
      · exact count_le hE (by rw [hL0]; gcongr) h.2.1.1
      · have := query_le hE ⟨hl0, hA0⟩ h.2.1.2
        rwa [Nat.cast_zero, ENNReal.zero_div, add_zero] at this
      · simpa [LeanVM.Protocol.Whir.Sound.eTail] using count_le hE le_rfl h.2.2
    · simp only [Bool.and_eq_true] at h
      obtain ⟨hl1, hA1, -⟩ : (codes (i + 1)).level = (cs (i + 1)).1 ∧
          (codes (i + 1)).A = (cs (i + 1)).2 ∧ ⌊Bexc (i + 1)⌋₊ ≤ ex (i + 1) := by
        simpa using hB 1 (by simp)
      have hL1 := listMax_eq ⟨hl1, hA1⟩
      rw [zkErrors.eq_def] at he
      simp only [List.mem_cons, List.mem_append, List.mem_map] at he
      rcases he with (rfl | ⟨j, hj, rfl⟩) | rfl | rfl | he
      · exact hbatch
      · exact hfold j hj
      · exact count_le hE (by rw [Nat.choose_two_right, hL1, hl0]) h.2.1.1
      · have := query_le hE ⟨hl0, hA0⟩ h.2.1.2
        rw [← hL1, ← hl0] at this
        exact this
      · exact zkErrors_le hE (next :: more) (i + 1) h.2.2
          (fun j hj ↦ by
            have := hB (j + 1) (by simpa using hj)
            rwa [← Nat.add_assoc, Nat.add_right_comm] at this) e he

/-- The largest of a list of rows at most `ε` is at most `ε`. -/
theorem foldr_max_le {ε : ℝ≥0∞} : ∀ l : List ℝ≥0∞, (∀ e ∈ l, e ≤ ε) → l.foldr max 0 ≤ ε
  | [], _ => by simp
  | a :: l, h => max_le (h a (by simp)) (foldr_max_le l fun e he ↦ h e (by simp [he]))

/-! ## The end lemmas -/

/-- The facts of level `i` of the code of a size and rate exponent in scope. -/
theorem zkCodes_facts {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {i : ℕ}
    (hi : i < (Model.zkLevels n logInvRate).length) :
    (zkCodes n logInvRate i).A = agreement (zkCodes n logInvRate i).n (zkCodes n logInvRate i).deg
        (multOf n logInvRate i) ∧
      3 ≤ multOf n logInvRate i ∧ 1 ≤ (zkCodes n logInvRate i).deg ∧
      (zkCodes n logInvRate i).deg + 2 ≤ (zkCodes n logInvRate i).n ∧
      (zkCodes n logInvRate i).A ≤ (zkCodes n logInvRate i).n ∧
      1 ≤ (zkCodes n logInvRate i).level.queries := by
  obtain ⟨hl, hA⟩ := zkCodes_eq h hi
  obtain ⟨-, -, -, -, hm, hD, hDN, hAN, ht⟩ := levelCertOK_facts (levelCertOK_of h hi)
  simp only [ZkCode.n, ZkCode.deg, hl, hA, certOf] at hD hDN hAN ht ⊢
  exact ⟨rfl, hm, hD, hDN, hAN, ht⟩

/-- `⌊B_i⌋₊` of a level in scope. -/
theorem floor_zkExc {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {i : ℕ}
    (hi : i < (Model.zkLevels n logInvRate).length) :
    ⌊zkExc n logInvRate i⌋₊ = excOf n logInvRate i := by
  obtain ⟨hA, hm, hD, hDN, -⟩ := zkCodes_facts h hi
  obtain ⟨hl, hA'⟩ := zkCodes_eq h hi
  rw [zkExc, floor_johnsonExceptionCount hD (by omega) hm, excOf]
  simp only [ZkCode.n, ZkCode.deg, hl, hA']

/-- **The largest row of the opening** of a size and rate exponent in scope is at most
`2^-securityBits`. -/
theorem zkErrMax_le {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    zkErrMax (zkCodes n logInvRate) (zkExc n logInvRate) (Model.zkLevels n logInvRate) ≤
      2⁻¹ ^ securityBits := by
  have hc := zkCheck_of h
  simp only [zkCheck, Bool.and_eq_true] at hc
  exact foldr_max_le _ (zkErrors_le card_E_eq _ 0 hc.1.1.2 fun j hj ↦ by
    rw [zero_add]
    exact ⟨(zkCodes_eq h hj).1, (zkCodes_eq h hj).2, (floor_zkExc h hj).le⟩)

/-- **The numerical facts of the soundness chain** at a size and rate exponent in scope. -/
theorem zkNumOK {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    ZkNumOk (zkCodes n logInvRate) (zkExc n logInvRate) (Model.zkLevels n logInvRate) := by
  refine ⟨(zkErrMax_le h).trans_lt ?_, fun i hi ↦ ?_⟩
  · exact pow_lt_one₀ zero_le (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two) (by decide)
  · obtain ⟨-, -, -, -, hA, ht⟩ := zkCodes_facts h hi
    exact ⟨hA, ht⟩

/-- **The commitment row** of a size and rate exponent in scope is at most `2^26 n² / |E|²`. -/
theorem eCommit_le {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    eCommit (zkCodes n logInvRate 0) ≤
      ((2 ^ 26 * maxVariables ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) ^ 2 := by
  have hc := zkCheck_of h
  simp only [zkCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨first, next, rest, hl⟩ := exists_zkLevels_cons h
  have h0 : 0 < (Model.zkLevels n logInvRate).length := by simp [hl]
  have hn := (zkLevels_head h hl).1
  have hlev : (zkCodes n logInvRate 0).level = first := by
    rw [(zkCodes_eq h h0).1]
    simp only [certOf, hl]
    rfl
  unfold eCommit
  rw [Nat.choose_two_right, listMax_eq (zkCodes_eq h h0), hlev, hn]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul hc.1.2
    (Nat.pow_le_pow_left h.2.1 2))) _

/-- **The facts of the levels** of a size and rate exponent in scope, from the line-exact bound at
`(A_i, B_i)` at each level. -/
theorem zkLadderOK_of_line {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩)
    (hline : ∀ i < (Model.zkLevels n logInvRate).length, ReedSolomon.LineExactAgreementBound
      (zkCodes n logInvRate i).dom ((zkCodes n logInvRate i).deg + 1) (zkCodes n logInvRate i).A
        (zkExc n logInvRate i)) :
    ZkLadderOk (zkCodes n logInvRate) (zkExc n logInvRate) 0 (Model.zkLevels n logInvRate) := by
  suffices ∀ (l : List Level) (i : ℕ),
      (∀ j (hj : j < l.length), (zkCodes n logInvRate (i + j)).level = l[j] ∧
        ReedSolomon.LineExactAgreementBound (zkCodes n logInvRate (i + j)).dom
          ((zkCodes n logInvRate (i + j)).deg + 1) (zkCodes n logInvRate (i + j)).A
            (zkExc n logInvRate (i + j))) →
        ZkLadderOk (zkCodes n logInvRate) (zkExc n logInvRate) i l from
    this _ 0 fun j hj ↦ by
      rw [Nat.zero_add]
      exact ⟨zkCodes_level h hj, hline j hj⟩
  intro l
  induction l with
  | nil => exact fun _ _ ↦ trivial
  | cons level rest ih =>
    intro i hl
    have h0 := hl 0 (by simp)
    rw [Nat.add_zero] at h0
    refine ⟨h0.1, h0.2, ih (i + 1) fun j hj ↦ ?_⟩
    have hj' := hl (j + 1) (by simpa using hj)
    rw [show i + (j + 1) = i + 1 + j by omega] at hj'
    exact hj'

/-- **The hypotheses of ArkLib's `lineExactAgreementBound_johnson`** at level `i` of a size and
rate exponent in scope, at the slack `η_i = eta N_i (dim_i − 1) mult_i`. -/
theorem johnson_hyps {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {i : ℕ}
    (hi : i < (Model.zkLevels n logInvRate).length) :
    1 ≤ (zkCodes n logInvRate i).deg ∧
      (zkCodes n logInvRate i).deg ≤ (zkCodes n logInvRate i).n - 2 ∧
      0 < eta (zkCodes n logInvRate i).n (zkCodes n logInvRate i).deg (multOf n logInvRate i) ∧
      (zkCodes n logInvRate i).A =
        ⌈johnsonAgreement (zkCodes n logInvRate i).n (zkCodes n logInvRate i).deg
          (eta (zkCodes n logInvRate i).n (zkCodes n logInvRate i).deg (multOf n logInvRate i)) *
            (zkCodes n logInvRate i).n⌉₊ := by
  obtain ⟨hA, hm, hD, hDN, -⟩ := zkCodes_facts h hi
  exact ⟨hD, by omega, eta_pos hD (by omega) (by omega),
    by rw [ceil_johnsonAgreement hD (by omega) hm, hA]⟩

/-- **The line-exact bound at `(A_i, B_i)`** at level `i` of a size and rate exponent in scope,
ArkLib's `lineExactAgreementBound_johnson`. -/
theorem lineExactAgreementBound_zkCodes {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {i : ℕ}
    (hi : i < (Model.zkLevels n logInvRate).length) :
    ReedSolomon.LineExactAgreementBound (zkCodes n logInvRate i).dom
      ((zkCodes n logInvRate i).deg + 1)
      (zkCodes n logInvRate i).A (zkExc n logInvRate i) := by
  obtain ⟨hD, hDN, heta, hA⟩ := johnson_hyps h hi
  have := ProximityGap.lineExactAgreementBound_johnson (zkCodes n logInvRate i).dom hD
    (by rw [Fintype.card_fin]; exact hDN) heta
  simpa only [Fintype.card_fin, ← hA, zkExc] using this

/-- **The facts of the levels** of a size and rate exponent in scope. -/
theorem zkLadderOK {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    ZkLadderOk (zkCodes n logInvRate) (zkExc n logInvRate) 0 (Model.zkLevels n logInvRate) :=
  zkLadderOK_of_line h fun _ ↦ lineExactAgreementBound_zkCodes h

end

end LeanPcs.Params
