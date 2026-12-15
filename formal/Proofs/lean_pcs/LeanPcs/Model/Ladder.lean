/-
  LeanPcs.Model.Ladder

  The levels of the statement against the levels of the model, and the facts of the levels.
-/

module

public import LeanPcs.Parameters.Deployed
public import LeanPcs.Model.Prover
import Common.Log2Ceil

/-!
# The levels of the statement and of the model

The statement's `ladder n logInvRate` is `some (zkLevels n logInvRate)` on a valid shape and
`none` on the other shapes (`ladder_eq`), where `zkLevels` has no level (`zkLevels_of_not_valid`).

`LadderRoom` holds the facts of the levels that the weights of the statement's verifier need, and
`ladder_room` proves them, with at least three levels, for each result of `ladder`. They come from
the certificates `shapeOK` (`Parameters/Shape.lean`) and `zkCheck` (`Parameters/Deployed.lean`).
`LadderRoom.mem`, `LadderRoom.step` and `LadderRoom.tail` give them level by level.

The coins of the statement's prover are those of the model (`sampleCommitRandomness_eq`,
`sampleProveRandomness_eq`).
-/

namespace LeanPcs.Model

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanPcs.Params

@[expose] public section

/-! ## The levels -/

/-- **Outside the valid shapes the model has no level**: the query table has no row for the rate
exponent or no entry for the size. -/
private theorem zkLevels_of_not_valid {n logInvRate : ℕ} (h : ¬ Shape.Valid ⟨n, logInvRate⟩) :
    zkLevels n logInvRate = [] := by
  unfold zkLevels
  split_ifs with hlow
  · suffices hq : (queryTable.getD (logInvRate - 1) []).getD (n - minVariables) [] = [] by
      rw [levelsWithQueries, hq]
      cases ladderShape n logInvRate <;> simp [levelsFrom]
    have hrow : ∀ row ∈ queryTable, row.length = 17 := by decide +kernel
    have hlen : queryTable.length = 4 := rfl
    simp only [Shape.Valid, minVariables, maxVariables] at h hlow
    rcases Nat.lt_or_ge (logInvRate - 1) queryTable.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      apply List.getD_eq_default
      rw [hrow _ (List.getElem_mem hi), minVariables]
      omega
    · rw [List.getD_eq_default _ _ hi, List.getD_nil]
  · rfl

/-- **The levels of the statement are the levels of the model**: `ladder` is `zkLevels` on a valid
shape and `none` on the other shapes. -/
theorem ladder_eq (n logInvRate : ℕ) : ladder n logInvRate =
    if Shape.Valid ⟨n, logInvRate⟩ then some (zkLevels n logInvRate) else none := by
  dsimp only [ladder]
  split_ifs with h hlen
  · unfold zkLevels levelsWithQueries
    split_ifs with hlow
    · rfl
    · exact absurd ⟨h.1, h.2.2.1⟩ hlow
  · exact absurd (ladderRoomOK_facts h).1 hlen
  · rfl

/-- The levels of `ladder`, or none, are `zkLevels`. -/
private theorem ladder_getD (n logInvRate : ℕ) :
    (ladder n logInvRate).getD [] = zkLevels n logInvRate := by
  rw [ladder_eq]
  split_ifs with h
  · rfl
  · exact (zkLevels_of_not_valid h).symm

/-! ## The facts of the levels -/

/-- **The facts of the levels** that the weights of the statement's verifier need: at each level
`logDomain < 64` and `laneLen < 2^logDomain`, the shape relations of consecutive levels
(`ShapeChain`), and at each level before the last a pad, `0 < padLen`, and
`seedMaskAuxLen + padLen ≤ 2^(d_i)`. -/
def LadderRoom (levels : List Level) : Prop :=
  (∀ level ∈ levels, level.logDomain < 64 ∧ level.laneLen < 2 ^ level.logDomain) ∧
    ShapeChain levels ∧
    ∀ level ∈ levels.dropLast,
      0 < level.padLen ∧ level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars

/-- **The levels of `ladder`** number at least three and have the facts of `LadderRoom`. -/
theorem ladder_room {n logInvRate : ℕ} {levels : List Level}
    (h : ladder n logInvRate = some levels) : 3 ≤ levels.length ∧ LadderRoom levels := by
  rw [ladder_eq] at h
  by_cases hv : Shape.Valid ⟨n, logInvRate⟩
  swap
  · simp [hv] at h
  simp only [hv, ↓reduceIte, Option.some.injEq] at h
  subst h
  obtain ⟨-, hthree, hroom⟩ := ladderRoomOK_facts hv
  exact ⟨hthree, fun level hl ↦ ⟨logDomain_lt_of_zkLevels hv hl, dimension_lt_of_zkLevels hv hl⟩,
    shapeChain_zkLevels hv, fun level hl ↦ ⟨pad_pos_of_zkLevels hv level hl, hroom level hl⟩⟩

/-- **The facts of one level**: `logDomain < 64`, `laneLen < 2^logDomain` and
`logLaneLen = ⌈log₂ laneLen⌉ ≤ logDomain`. -/
theorem LadderRoom.mem {levels : List Level} (h : LadderRoom levels) {level : Level}
    (hl : level ∈ levels) : level.logDomain < 64 ∧ level.laneLen < 2 ^ level.logDomain ∧
      level.logLaneLen ≤ level.logDomain := by
  obtain ⟨hdomain, hlane⟩ := h.1 level hl
  refine ⟨hdomain, hlane, ?_⟩
  rw [Level.logLaneLen, log2Ceil_eq_clog, Nat.clog_le_iff_le_pow one_lt_two]
  exact hlane.le

/-- **The facts of a level and the next**: `ℓ_(i+1) + d_(i+1) = d_i`,
`seedMaskAuxLen + padLen = a_(i+1) 2^(ℓ_(i+1)) ≤ 2^(d_i)`, `seedMaskLen < 2^(d_i)` and
`⌈log₂ seedMaskAuxLen⌉ ≤ d_i`. -/
theorem LadderRoom.step {level next : Level} {rest : List Level}
    (h : LadderRoom (level :: next :: rest)) :
    next.fold + next.mainVars = level.mainVars ∧
      level.seedMaskAuxLen + level.padLen = next.auxLen * 2 ^ next.fold ∧
      level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars ∧
      level.seedMaskLen < 2 ^ level.mainVars ∧ log2Ceil level.seedMaskAuxLen ≤ level.mainVars := by
  obtain ⟨-, hchain, hlast⟩ := h
  obtain ⟨hfold, hpad, -⟩ := hchain
  obtain ⟨hpos, hroom⟩ := hlast level (by simp)
  refine ⟨hfold.symm, hpad.trans (Nat.mul_comm _ _), hroom, ?_, ?_⟩
  · have : level.seedMaskLen ≤ level.seedMaskAuxLen := Nat.le_add_right _ _
    omega
  · rw [log2Ceil_eq_clog, Nat.clog_le_iff_le_pow one_lt_two]
    omega

/-- The levels after the first have the facts of `LadderRoom`. -/
theorem LadderRoom.tail {level : Level} {rest : List Level} (h : LadderRoom (level :: rest)) :
    LadderRoom rest := by
  obtain ⟨hlevels, hchain, hlast⟩ := h
  refine ⟨fun l hl ↦ hlevels l (List.mem_cons_of_mem _ hl), ?_, fun l hl ↦ hlast l ?_⟩
  · cases rest with
    | nil => trivial
    | cons next rest => exact hchain.2.2
  · cases rest with
    | nil => simp at hl
    | cons next rest =>
      rw [List.dropLast_cons_cons]
      exact List.mem_cons_of_mem _ hl

/-! ## The coins -/

/-- **The coins of `commit`** of the statement are those of the model. -/
theorem sampleCommitRandomness_eq (shape : Shape) :
    LeanPcs.Prover.sampleCommitRandomness shape = Model.Prover.sampleCommitRandomness shape := by
  unfold LeanPcs.Prover.sampleCommitRandomness Model.Prover.sampleCommitRandomness
  rw [ladder_eq]
  split_ifs with h
  · cases zkLevels shape.n shape.logInvRate <;> rfl
  · rw [zkLevels_of_not_valid h]

/-- **The coins of `prove`** of the statement are those of the model. -/
theorem sampleProveRandomness_eq (shape : Shape) :
    LeanPcs.Prover.sampleProveRandomness shape = Model.Prover.sampleProveRandomness shape := by
  unfold LeanPcs.Prover.sampleProveRandomness Model.Prover.sampleProveRandomness
  rw [ladder_getD]

end

end LeanPcs.Model
