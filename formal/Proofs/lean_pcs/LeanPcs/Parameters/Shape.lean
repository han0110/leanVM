/-
  LeanPcs.Parameters.Shape

  The shape of the levels of every valid shape: the levels' relations, the domains and the pad
  weights.
-/

module

public import Spec.Schemes.LeanPcsVerifier
import Mathlib.Data.Nat.Notation
import Batteries.Tactic.Init
public import LeanPcs.Model.Verifier

/-!
# The shape of the levels

The levels `zkLevels n logInvRate` of a valid shape (`Shape.Valid`) of size `n` and rate exponent
`logInvRate` pass `shapeOK`, which one kernel evaluation checks at every size and rate
(`shapeOK_all`).

* `exists_zkLevels_cons`: the levels in scope number at least two.
* `zkLevels_head`: level `0` folds `k_0` of the `n` variables and has no aux cell.
* `fold_of_zkLevels`: level `0` folds `k_0 = firstFold n` variables.
* `dimension_lt_of_zkLevels`, `logDomain_lt_of_zkLevels`, `queries_pos_of_zkLevels`: `dim_i < N_i`,
  `log2 N_i < 64` and `1 ≤ t_i`.
* `shapeChain_zkLevels`: consecutive levels have `μ_i = k_(i+1) + μ_(i+1)` and
  `a_i + p + t_i + 1 + |r_ood,i| = 2^k_(i+1) a_(i+1)`.
* `pad_pos_of_zkLevels`: each level before the last has a pad weight.
* `length_maskWeight_of_zkLevels`: the mask weight has a weight for each mask cell.
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol

@[expose] public section

/-- **The shape relations** of consecutive levels, `μ_i = k_(i+1) + μ_(i+1)` and
`a_i + p + t_i + 1 + |r_ood,i| = 2^k_(i+1) a_(i+1)`. -/
def ShapeChain : List Level → Prop
  | level :: next :: rest => level.mainVars = next.fold + next.mainVars ∧
      level.seedMaskAuxLen + level.padLen = 2 ^ next.fold * next.auxLen ∧ ShapeChain (next :: rest)
  | _ => True

instance instDecidableShapeChain : (levels : List Level) → Decidable (ShapeChain levels)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | _ :: next :: rest =>
    haveI := instDecidableShapeChain (next :: rest)
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The facts of one level: `dim_i < N_i`, `log2 N_i < 64`, `1 ≤ t_i`, and a mask of `2` or `6`
cells. -/
def levelOK (level : Level) : Bool :=
  decide (level.laneLen < 2 ^ level.logDomain) && decide (level.logDomain < 64) &&
    decide (1 ≤ level.queries) && decide (level.maskLen = 2 ∨ level.maskLen = 6)

/-- **The check of the levels of `2^n` words** at the rate exponent `logInvRate`: at least two
levels, level `0` folding part of the `n` variables with no aux cell, each level's facts, the shape
relations, and a pad weight before the last level. -/
def shapeOK (n logInvRate : ℕ) : Bool :=
  match Model.zkLevels n logInvRate with
  | first :: next :: rest =>
    decide (first.fold + first.mainVars = n) && decide (first.auxLen = 0) &&
      (first :: next :: rest).all levelOK && decide (ShapeChain (first :: next :: rest)) &&
      (first :: next :: rest).dropLast.all fun level ↦ decide (0 < level.padLen)
  | _ => false

/-- **Every size and rate exponent in scope passes.** -/
theorem shapeOK_all : ∀ n < maxVariables + 1, ∀ logInvRate < 5, minVariables ≤ n → 1 ≤ logInvRate →
    shapeOK n logInvRate = true := by
  decide +kernel

/-- A size and rate exponent in scope pass. -/
theorem shapeOK_of {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    shapeOK n logInvRate = true :=
  shapeOK_all n (Nat.lt_succ_of_le h.2.1) logInvRate (Nat.lt_succ_of_le h.2.2.2) h.1 h.2.2.1

/-- The facts of `shapeOK` of a list of levels. -/
private theorem shapeOK_facts {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    ∃ first next rest, Model.zkLevels n logInvRate = first :: next :: rest ∧
      first.fold + first.mainVars = n ∧ first.auxLen = 0 ∧
      (∀ level ∈ Model.zkLevels n logInvRate, levelOK level = true) ∧
      ShapeChain (Model.zkLevels n logInvRate) ∧
      ∀ level ∈ (Model.zkLevels n logInvRate).dropLast, 0 < level.padLen := by
  have hc := shapeOK_of h
  unfold shapeOK at hc
  split at hc
  · rename_i first next rest hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    exact ⟨first, next, rest, hl, hc.1.1.1.1, hc.1.1.1.2, hl ▸ hc.1.1.2, hl ▸ hc.1.2,
      hl ▸ hc.2⟩
  · exact absurd hc Bool.false_ne_true

/-- **The levels in scope number at least two.** -/
theorem exists_zkLevels_cons {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    ∃ first next rest, Model.zkLevels n logInvRate = first :: next :: rest := by
  obtain ⟨first, next, rest, hl, -⟩ := shapeOK_facts h
  exact ⟨first, next, rest, hl⟩

/-- **Level `0`** folds `k_0` of the `n` variables, leaving `μ_0 = n - k_0`, and has no aux cell. -/
theorem zkLevels_head {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {first : Level}
    {rest : List Level} (hl : Model.zkLevels n logInvRate = first :: rest) :
    first.fold + first.mainVars = n ∧ first.auxLen = 0 := by
  obtain ⟨first', next, rest', hl', hn, ha, -⟩ := shapeOK_facts h
  rw [hl] at hl'
  obtain ⟨rfl, -⟩ := List.cons.inj hl'
  exact ⟨hn, ha⟩

/-- **Level `0` has `2^k_0` lanes**: it folds `k_0 = firstFold n` variables. -/
theorem fold_of_zkLevels {n logInvRate : ℕ} {first : Level} {rest : List Level}
    (hl : Model.zkLevels n logInvRate = first :: rest) : first.fold = firstFold n := by
  unfold Model.zkLevels Model.levelsWithQueries ladderShape at hl
  split at hl
  · generalize (queryTable.getD (logInvRate - 1) []).getD (n - minVariables) [] = queries at hl
    cases queries with
    | nil => simp [levelsFrom] at hl
    | cons q queries =>
      simp only [levelsFrom, List.cons.injEq] at hl
      rw [← hl.1]
  · cases hl

/-- The facts of a level in scope. -/
private theorem levelOK_of_mem {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {level : Level}
    (hl : level ∈ Model.zkLevels n logInvRate) :
    level.laneLen < 2 ^ level.logDomain ∧ level.logDomain < 64 ∧ 1 ≤ level.queries ∧
      (level.maskLen = 2 ∨ level.maskLen = 6) := by
  obtain ⟨-, -, -, -, -, -, hall, -⟩ := shapeOK_facts h
  have := hall level hl
  simp only [levelOK, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- **A lane of a level is shorter than its domain**, `dim_i < N_i`. -/
theorem dimension_lt_of_zkLevels {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩)
    {level : Level} (hl : level ∈ Model.zkLevels n logInvRate) :
    level.laneLen < 2 ^ level.logDomain :=
  (levelOK_of_mem h hl).1

/-- **The domain of a level fits in `K`**, `log2 N_i < 64`. -/
theorem logDomain_lt_of_zkLevels {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩)
    {level : Level} (hl : level ∈ Model.zkLevels n logInvRate) : level.logDomain < 64 :=
  (levelOK_of_mem h hl).2.1

/-- **Each level has a query**, `1 ≤ t_i`. -/
theorem queries_pos_of_zkLevels {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) {level : Level}
    (hl : level ∈ Model.zkLevels n logInvRate) : 1 ≤ level.queries :=
  (levelOK_of_mem h hl).2.2.1

/-- **The shape relations** of the levels in scope. -/
theorem shapeChain_zkLevels {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    ShapeChain (Model.zkLevels n logInvRate) := by
  obtain ⟨-, -, -, -, -, -, -, hc, -⟩ := shapeOK_facts h
  exact hc

/-- **Each level before the last has a pad weight**, `0 < |r_ood,i|`. -/
theorem pad_pos_of_zkLevels {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩) :
    ∀ level ∈ (Model.zkLevels n logInvRate).dropLast, 0 < level.padLen := by
  obtain ⟨-, -, -, -, -, -, -, -, hp⟩ := shapeOK_facts h
  exact hp

/-- The mask weight `sl_U(γ, m)` of `2` or `6` cells has a weight for each cell. -/
theorem length_maskWeight {mask : ℕ} (h : mask = 2 ∨ mask = 6) (sum : E) :
    (maskWeight mask sum).length = mask := by
  rcases h with rfl | rfl <;> simp [maskWeight, generators]

/-- **The mask weight of a level in scope** has a weight for each mask cell. -/
theorem length_maskWeight_of_zkLevels {n logInvRate : ℕ} (h : Shape.Valid ⟨n, logInvRate⟩)
    {level : Level} (hl : level ∈ Model.zkLevels n logInvRate) (sum : E) :
    (maskWeight level.maskLen sum).length = level.maskLen :=
  length_maskWeight (levelOK_of_mem h hl).2.2.2 sum

end

end LeanPcs
