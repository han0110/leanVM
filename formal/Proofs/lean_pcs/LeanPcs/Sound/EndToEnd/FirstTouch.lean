/-
  LeanPcs.Sound.EndToEnd.FirstTouch

  The first touch of a root in the random-oracle model, knowledge soundness of the leanPCS
  verifier at a cut of the log, and the bytes of a claim.
-/

module

public import LeanPcs.Sound.EndToEnd.Rom
import LeanVM.Facts.Lanes
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.Compile.Rom.Step
import LeanVM.Protocol.OpenPruned

namespace LeanPcs.Sound
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanPcs.Params
open LeanVM.Protocol (Digest256)
open OracleComp OracleSpec
open scoped ENNReal

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-!
# The first touch and the cut

A row is a valid shape at `logInvRate` and a root. Its out-of-domain points read `2 n` hash answers,
on the labels `rowLabel` of the coordinates `(k, j)`. The elements of uniform digests are uniform
(`sum_oodElement_row_div`, as leanVM's `sum_challengeOf_div`), and the labels of the rows are
distinct (`rowLabel_inj`).

* **The first touch.** `badCompleted` holds if a row is completed in the log and is not separated
  at the word of the root before its first entry. The potential `touchPot` sums, over the rows
  touched in the log, the probability over uniform answers at their unread labels that the row is
  not separated. A fresh answer raises it by at most `eTouch` in average (`touchPot_logStepAt`, as
  leanVM's `pot_logStepBelow`), so `badCompleted` has probability at most `N eTouch`
  (`prEvent_badCompleted_le`).
* **The cut.** On an accepted proof, the event at a cut `k` at or after a first touch (`BadCut`)
  gives `BadRom` at the final cache on a log without failure, `badCompleted`, or the failure of
  the log (`badCut_imp`). `leanPcs_knowledgeCut` adds the three bounds, so each failure of the
  log is charged once.
* **The bytes of a claim.** `decodeClaim` of `claimBytes` is the statement
  (`decodeClaim_claimBytes`), and a decoded claim has a valid shape and the rate exponent
  `logInvRate` (`decodeClaim_eq_some`).
-/

@[expose] public section

/-! ## The element of a digest -/

/-- **The element of a digest** that an out-of-domain coordinate reads, its last `24` bytes
(`oodPointAt`). -/
def oodElement (d : Digest256) : E :=
  elementOfBytes ((digestBytes d).drop (32 - 24))

theorem elementOfBytes_elementBytes (e : E) : elementOfBytes (elementBytes e) = e := by
  have h1 : (K.toBytes (e.limb 0)).length = 8 := by simp [K.toBytes, wordBytes_length]
  have h2 : (K.toBytes (e.limb 0) ++ K.toBytes (e.limb 1)).length = 8 * 2 := by
    simp [K.toBytes, wordBytes_length]
  simp only [elementOfBytes, elementBytes, List.reverse_reverse, E.toBytes]
  rw [littleEndianLane_eq_drop _ 1, littleEndianLane_eq_drop _ 2, Nat.mul_one,
    List.append_assoc, List.drop_left' h1, ← List.append_assoc, List.drop_left' h2]
  have h3 := littleEndianLane_wordBytes_append (e.limb 2).lane []
  rw [List.append_nil] at h3
  simp only [List.append_assoc, K.toBytes, littleEndianLane_wordBytes_append, h3]
  exact ofLimbs_limb e

theorem card_uint8 : Fintype.card UInt8 = 2 ^ 8 :=
  (Fintype.card_congr ⟨UInt8.toFin, UInt8.ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
    (Fintype.card_fin _)

theorem digestBytes_surjective (b : List.Vector UInt8 32) :
    ∃ d : Digest256, digestBytes d = b.1 := by
  let f : Digest256 → List.Vector UInt8 32 := fun d ↦ ⟨digestBytes d, digestBytes_length d⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun a b h ↦ digestBytes_injective (congrArg Subtype.val h), by
      rw [card_digest, card_vector, card_uint8, ← pow_mul]⟩
  obtain ⟨d, hd⟩ := hf.2 b
  exact ⟨d, congrArg Subtype.val hd⟩

/-- A digest is the element of its last bytes and its first bytes. -/
noncomputable def oodEquiv : Digest256 ≃ E × List.Vector UInt8 (32 - 24) := by
  refine Equiv.ofBijective (fun d ↦ (oodElement d, ⟨(digestBytes d).take (32 - 24),
    by simp [digestBytes_length]⟩))
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun ⟨e, p⟩ ↦ ?_, ?_⟩)
  · have hb : (p.1 ++ elementBytes e).length = 32 := by
      simp [p.2, length_elementBytes]
    obtain ⟨d, hd⟩ := digestBytes_surjective ⟨_, hb⟩
    refine ⟨d, Prod.ext ?_ (Subtype.ext ?_)⟩
    · simp only [oodElement, hd, List.drop_left' p.2, elementOfBytes_elementBytes]
    · simp only [hd, List.take_left' p.2]
  · rw [card_digest, Fintype.card_prod, card_E_eq, card_vector, card_uint8, ← pow_mul, ← pow_add,
      length_elementBytes]

/-- **The elements of a row of uniform digests are a uniform row.** -/
theorem sum_oodElement_row_div {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → E) → ℝ≥0∞) :
    (∑ v : ι → Digest256, f (oodElement ∘ v)) / Fintype.card (ι → Digest256) =
      (∑ e : ι → E, f e) / Fintype.card (ι → E) :=
  sum_fst_div ((Equiv.arrowCongr (Equiv.refl ι) oodEquiv).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)) f

theorem sum_sum_update {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] (k : ι)
    (g : (ι → γ) → ℝ≥0∞) :
    ∑ u : γ, ∑ v : ι → γ, g (Function.update v k u) = Fintype.card γ * ∑ v, g v := by
  have hinv : Function.Involutive fun p : γ × (ι → γ) ↦ (p.2 k, Function.update p.2 k p.1) :=
    fun p ↦ by simp
  rw [← Fintype.sum_prod_type',
    Fintype.sum_equiv hinv.toPerm (fun p ↦ g (Function.update p.2 k p.1)) (fun p ↦ g p.2)
    fun _ ↦ rfl,
    Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem sum_const_div {γ : Type} [Fintype γ] [Nonempty γ] (c : ℝ≥0∞) :
    (∑ _u : γ, c) / Fintype.card γ = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]

theorem sum_ite_div {γ : Type} [Fintype γ] (p : Prop) [Decidable p] (f : γ → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑ u, if p then f u else 0) / c = if p then (∑ u, f u) / c else 0 := by
  split_ifs <;> simp

/-! ## The rows -/

/-- The valid shapes at the rate exponent `logInvRate`. -/
abbrev ValidShape (logInvRate : ℕ) : Type := {s : Shape // s.Valid ∧ s.logInvRate = logInvRate}

variable {logInvRate : ℕ}

/-- **Input `i = (k, j)` of a row**: the label of coordinate `j` of `z^(k)` of the root `r`. -/
def rowLabel (s : ValidShape logInvRate) (r : Digest256) (i : Fin 2 × Fin s.1.n) : Bytes :=
  oodLabel s.1 r i.1 i.2

/-- The valid shape of a statement. -/
def stmtShape (x : Statement logInvRate) : ValidShape logInvRate := ⟨x.1.1, x.2⟩

/-- **The labels of the rows are distinct**: a label names its shape, its root and its
coordinate. -/
theorem rowLabel_inj {s s' : ValidShape logInvRate} {r r' : Digest256} {i : Fin 2 × Fin s.1.n}
    {i' : Fin 2 × Fin s'.1.n} (h : rowLabel s r i = rowLabel s' r' i') :
    s = s' ∧ r = r' ∧ (i.1 : ℕ) = i'.1 ∧ (i.2 : ℕ) = i'.2 := by
  unfold rowLabel oodLabel at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [digestBytes_length])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp)
  obtain ⟨-, h5⟩ := List.append_inj h3 rfl
  simp only [List.cons.injEq, and_true] at h2 h5
  have hs : s.1 = s'.1 := by
    show Shape.mk _ _ = Shape.mk _ _
    refine (Shape.mk.injEq _ _ _ _).mpr ⟨?_, s.2.2.trans s'.2.2.symm⟩
    simpa [toNat_toUInt8_n s.2.1, toNat_toUInt8_n s'.2.1] using congrArg UInt8.toNat h5.2
  have e1 := congrArg UInt8.toNat h2.1
  have e2 := congrArg UInt8.toNat h2.2
  simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at e1 e2
  have hn := s.2.1.2.1
  have hn' := s'.2.1.2.1
  have hm : maxVariables = 32 := rfl
  refine ⟨Subtype.ext hs, digestBytes_injective h4, ?_, ?_⟩
  · have := i.1.2
    have := i'.1.2
    omega
  · have := i.2.2
    have := i'.2.2
    omega

theorem rowLabel_ne (s : ValidShape logInvRate) (r : Digest256) {i k : Fin 2 × Fin s.1.n}
    (h : i ≠ k) : rowLabel s r i ≠ rowLabel s r k := fun he ↦ by
  obtain ⟨-, -, h1, h2⟩ := rowLabel_inj he
  exact h (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- The out-of-domain points of a row of elements, `z^(k)_j = e (k, j)`, on the variables of
level `0`. -/
def rowPoints (s : ValidShape logInvRate) (e : Fin 2 × Fin s.1.n → E) :
    Vector E ((code0 s.1).level.fold + (code0 s.1).level.mainVars) ×
      Vector E ((code0 s.1).level.fold + (code0 s.1).level.mainVars) :=
  ((Vector.ofFn fun j ↦ e (0, j)).cast (fold_add_mainVars s.2.1).symm,
    (Vector.ofFn fun j ↦ e (1, j)).cast (fold_add_mainVars s.2.1).symm)

/-- The word of the root `r` of level `0` of a valid shape under the hash answers `H`. -/
noncomputable def rowWord (s : ValidShape logInvRate) (H : Bytes → Option Digest256)
    (r : Digest256) : Word :=
  extract H r (code0 s.1).level.logDomain (2 ^ (code0 s.1).level.fold)

/-- The word `W` of a row is not separated at the points of the elements `e`. -/
def RowBad (s : ValidShape logInvRate) (W : Word) (e : Fin 2 × Fin s.1.n → E) : Prop :=
  ¬ (code0 s.1).OodSep (rowsOf (code0 s.1).level.fold
    (zkLaneO 0 [((code0 s.1).level.logDomain, 2 ^ (code0 s.1).level.fold, W)]
      (code0 s.1).n)) (rowPoints s e)

/-- **The first touch of a row.** Entry `j` of the log is the first entry at a label of the
row. -/
def firstTouch (ℓ : Log) (j : ℕ) (s : ValidShape logInvRate) (r : Digest256) : Prop :=
  (∃ (i : Fin 2 × Fin s.1.n) (d : Digest256), ℓ[j]? = some (.inl (rowLabel s r i, d))) ∧
    ∀ i, lookH (ℓ.take j) (rowLabel s r i) = none

/-- **A completed row is not separated.** Some row has a first touch, the log answers all its
labels as the table `B`, and the word of the root before the first touch is not separated at
the points of `B`. -/
def badCompleted (ℓ : Log) : Prop :=
  ∃ (s : ValidShape logInvRate) (r : Digest256) (j : ℕ) (B : Bytes → Digest256),
    firstTouch ℓ j s r ∧ (∀ i, lookH ℓ (rowLabel s r i) = some (B (rowLabel s r i))) ∧
      RowBad s (rowWord s (lookH (ℓ.take j)) r) fun i ↦ oodElement (B (rowLabel s r i))

/-- The digests that the log gives at the labels of a row, `v` where it gives none. -/
def rowOf (ℓ : Log) (s : ValidShape logInvRate) (r : Digest256)
    (v : Fin 2 × Fin s.1.n → Digest256) : Fin 2 × Fin s.1.n → Digest256 :=
  fun i ↦ (lookH ℓ (rowLabel s r i)).getD (v i)

/-- **The probability that a row is not separated** at the word of the log's first `j` entries,
over uniform answers at the labels that the log does not answer. -/
noncomputable def rowBad (ℓ : Log) (j : ℕ) (s : ValidShape logInvRate) (r : Digest256) :
    ℝ≥0∞ :=
  (∑ v : Fin 2 × Fin s.1.n → Digest256, ind (RowBad s (rowWord s (lookH (ℓ.take j)) r)
    (oodElement ∘ rowOf ℓ s r v))) / Fintype.card (Fin 2 × Fin s.1.n → Digest256)

open Classical in
/-- The potential of one row: `rowBad` at its first touch. -/
noncomputable def rowPot (ℓ : Log) (s : ValidShape logInvRate) (r : Digest256) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range ℓ.length, if firstTouch ℓ j s r then rowBad ℓ j s r else 0

/-- **The potential of the first touches**: the sum of `rowPot` over the rows. -/
noncomputable def touchPot (ℓ : Log) : ℝ≥0∞ :=
  ∑' w : ValidShape logInvRate × Digest256, rowPot ℓ w.1 w.2

/-- The step bound of the first touches. -/
noncomputable def eTouch : ℝ≥0∞ :=
  ((2 ^ 26 * maxVariables ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) ^ 2

/-! ### The row -/

theorem rowBad_le {ℓ : Log} {j : ℕ} {s : ValidShape logInvRate} {r : Digest256}
    (h : ∀ i, lookH ℓ (rowLabel s r i) = none) : rowBad ℓ j s r ≤ eTouch := by
  classical
  set W := rowWord s (lookH (ℓ.take j)) r
  have hrow : ∀ v, rowOf ℓ s r v = v := fun v ↦ funext fun i ↦ by simp [rowOf, h i]
  have hs := sum_oodElement_row_div fun e ↦ ind (RowBad s W e)
  simp only [rowBad, hrow]
  rw [hs]
  have hm : 1 ≤ (code0 s.1).level.fold + (code0 s.1).level.mainVars := by
    have := s.2.1.1
    rw [fold_add_mainVars s.2.1]
    unfold minVariables at this
    omega
  have hc := card_not_oodSep_le_of_valid s.2.1 hm (rowsOf (code0 s.1).level.fold
    (zkLaneO 0 [((code0 s.1).level.logDomain, 2 ^ (code0 s.1).level.fold, W)]
      (code0 s.1).n))
  have hp : (Fintype.card E : ℝ≥0∞) ^
      (2 * ((code0 s.1).level.fold + (code0 s.1).level.mainVars)) =
        Fintype.card (Fin 2 × Fin s.1.n → E) := by
    rw [fold_add_mainVars s.2.1, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow]
  rw [hp] at hc
  refine le_trans (ENNReal.div_le_div_right ?_ _) hc
  have he : ∑ e : Fin 2 × Fin s.1.n → E, ind (RowBad s W e) =
      ((Finset.univ.filter fun e ↦ RowBad s W e).card : ℝ≥0∞) := by
    simp only [ind]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [he]
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (rowPoints s)
    (fun e he ↦ by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
      exact he)
    fun e _ e' _ hee ↦ ?_)
  obtain ⟨h0, h1⟩ := Prod.mk.inj hee
  funext ⟨k, j⟩
  have h0' := congrArg (fun w ↦ (w.cast (fold_add_mainVars s.2.1))[j]) h0
  have h1' := congrArg (fun w ↦ (w.cast (fold_add_mainVars s.2.1))[j]) h1
  fin_cases k
  · simpa using h0'
  · simpa using h1'

/-! ### The log after one entry -/

theorem lookH_append_inl (ℓ : Log) (x : Bytes) (u : Digest256) (y : Bytes) :
    lookH (ℓ ++ [.inl (x, u)]) y = (lookH ℓ y).or (if x = y then some u else none) := by
  simp only [lookH, lookL_append, lookL_inl]

theorem lookH_append_inr (ℓ : Log) (p : KeccakState × KeccakState) (y : Bytes) :
    lookH (ℓ ++ [.inr p]) y = lookH ℓ y := by
  simp only [lookH, lookL_append, lookL_inr, Option.or_none]

theorem take_append_entry {ℓ : Log} {j : ℕ} (hj : j ≤ ℓ.length) (e : Entry) :
    (ℓ ++ [e]).take j = ℓ.take j :=
  List.take_append_of_le_length hj

theorem rowOf_append_rowLabel {ℓ : Log} {s : ValidShape logInvRate} {r : Digest256}
    {k : Fin 2 × Fin s.1.n} (hx : lookH ℓ (rowLabel s r k) = none) (u : Digest256)
    (v : Fin 2 × Fin s.1.n → Digest256) :
    rowOf (ℓ ++ [.inl (rowLabel s r k, u)]) s r v = rowOf ℓ s r (Function.update v k u) := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [rowOf, lookH_append_inl, hx]
  · simp [rowOf, lookH_append_inl, hik, Ne.symm (rowLabel_ne s r hik)]

theorem rowOf_append_of_ne {ℓ : Log} {s : ValidShape logInvRate} {r : Digest256} {x : Bytes}
    (hx : ∀ i, x ≠ rowLabel s r i) (u : Digest256) :
    rowOf (ℓ ++ [.inl (x, u)]) s r = rowOf ℓ s r := by
  funext v i
  simp [rowOf, lookH_append_inl, hx i]

theorem rowOf_append_inr (ℓ : Log) (s : ValidShape logInvRate) (r : Digest256)
    (p : KeccakState × KeccakState) : rowOf (ℓ ++ [.inr p]) s r = rowOf ℓ s r := by
  funext v i
  simp [rowOf, lookH_append_inr]

theorem rowBad_append_of_rowOf {ℓ : Log} {e : Entry} {j : ℕ} (hj : j ≤ ℓ.length)
    {s : ValidShape logInvRate} {r : Digest256} (h : rowOf (ℓ ++ [e]) s r = rowOf ℓ s r) :
    rowBad (ℓ ++ [e]) j s r = rowBad ℓ j s r := by
  simp only [rowBad, take_append_entry hj, h]

/-- **A fresh answer at a label of a row leaves its `rowBad` equal in average.** -/
theorem sum_rowBad_append_rowLabel {ℓ : Log} {j : ℕ} (hj : j ≤ ℓ.length)
    {s : ValidShape logInvRate} {r : Digest256} {k : Fin 2 × Fin s.1.n}
    (hx : lookH ℓ (rowLabel s r k) = none) :
    (∑ u, rowBad (ℓ ++ [.inl (rowLabel s r k, u)]) j s r) / Fintype.card Digest256 =
      rowBad ℓ j s r := by
  simp only [rowBad, take_append_entry hj, rowOf_append_rowLabel hx]
  rw [← ENNReal.sum_div, sum_sum_update k (fun v ↦ ind (RowBad s
    (rowWord s (lookH (ℓ.take j)) r) (oodElement ∘ rowOf ℓ s r v))), mul_div_assoc, mul_comm,
    ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]

/-! ### The first touch after one entry -/

theorem firstTouch_append {ℓ : Log} {j : ℕ} (hj : j < ℓ.length) (e : Entry)
    (s : ValidShape logInvRate) (r : Digest256) :
    firstTouch (ℓ ++ [e]) j s r ↔ firstTouch ℓ j s r := by
  simp only [firstTouch, List.getElem?_append_left hj, take_append_entry hj.le]

/-- The first touch at the new entry: the entry is at a label of the row, and the log answers
none of them. -/
theorem firstTouch_append_length (ℓ : Log) (e : Entry) (s : ValidShape logInvRate)
    (r : Digest256) :
    firstTouch (ℓ ++ [e]) ℓ.length s r ↔
      (∃ (k : Fin 2 × Fin s.1.n) (d : Digest256), e = .inl (rowLabel s r k, d)) ∧
        ∀ i, lookH ℓ (rowLabel s r i) = none := by
  simp [firstTouch, take_append_entry le_rfl, eq_comm]

open Classical in
theorem rowPot_append (ℓ : Log) (e : Entry) (s : ValidShape logInvRate) (r : Digest256) :
    rowPot (ℓ ++ [e]) s r =
      (∑ j ∈ Finset.range ℓ.length,
        if firstTouch ℓ j s r then rowBad (ℓ ++ [e]) j s r else 0) +
        if firstTouch (ℓ ++ [e]) ℓ.length s r then rowBad (ℓ ++ [e]) ℓ.length s r else 0 := by
  rw [rowPot, List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [firstTouch_append (Finset.mem_range.mp hj)]

theorem rowPot_append_of_rowOf {ℓ : Log} {e : Entry} {s : ValidShape logInvRate} {r : Digest256}
    (h : rowOf (ℓ ++ [e]) s r = rowOf ℓ s r)
    (he : ∀ (k : Fin 2 × Fin s.1.n) (d : Digest256), e ≠ .inl (rowLabel s r k, d)) :
    rowPot (ℓ ++ [e]) s r = rowPot ℓ s r := by
  rw [rowPot_append, firstTouch_append_length, ite_eq_right fun ⟨⟨k, d, hk⟩, _⟩ ↦ he k d hk,
    add_zero, rowPot]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [rowBad_append_of_rowOf (Finset.mem_range.mp hj).le h]

/-- **A fresh answer at a label of a row raises its potential by at most `eTouch`** in average:
equal at a row touched before, `rowBad_le` at its first touch. -/
theorem sum_rowPot_append_rowLabel {ℓ : Log} {s : ValidShape logInvRate} {r : Digest256}
    {k : Fin 2 × Fin s.1.n} (hx : lookH ℓ (rowLabel s r k) = none) :
    (∑ u, rowPot (ℓ ++ [.inl (rowLabel s r k, u)]) s r) / Fintype.card Digest256 ≤
      rowPot ℓ s r + eTouch := by
  classical
  simp only [rowPot_append, firstTouch_append_length]
  rw [Finset.sum_add_distrib, ENNReal.add_div, Finset.sum_comm, ENNReal.sum_div]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [rowPot]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sum_ite_div, sum_rowBad_append_rowLabel (Finset.mem_range.mp hj).le hx]
  · by_cases h : ∀ i, lookH ℓ (rowLabel s r i) = none
    · have he : ∀ u : Digest256, ∃ (k' : Fin 2 × Fin s.1.n) (d : Digest256),
          (.inl (rowLabel s r k, u) : Entry) = .inl (rowLabel s r k', d) := fun u ↦ ⟨k, u, rfl⟩
      simp only [he, h, implies_true, and_self, ite_true]
      rw [sum_rowBad_append_rowLabel le_rfl hx]
      exact rowBad_le h
    · simp only [h, and_false, ite_false, Finset.sum_const_zero, ENNReal.zero_div]
      exact zero_le

/-- A fresh answer raises the potential of a row by at most `eTouch` if it is at a label of the
row, and leaves it equal otherwise. -/
theorem sum_rowPot_append_le {ℓ : Log} {x : Bytes} (hx : lookH ℓ x = none)
    (s : ValidShape logInvRate) (r : Digest256) :
    (∑ u, rowPot (ℓ ++ [.inl (x, u)]) s r) / Fintype.card Digest256 ≤
      rowPot ℓ s r + eTouch * ind (∃ i, x = rowLabel s r i) := by
  by_cases hk : ∃ i, x = rowLabel s r i
  · obtain ⟨k, rfl⟩ := hk
    rw [ind_of ⟨k, rfl⟩, mul_one]
    exact sum_rowPot_append_rowLabel hx
  · rw [ind_of_not hk, mul_zero, add_zero]
    have hne : ∀ i, x ≠ rowLabel s r i := fun i h ↦ hk ⟨i, h⟩
    simp only [rowPot_append_of_rowOf (rowOf_append_of_ne hne _)
      (fun k d h ↦ hne k (congrArg Prod.fst (Sum.inl.inj h))), sum_const_div, le_rfl]

/-! ### The potential -/

/-- A byte string is a label of at most one row. -/
theorem tsum_ind_rowLabel_le_one (x : Bytes) :
    ∑' w : ValidShape logInvRate × Digest256, ind (∃ i, x = rowLabel w.1 w.2 i) ≤ 1 := by
  by_cases h : ∃ w : ValidShape logInvRate × Digest256, ∃ i, x = rowLabel w.1 w.2 i
  · obtain ⟨w, i, hi⟩ := h
    have hzero : ∀ w' ≠ w, ind (∃ i, x = rowLabel w'.1 w'.2 i) = 0 := fun w' hw' ↦
      ind_of_not fun ⟨i', hi'⟩ ↦ hw' (by
        obtain ⟨h1, h2, -⟩ := rowLabel_inj (hi'.symm.trans hi)
        exact Prod.ext h1 h2)
    rw [tsum_eq_single w hzero]
    exact ind_le_one _
  · push Not at h
    rw [tsum_eq_zero_iff.mpr fun w ↦ ind_of_not fun ⟨i, hi⟩ ↦ h w i hi]
    exact zero_le_one

/-- The average of `touchPot` after a fresh hash answer is the sum of the averages of the rows. -/
theorem sum_touchPot_append_div (ℓ : Log) (x : Bytes) :
    (∑ u, touchPot (logInvRate := logInvRate) (ℓ ++ [.inl (x, u)])) / Fintype.card Digest256 =
      ∑' w : ValidShape logInvRate × Digest256,
        (∑ u, rowPot (ℓ ++ [.inl (x, u)]) w.1 w.2) / Fintype.card Digest256 := by
  simp only [touchPot, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  congr 1
  exact (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm

theorem tsum_rowPot_append_le {ℓ : Log} {x : Bytes} (hx : lookH ℓ x = none) :
    ∑' w : ValidShape logInvRate × Digest256,
        (∑ u, rowPot (ℓ ++ [.inl (x, u)]) w.1 w.2) / Fintype.card Digest256 ≤
      touchPot (logInvRate := logInvRate) ℓ + eTouch := by
  have hs := fun w : ValidShape logInvRate × Digest256 ↦ sum_rowPot_append_le hx w.1 w.2
  have ht := Summable.tsum_le_tsum hs CompleteLattice.summable CompleteLattice.summable
  refine ht.trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left]
  exact add_le_add le_rfl (mul_le_of_le_one_right zero_le (tsum_ind_rowLabel_le_one x))

/-- **The step of the first touches.** A fresh answer raises `touchPot` by at most `eTouch` in
average (leanVM's `pot_logStepBelow`). -/
theorem touchPot_logStepAt : LogStepAt (touchPot (logInvRate := logInvRate)) fun _ ↦ eTouch := by
  refine ⟨fun ℓ x hx ↦ ?_, fun ℓ s _ ↦ ?_⟩
  · exact (sum_touchPot_append_div ℓ x).trans_le
      (tsum_rowPot_append_le ((lookL_eq_none_iff ℓ x).mpr hx))
  · have h : ∀ u, touchPot (logInvRate := logInvRate) (ℓ ++ [.inr (s, u)]) = touchPot ℓ := fun u ↦
      tsum_congr fun w ↦ rowPot_append_of_rowOf (rowOf_append_inr ℓ w.1 w.2 _)
        fun _ _ h ↦ by cases h
    simp only [h, sum_const_div]
    exact le_self_add

theorem touchPot_nil : touchPot (logInvRate := logInvRate) [] = 0 := by
  simp [touchPot, rowPot]

/-- **A completed row that is not separated** has potential at least one. -/
theorem one_le_touchPot {ℓ : Log} (h : badCompleted (logInvRate := logInvRate) ℓ) :
    1 ≤ touchPot (logInvRate := logInvRate) ℓ := by
  classical
  obtain ⟨s, r, j, B, hft, hB, hsep⟩ := h
  have hj : j < ℓ.length := by
    obtain ⟨⟨k, d, hk⟩, -⟩ := hft
    exact (List.getElem?_eq_some_iff.mp hk).1
  have hrow : ∀ v, rowOf ℓ s r v = fun i ↦ B (rowLabel s r i) :=
    fun v ↦ funext fun i ↦ by simp [rowOf, hB i]
  have hbad : rowBad ℓ j s r = 1 := by
    simp only [rowBad, hrow]
    simp only [Function.comp_def, ind_of hsep]
    exact sum_const_div 1
  calc (1 : ℝ≥0∞) = if firstTouch ℓ j s r then rowBad ℓ j s r else 0 := by
        rw [ite_eq_left hft, hbad]
    _ ≤ rowPot ℓ s r :=
        Finset.single_le_sum (f := fun j ↦ if firstTouch ℓ j s r then rowBad ℓ j s r else 0)
          (fun _ _ ↦ zero_le) (Finset.mem_range.mpr hj)
    _ ≤ touchPot ℓ := le_tsum (fun w ↦ rowPot ℓ w.1 w.2) (s, r)

/-- **The first-touch bound.** For a computation of at most `N` queries, a row is completed and
not separated at the word of its first touch with probability at most `N eTouch`. -/
theorem prEvent_badCompleted_le {α : Type} (X : OracleComp KeccakCalls α) (N : ℕ)
    (hX : IsTotalQueryBound X N) :
    Pr{let z ← (simulateQ loggedRO X).run []}[badCompleted (logInvRate := logInvRate) z.2] ≤
      N * eTouch := by
  have h := prEvent_run_loggedRO_le_of_freshStepAt (touchPot_logStepAt (logInvRate := logInvRate))
    X N hX []
    (fun _ ℓ ↦ badCompleted (logInvRate := logInvRate) ℓ) fun _ _ hz ↦ one_le_touchPot hz
  rwa [touchPot_nil, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h

/-! ## The points that the verifier derives -/

theorem mapM_option_eq_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    simp [List.mapM_cons, h a List.mem_cons_self,
      mapM_option_eq_some f g l fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

theorem mapM_option_eq_none {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∃ a ∈ l, f a = none) → l.mapM f = none
  | [], ⟨_, ha, _⟩ => absurd ha List.not_mem_nil
  | a :: l, ⟨b, hb, hfb⟩ => by
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [List.mapM_cons, hfb]
    · simp [List.mapM_cons, mapM_option_eq_none f l ⟨b, hb, hfb⟩]

/-- The coordinates of one point read the answers of the hash. -/
theorem mapM_coordinates_eq_some {f : ℕ → Option Digest256} {n : ℕ} {l : List E}
    (h : (List.range n).mapM (fun j ↦ (f j).map oodElement) = some l) :
    (∀ j < n, f j ≠ none) ∧ l = (List.range n).map fun j ↦ oodElement ((f j).getD default) := by
  by_cases hall : ∀ j < n, f j ≠ none
  · refine ⟨hall, ?_⟩
    rw [mapM_option_eq_some _ _ _ fun j hj ↦ ?_] at h
    · exact (Option.some.inj h).symm
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hall j (List.mem_range.mp hj))
      simp [hd]
  · push Not at hall
    obtain ⟨j, hj, hn⟩ := hall
    rw [mapM_option_eq_none _ _ ⟨j, List.mem_range.mpr hj, by simp [hn]⟩] at h
    cases h

/-- **The points that the verifier derives read the answers of the hash.** If the out-of-domain
points of a root over the partial hash `H` are `p`, then `H` answers all their labels, and `p`
are the points at the table of these answers. -/
theorem oodPointsWithHash_eq_some {H : Bytes → Option Digest256} {shape : Shape}
    {root : Digest256} {p : List E × List E}
    (h : oodPointsWithHash H shape root = some p) :
    (∀ (k : Fin 2) (j : Fin shape.n), H (oodLabel shape root k j) ≠ none) ∧
      p = ((oodPointAt (fun y ↦ (H y).getD default) shape root 0).toList,
        (oodPointAt (fun y ↦ (H y).getD default) shape root 1).toList) := by
  have hf : ∀ k j : ℕ, (H (oodLabel shape root k j) >>= fun d ↦ pure (oodElement d)) =
      (H (oodLabel shape root k j)).map oodElement := fun k j ↦ by
    cases H (oodLabel shape root k j) <;> rfl
  simp only [oodLabel, oodElement] at hf
  simp only [oodPointsWithHash, hf] at h
  obtain ⟨z0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a0, rfl⟩ := mapM_coordinates_eq_some h0
  obtain ⟨a1, rfl⟩ := mapM_coordinates_eq_some h1
  refine ⟨fun k j ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := k
    interval_cases k
    · exact a0 j j.2
    · exact a1 j j.2
  · rw [← Option.some.inj h]
    refine Prod.ext ?_ ?_ <;>
      exact List.ext_getElem (by simp [oodPointAt]) (by simp [oodPointAt, oodLabel, oodElement])

/-- **The points that the verifier derives** on a reachable outcome are the points at a table
that agrees with the final log, which answers all their labels. -/
theorem oodPoints_of_mem_support {A : OracleComp KeccakCalls (Statement logInvRate × Proof)}
    {z : ((Statement logInvRate × Proof) × (List E × List E) × Bool) × Log}
    (hz : z ∈ support ((simulateQ loggedRO (A >>= fun a ↦ (a, ·) <$> romVerifier a)).run [])) :
    (∀ i, lookH z.2 (rowLabel (stmtShape z.1.1.1) z.1.1.1.1.2.1.root i) ≠ none) ∧
      z.1.2.1 = ((oodPointAt (fun y ↦ (lookH z.2 y).getD default) z.1.1.1.1.1
          z.1.1.1.1.2.1.root 0).toList,
        (oodPointAt (fun y ↦ (lookH z.2 y).getD default) z.1.1.1.1.1
          z.1.1.1.1.2.1.root 1).toList) := by
  have h := (simulateQ_look_of_mem_support _ [] z hz).2 z.2 (List.prefix_refl _)
  obtain ⟨⟨a', p'⟩, ℓ⟩ := z
  rw [simulateQ_bind] at h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨p, hp, hap⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hap
  simp only [romVerifier, simulateQ_bind, simulateQ_oodPointsWithHash, simulateQ_pure] at hp
  obtain ⟨c, hc, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨b, -, hb⟩ := Option.bind_eq_some_iff.mp hp
  have hpc : p = (c, b) := by simpa using hb.symm
  subst hpc
  obtain ⟨hall, hc⟩ := oodPointsWithHash_eq_some (H := lookH ℓ) hc
  exact ⟨fun i ↦ hall i.1 i.2, hc⟩

/-! ## Knowledge soundness at the cut -/

/-- The out-of-domain label carries the root at byte `13`. -/
theorem chunkAt_oodLabel (shape : Shape) (root : Digest256) (k j : ℕ) :
    chunkAt 13 (oodLabel shape root k j) = digestBytes root := by
  have hl : ("leanPCS-ood".toUTF8.toList ++ [version.toUInt8, shape.n.toUInt8]).length = 13 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [show "leanPCS-ood".toUTF8.toList.length = 11 by decide +kernel]
  rw [chunkAt, oodLabel, List.append_assoc _ (digestBytes root), ← hl, List.drop_left,
    List.take_left' (digestBytes_length root)]

/-- **The word at three times.** Without failure, the word of a root from the entries before an
entry at one of its out-of-domain labels is the word from the entries before any later cut, and
the word from the whole log. -/
theorem extract_take_eq_of_oodLabel {ℓ : Log}
    (hf : ¬ Fail (leanPcsSeedsOod (logInvRate := logInvRate)) ℓ)
    {j k : ℕ} (hj : j < ℓ.length) {shape : Shape} {root : Digest256} {a b : ℕ} {d : Digest256}
    (he : ℓ[j] = .inl (oodLabel shape root a b, d)) (hjk : j ≤ k) (ht w : ℕ) :
    extract (lookH (ℓ.take j)) root ht w = extract (lookH (ℓ.take k)) root ht w ∧
      extract (lookH (ℓ.take k)) root ht w = extract (lookH ℓ) root ht w := by
  have hr : HEntriesBefore ℓ root j := fun i' hi' x hx ↦
    lt_of_chunk hf hi' hj hx he (o := 13)
      (by simp [leanPcsSeedsOod]) (chunkAt_oodLabel shape root a b)
  have hrk : HEntriesBefore ℓ root k := fun i' hi' x hx ↦ (hr i' hi' x hx).trans_le hjk
  exact ⟨(extract_take_eq hf hr ht w).trans (extract_take_eq hf hrk ht w).symm,
    extract_take_eq hf hrk ht w⟩

/-- **The event at a cut.** At a cut `k` at or after a first touch `j` of the root, the claim is
false for the table that `(y_0, y_1)` picks from the word of the root under the log's first `k`
entries, at the points `oodPoints`. -/
def BadCut (x : Statement logInvRate) (oodPoints : List E × List E) (ℓ : Log) : Prop :=
  ∃ j k, j ≤ k ∧ firstTouch ℓ j (stmtShape x) x.1.2.1.root ∧
    ∀ f, (code0 x.1.1).pick (rowWord (stmtShape x) (lookH (ℓ.take k)) x.1.2.1.root)
      (levelPoints x oodPoints) (x.1.2.1.oodValues.1, x.1.2.1.oodValues.2) = some f →
        ¬ (stmtClaim x).Holds f

/-- On a reachable outcome, an accepted proof with the event at a cut has the event `BadRom` at
the final cache and no failure of the log, a completed row that is not separated, or a failure of
the log. -/
theorem badCut_imp {A : OracleComp KeccakCalls (Statement logInvRate × Proof)}
    {z : ((Statement logInvRate × Proof) × (List E × List E) × Bool) × Log}
    (hz : z ∈ support ((simulateQ loggedRO (A >>= fun a ↦ (a, ·) <$> romVerifier a)).run []))
    (hacc : z.1.2.2 = true) (hb : BadCut z.1.1.1 z.1.2.1 z.2) :
    (z.1.2.2 = true ∧ BadRom z.1.1.1 (cacheOf z.2) z.1.2.1 ∧
        ¬ Fail (leanPcsSeedsOod (logInvRate := logInvRate)) z.2) ∨
      badCompleted (logInvRate := logInvRate) z.2 ∨
      Fail (leanPcsSeedsOod (logInvRate := logInvRate)) z.2 := by
  obtain ⟨j, k, hjk, hft, hpick⟩ := hb
  by_cases hf : Fail (leanPcsSeedsOod (logInvRate := logInvRate)) z.2
  · exact .inr (.inr hf)
  obtain ⟨i, d, hjd⟩ := hft.1
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hjd
  have hw := extract_take_eq_of_oodLabel hf hj he hjk
    (code0 z.1.1.1.1.1).level.logDomain (2 ^ (code0 z.1.1.1.1.1).level.fold)
  obtain ⟨hkeys, hc⟩ := oodPoints_of_mem_support hz
  set B : Bytes → Digest256 := fun y ↦ (lookH z.2 y).getD default
  have hj' : rowWord (stmtShape z.1.1.1) (lookH (z.2.take j)) z.1.1.1.1.2.1.root =
      rootWord z.1.1.1 (cacheOf z.2) := hw.1.trans hw.2
  have hk' : rowWord (stmtShape z.1.1.1) (lookH (z.2.take k)) z.1.1.1.1.2.1.root =
      rootWord z.1.1.1 (cacheOf z.2) := hw.2
  have hpts : levelPoints z.1.1.1 z.1.2.1 = rowPoints (stmtShape z.1.1.1)
      fun i ↦ oodElement (B (rowLabel (stmtShape z.1.1.1) z.1.1.1.1.2.1.root i)) := by
    rw [hc, levelPoints_oodPointAt]
    rfl
  by_cases hsep : (code0 z.1.1.1.1.1).OodSep (rowsOf (code0 z.1.1.1.1.1).level.fold
      (zkLaneO 0 [((code0 z.1.1.1.1.1).level.logDomain,
        2 ^ (code0 z.1.1.1.1.1).level.fold, rootWord z.1.1.1 (cacheOf z.2))]
        (code0 z.1.1.1.1.1).n)) (levelPoints z.1.1.1 z.1.2.1)
  · refine .inl ⟨hacc, ⟨hsep, fun f hf' ↦ hpick f ?_⟩, hf⟩
    rw [hk']
    exact hf'
  · refine .inr (.inl ⟨stmtShape z.1.1.1, z.1.1.1.1.2.1.root, j, B, hft, fun i ↦ ?_, ?_⟩)
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hkeys i)
      simp [B, hd]
    · rw [hj']
      rw [hpts] at hsep
      exact hsep

/-- **Knowledge soundness at the cut in the random-oracle model.** An adversary of `QA` queries
makes the verifier accept with the event `BadCut` at the points that the verifier derives with
probability at most `N 2^-securityBits` (`leanPcs_knowledgeRom`), plus `N eTouch` for the first
touches (`prEvent_badCompleted_le`), plus `failBound leanPcsSeedsOod N` for the failure of the
log (`prEvent_fail_le`), at `N = QA + 128 + zkQueryBound` queries. -/
theorem leanPcs_knowledgeCut (A : OracleComp KeccakCalls (Statement logInvRate × Proof)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← (simulateQ loggedRO (A >>= fun a ↦ (a, ·) <$> romVerifier a)).run []}[
      z.1.2.2 = true ∧ BadCut z.1.1.1 z.1.2.1 z.2] ≤
      ((QA + (128 + zkQueryBound) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits +
      ((QA + (128 + zkQueryBound) : ℕ) : ℝ≥0∞) * eTouch +
      failBound (leanPcsSeedsOod (logInvRate := logInvRate)) (QA + (128 + zkQueryBound)) := by
  have hfull : IsTotalQueryBound (A >>= fun a ↦ (a, ·) <$> romVerifier a)
      (QA + (128 + zkQueryBound)) :=
    isTotalQueryBound_bind hA fun a ↦
      (isQueryBound_map_iff _ _ _ _ _).2 (isTotalQueryBound_romVerifier a)
  refine (prEvent_mono_of_support _ _ _ fun z hz h ↦ badCut_imp hz h.1 h.2).trans ?_
  refine (prEvent_or_le _ _ _).trans ?_
  rw [add_assoc]
  exact add_le_add (leanPcs_knowledgeRom A QA hA) ((prEvent_or_le _ _ _).trans (add_le_add
    (prEvent_badCompleted_le _ _ hfull) (prEvent_fail_le _ _ _ hfull)))

/-! ## The bytes of a claim -/

theorem drop_flatMap_append {α : Type} (f : α → Bytes) {m : ℕ} (hf : ∀ a, (f a).length = m) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length) (rest : Bytes),
      (l.flatMap f ++ rest).drop (m * i) = f l[i] ++ ((l.drop (i + 1)).flatMap f ++ rest)
  | a :: l, 0, _, rest => by simp
  | a :: l, i + 1, hi, rest => by
    have h := drop_flatMap_append f hf l i (by simpa using hi) rest
    rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← hf a,
      List.drop_length_add_append, hf a, h]
    simp

/-- **The bytes of a statement's claim decode to the statement.** -/
theorem decodeClaim_claimBytes (x : Statement logInvRate) :
    decodeClaim logInvRate (claimBytes x.1.1 x.1.2.1 x.1.2.2) = some x.1 := by
  obtain ⟨⟨shape, ⟨root, ood0, ood1⟩, ⟨point, value⟩⟩, hs, rfl⟩ := x
  set es := ood0 :: ood1 :: (point.toList ++ [value]) with hes
  set L := es.flatMap elementBytes with hL
  have hb : claimBytes shape ⟨root, ood0, ood1⟩ ⟨point, value⟩ =
      version.toUInt8 :: shape.n.toUInt8 :: (digestBytes root ++ L) := by
    simp [claimBytes, Commitment.bytes, hL, hes, List.flatMap_append]
  have hel : ∀ k (hk : k < es.length), elementOfBytes ((L.drop (24 * k)).take 24) = es[k] :=
    fun k hk ↦ by
      have h := drop_flatMap_append elementBytes length_elementBytes es k hk []
      rw [List.append_nil] at h
      rw [hL, h, List.take_left' (length_elementBytes _), elementOfBytes_elementBytes]
  have h0 : elementOfBytes (L.take 24) = ood0 := hel 0 (by simp [hes])
  have h1 : elementOfBytes ((L.drop 24).take 24) = ood1 := hel 1 (by simp [hes])
  have hpt : (Vector.ofFn fun j : Fin shape.n ↦ elementOfBytes ((L.drop (24 * (j + 2))).take 24)) =
      point := Vector.ext fun k hk ↦ by
    rw [Vector.getElem_ofFn, hel (k + 2) (by simp [hes]; omega)]
    simp [hes, List.getElem_append_left (by simpa using hk : k < point.toList.length)]
  have hval : elementOfBytes ((L.drop (24 * (shape.n + 2))).take 24) = value :=
    (hel (shape.n + 2) (by simp [hes])).trans (by simp [hes])
  have hn := toNat_toUInt8_n hs
  rw [hb]
  simp only [decodeClaim, takeDigest_digestBytes_append]
  generalize hk : shape.n.toUInt8.toNat = k
  obtain rfl : k = shape.n := hk.symm.trans hn
  simp [h0, h1, hpt, hval, hs, hb]

/-- **A decoded claim has a valid shape**, and its bytes are the bytes decoded. -/
theorem decodeClaim_eq_some {bytes : Bytes} {y : (shape : Shape) × Commitment × PcsClaim shape.n}
    (h : decodeClaim logInvRate bytes = some y) :
    y.1.Valid ∧ y.1.logInvRate = logInvRate ∧ claimBytes y.1 y.2.1 y.2.2 = bytes := by
  unfold decodeClaim at h
  rcases bytes with _ | ⟨_, _ | ⟨n, rest⟩⟩
  · simp at h
  · simp at h
  rcases ht : takeDigest rest with _ | ⟨root, rest'⟩
  · simp [ht] at h
  simp only [ht, Option.bind_eq_bind, Option.bind_some] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  exact ⟨hc.1, rfl, hc.2⟩

end

end LeanPcs.Sound
