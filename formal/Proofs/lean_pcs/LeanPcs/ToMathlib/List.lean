/-
  LeanPcs.ToMathlib.List

  General `List` lemmas Mathlib does not state, in Mathlib's namespace and naming.
-/

module

public import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Ring

/-!
# Entries of related lists and of flattened lists

* `List.Forall₂.getElem?`: two lists related entry by entry have related entries at each index.
* `List.Forall₂.exists_getElem?`: an entry of the first list has a related entry of the second
  list at its index.
* `List.exists_of_forall₂_mem`: an element of the second list has a related element in the first.
* `List.getElem?_flatten_offset`, `List.exists_flatten_offset`: entry `r` of list `i` is the entry
  of the flattened list at the offset of list `i` plus `r`, and each entry of the flattened list
  has this form.
* `List.getElem?_flatten_uniform`: entry `b` of list `v` of lists of `k` entries each is entry
  `v * k + b` of the flattened list.
-/

namespace List

public section

variable {α β : Type*} {R : α → β → Prop}

/-- Two lists related entry by entry have related entries at each index, both absent or both
present and related. -/
theorem Forall₂.getElem? {l₁ : List α} {l₂ : List β} (h : Forall₂ R l₁ l₂) (i : ℕ) :
    Option.Rel R l₁[i]? l₂[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons hab _ ih =>
    cases i with
    | zero => exact .some hab
    | succ i => exact ih i

/-- An entry of the first of two lists related entry by entry has a related entry of the second
at its index. -/
theorem Forall₂.exists_getElem? {l₁ : List α} {l₂ : List β} (h : Forall₂ R l₁ l₂) :
    ∀ {i : ℕ} {a : α}, l₁[i]? = some a → ∃ b, l₂[i]? = some b ∧ R a b := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro i a ha
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      exact ⟨_, rfl, ha ▸ hr⟩
    · exact ih ha

/-- Each element of the second list of `List.Forall₂ R` has a related element in the first. -/
theorem exists_of_forall₂_mem {l : List α} {m : List β} (h : Forall₂ R l m) {d : β} (hd : d ∈ m) :
    ∃ c ∈ l, R c d := by
  induction h with
  | nil => simp at hd
  | cons hr _ ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨c, hc, h⟩ := ih hd
      exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

/-! ## Entries of a flattened list -/

/-- **An entry of a flattened list** at the offset of list `i` plus `r`. -/
theorem getElem?_flatten_offset : ∀ (L : List (List α)) (i r : ℕ)
    (hi : i < L.length) (hr : r < L[i].length),
      L.flatten[((L.take i).map List.length).sum + r]? = some L[i][r]
  | [], _, _, hi, _ => by simp at hi
  | l :: L, 0, r, _, hr => by
    have hr' : r < l.length := by simpa using hr
    simp [List.getElem?_append_left hr']
  | l :: L, i + 1, r, hi, hr => by
    rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, add_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact getElem?_flatten_offset L i r (by simpa using hi) hr

/-- **The position of an entry of a flattened list** is its list and its index in the list. -/
theorem exists_flatten_offset : ∀ (L : List (List α)) (m : ℕ),
    m < L.flatten.length → ∃ i r, ∃ hi : i < L.length, r < L[i].length ∧
      m = ((L.take i).map List.length).sum + r
  | [], m, hm => by simp at hm
  | l :: L, m, hm => by
    by_cases hl : m < l.length
    · exact ⟨0, m, by simp, hl, by simp⟩
    · obtain ⟨i, r, hi, hr, hm'⟩ := exists_flatten_offset L (m - l.length)
        (by simp [List.length_flatten] at hm ⊢; omega)
      exact ⟨i + 1, r, by simpa using hi, hr, by
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega⟩

/-- The offset of list `v` in lists of `k` entries each. -/
theorem sum_take_of_forall_length : ∀ (t : List (List α)) (k v : ℕ),
    (∀ c ∈ t, c.length = k) → ((t.take v).map List.length).sum = min v t.length * k
  | [], _, v, _ => by simp
  | c :: t, k, 0, _ => by simp
  | c :: t, k, v + 1, hc => by
    rw [List.take_succ_cons, List.map_cons, List.sum_cons, hc c (by simp),
      sum_take_of_forall_length t k v fun c' h ↦ hc c' (by simp [h])]
    simp only [List.length_cons, Nat.add_min_add_right]
    ring

/-- **Entry `b` of list `v`** of lists of `k` entries each, in the flattened list. -/
theorem getElem?_flatten_uniform {t : List (List α)} {k : ℕ}
    (hk : ∀ c ∈ t, c.length = k) {v b : ℕ} (hv : v < t.length) (hb : b < k) :
    ∃ hb' : b < t[v].length, t.flatten[v * k + b]? = some t[v][b] := by
  have hb' : b < t[v].length := by rw [hk _ (List.getElem_mem _)]; exact hb
  refine ⟨hb', ?_⟩
  have := getElem?_flatten_offset t v b hv hb'
  rwa [sum_take_of_forall_length t k v hk, min_eq_left hv.le] at this

end

end List
