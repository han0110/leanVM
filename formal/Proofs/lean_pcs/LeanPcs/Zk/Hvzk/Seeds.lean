/-
  LeanPcs.Zk.Hvzk.Seeds

  The value of a lane at a leaf, its seed part, and the seeds that hide the values of a lane at
  `t + 1` leaves on any domain.
-/

module

public import LeanPcs.Parameters.Layout
public import LeanVM.Protocol.Whir.NovelBasis
public import LeanPcs.ToVCVio.Uniform
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The seeds

A lane `[f | r | s | v]` of a level is the polynomial `P(x) = Σ_e lane[e] X_(position e)(x)`, and
its value at leaf `v` is `P` at the domain point `x_v` (`laneValue`). The seed cells
`r_c = lane[2^μ + c]` add the seed part `Σ_c r_c X_(position (2^μ + c))(x_v)` (`laneValue_seeds`,
`seedPart`). The seed part is onto its values at `s ≤ t + 1` distinct leaves ([CFW26] Lemma 3.29,
`seedPart_surjective`).

* `seedLanes_evalDistEq`: with uniform seeds of their own, the values of lanes at `s ≤ t + 1`
  distinct leaves are uniform, whatever their other cells are.

The folded seed `Σ_u eq(γ, u) r_u` is not hidden by the seeds. It enters the next message, which
the next level hides.

* `card_le_card_ker_mul`: an additive map to `W` has at least `|G| / |W|` elements in its kernel.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Finset
  OracleComp
open scoped ENNReal

@[expose] public section

/-! ## The value of a lane and its seeds -/

section Seeds

variable (level : Level) {F : Type} [Field F] [Algebra K F]

/-- **The value of a lane at leaf `v`**, `P(x_v) = Σ_e lane[e] X_(position e)(x_v)` in the novel
basis, the lane in cell order. -/
def laneValue (lane : List F) (v : ℕ) : F :=
  ∑ e ∈ range lane.length, lane.getD e 0 *
    algebraMap K F (novelAt (Model.position level e) (K.ofBits v))

/-- **The seed part of a lane** at the leaves `x q`:
`Σ_(c < t+1) r_c X_(position (2^μ + c))(x_(x q))`, additive in the seed `r`. -/
def seedPart {s : ℕ} (x : Fin s → ℕ) : (Fin level.seedLen → F) →+ (Fin s → F) where
  toFun seed q := ∑ c, seed c * algebraMap K F
    (novelAt (Model.position level (2 ^ level.mainVars + c)) (K.ofBits (x q)))
  map_zero' := by funext q; simp
  map_add' u v := by funext q; simp [add_mul, Finset.sum_add_distrib]

private theorem laneValue_split (main mid rest : List F) (v : ℕ) :
    laneValue level (main ++ mid ++ rest) v =
      ∑ e ∈ range main.length, main.getD e 0 *
        algebraMap K F (novelAt (Model.position level e) (K.ofBits v)) +
      ∑ j ∈ range mid.length, mid.getD j 0 * algebraMap K F
        (novelAt (Model.position level (main.length + j)) (K.ofBits v)) +
      ∑ k ∈ range rest.length, rest.getD k 0 * algebraMap K F (novelAt
        (Model.position level (main.length + mid.length + k)) (K.ofBits v)) := by
  rw [laneValue, List.length_append, List.length_append, sum_range_add, sum_range_add]
  congr 1
  congr 1
  · exact sum_congr rfl fun e he ↦ by
      rw [List.getD_append _ _ _ _ (by simp; have := mem_range.1 he; omega),
        List.getD_append _ _ _ _ (mem_range.1 he)]
  · exact sum_congr rfl fun j hj ↦ by
      rw [List.getD_append _ _ _ _ (by simp; have := mem_range.1 hj; omega),
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  · exact sum_congr rfl fun k _ ↦ by
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_append, Nat.add_sub_cancel_left]

/-- **The seed part of a lane**: the `t + 1` cells after the `2^μ` main cells are the seeds, which
add `Σ_c r_c X_(position (2^μ + c))(x_v)` to the value. -/
theorem laneValue_seeds (main mask rest : List F) (hmain : main.length = 2 ^ level.mainVars)
    (seed : Fin level.seedLen → F) (v : ℕ) :
    laneValue level (main ++ List.ofFn seed ++ mask ++ rest) v =
      laneValue level (main ++ List.replicate level.seedLen 0 ++ mask ++ rest) v +
        seedPart level (fun _ : Fin 1 ↦ v) seed 0 := by
  have hzero : ∑ j ∈ range level.seedLen, (List.replicate level.seedLen (0 : F)).getD j 0 *
      algebraMap K F (novelAt (Model.position level (main.length + j))
        (K.ofBits v)) = 0 :=
    sum_eq_zero fun j _ ↦ by simp
  rw [List.append_assoc (main ++ _) mask rest, List.append_assoc (main ++ _) mask rest,
    laneValue_split, laneValue_split, List.length_ofFn, List.length_replicate, hzero, add_zero,
    add_right_comm,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ (List.ofFn seed).getD j 0 * algebraMap K F
      (novelAt (Model.position level (main.length + j)) (K.ofBits v)))]
  congr 1
  refine sum_congr rfl fun c _ ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, hmain]

variable {level} [Fintype F] [SampleableType F] {s : ℕ} {x : Fin s → ℕ}

/-- **Lanes with their own seeds**: lane `u` of `m` lanes takes its seed and the values `q u` of
its other cells at the leaves. Then the values of the lanes are uniform. -/
theorem seedLanes_evalDistEq {m : ℕ} (hx : Function.Surjective (seedPart level (F := F) x))
    (q : Fin m → Fin s → F) :
    (fun seeds : Fin m → Fin level.seedLen → F ↦ fun u ↦ q u + seedPart level x (seeds u)) <$>
      ($ᵗ (Fin m → Fin level.seedLen → F)) =ᵈ ($ᵗ (Fin m → Fin s → F)) := by
  let φ : (Fin m → Fin level.seedLen → F) →+ (Fin m → Fin s → F) :=
    { toFun := fun seeds v ↦ seedPart level x (seeds v)
      map_zero' := by funext v; simp
      map_add' := fun a c ↦ by funext v; simp }
  have hφ : Function.Surjective φ := fun values ↦
    ⟨fun v ↦ (hx (values v)).choose, funext fun v ↦ (hx (values v)).choose_spec⟩
  exact map_uniformSample_evalDistEq_of_affine φ hφ q

end Seeds

/-! ## The kernel of an additive map -/

section Kernel

/-- **Each fiber of an additive map is at most its kernel.** -/
theorem card_fiber_le_card_ker {G W : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup W] [DecidableEq W] (φ : G →+ W) (w : W) :
    #(univ.filter fun x ↦ φ x = w) ≤ #(univ.filter fun x ↦ φ x = 0) := by
  by_cases h : ∃ x₀, φ x₀ = w
  · obtain ⟨x₀, rfl⟩ := h
    refine card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_) fun x _ y _ h ↦ ?_
    · rw [mem_coe, mem_filter] at hx ⊢
      exact ⟨mem_univ _, by rw [map_sub, hx.2, sub_self]⟩
    · exact sub_left_injective h
  · rw [filter_false_of_mem fun x _ hx ↦ h ⟨x, hx⟩, card_empty]
    exact Nat.zero_le _

/-- **An additive map to `W` has at least `|G| / |W|` elements in its kernel.** -/
theorem card_le_card_ker_mul {G W : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup W] [Fintype W] [DecidableEq W] (φ : G →+ W) :
    Fintype.card G ≤ #(univ.filter fun x ↦ φ x = 0) * Fintype.card W := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := φ) (t := univ) fun _ _ ↦ mem_univ _,
    ← card_univ (α := W), mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun w _ ↦ by simpa using card_fiber_le_card_ker φ w

end Kernel

end

end LeanPcs.Zk
