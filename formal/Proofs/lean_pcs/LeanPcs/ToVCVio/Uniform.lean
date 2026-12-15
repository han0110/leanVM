/-
  LeanPcs.ToVCVio.Uniform

  Uniform samples on VCVio's `ProbComp`: the image of a uniform draw under a map with fibers of one
  size and under an affine map, the composition of blocks of uniform values, and a uniform pad.
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import LeanVM.Protocol.FieldOracle
import VCVio.OracleComp.EvalDist.Sum

/-!
# Uniform samples

Honest-verifier zero knowledge with error zero in the interactive oracle model says that a
simulator outputs the law of the view, as in [CFW26] Definition 4.3 with the error zero. A
statement of that form is an equality in distribution `real =ᵈ simulated` of two `ProbComp`s.
The lemmas here are the facts about uniform samples that its proof uses.

## Fibers

Two declarations are verbatim copies from the leanPCS repository at commit
`bd670a9116cd592416e7727ed004498fb8fa53e8`, file `formal/QuotientSecurity/ZeroKnowledge.lean`
(section `Fibers`):

* `probOutput_map_uniform_of_fibers` (verbatim): a uniform draw pushed through a map whose fibers
  have one size is uniform;
* `card_fiber_affine` (verbatim): the fibers of `x ↦ e + φ x`, `φ` a surjective additive map, have
  the size of the kernel.

Their form as an equality in distribution:

* `map_uniformSample_evalDistEq_of_fibers`: `probOutput_map_uniform_of_fibers` as an equality in
  distribution;
* `map_uniformSample_evalDistEq_of_affine`: the image of a uniform draw under `x ↦ e + φ x`, `φ` a
  surjective additive map, is uniform.
* `prEvent_eq_tsum_fiber`: an event is the sum over the outputs of a map of the event on each
  fiber.

## Composition

The sequential composition of honest-verifier zero knowledge over the levels, after [CFW26]
Theorem 4.7 and Definition 4.5. A level's values are a function of the earlier view and of the
level's fresh randomness, and they are uniform for every earlier view; then they are uniform and
independent of the earlier view. Applied level by level, the values that the simulator draws are
uniform and independent over all levels.

* `map_uniform_prod_evalDistEq`: if `g` sends the uniform draw of `M` to that of `A` and every
  `f m` sends the uniform draw of `R` to that of `V`, then `(g m, f m r)` is uniform on `A × V`.
* `map_uniform_prod_tail_evalDistEq`: the step of the induction over the levels. A level's values
  are uniform, and the values of the later levels have one law from every state that the level
  passes on; then both together are the uniform values and an independent draw of that law.
* `bind_prod_evalDistEq`: if the public part `v m` of a history has the law `A` and the
  continuation from every history `m` has the law `S (v m)`, the two are a draw `a` of `A` and a
  draw of `S a`.

## The pad

The out-of-domain answer of a code switch adds to a fixed value the pad weights times a uniform pad,
`Σ_q β_q ζ_q` (`switchOod_evalDistEq`). Its case of one pad cell is `a + γ ζ_pad`, with `γ ≠ 0` and
the pad `ζ_pad` uniform and independent of the rest.

* `map_add_mul_uniform_evalDistEq`: `a + γ ζ_pad` with a uniform pad and `γ ≠ 0` is uniform.
-/

namespace LeanPcs.Zk

open OracleComp

@[expose] public section

section Fibers

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] [SampleableType α]
  [SampleableType β]

/-- A uniform sample pushed through a map whose fibers all have the same size is uniform. -/
theorem probOutput_map_uniform_of_fibers (f : α → β) (c : ℕ)
    (hc : ∀ b, (Finset.univ.filter fun x => f x = b).card = c) (b : β) :
    Pr{let x ← f <$> ($ᵗ α)}[x = b] = Pr{let x ← $ᵗ β}[x = b] := by
  have hsum : Fintype.card α = c * Fintype.card β := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp [hc, mul_comm]
  have hα : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨OracleComp.defaultResult ($ᵗ α)⟩
  have hc0 : (c : ENNReal) ≠ 0 := by
    intro h
    have : c = 0 := by exact_mod_cast h
    rw [this, zero_mul] at hsum
    omega
  rw [prEvent_map, SampleableType.prEvent_uniformSample,
    SampleableType.prEvent_uniformSample_eq_singleton, hc, hsum]
  push_cast
  rw [← mul_one (c : ENNReal), mul_assoc, one_mul,
    ENNReal.mul_div_mul_left _ _ hc0 (ENNReal.natCast_ne_top c), one_div]

/-- The fibers of an affine map over a surjective homomorphism all have the size of its kernel. -/
theorem card_fiber_affine {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [DecidableEq G] [DecidableEq H] (φ : G →+ H) (hs : Function.Surjective φ) (e b : H) :
    (Finset.univ.filter fun x => e + φ x = b).card =
      (Finset.univ.filter fun x => φ x = 0).card := by
  obtain ⟨x₀, hx₀⟩ := hs (b - e)
  refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [map_sub, hx₀, ← hx.2]
    abel
  · intro x _ y _ h
    exact sub_left_injective h
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨y + x₀, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, hy.2, hx₀]
    abel

/-- **A map with fibers of one size sends the uniform draw to the uniform draw**, as an equality
in distribution. -/
theorem map_uniformSample_evalDistEq_of_fibers (f : α → β) (c : ℕ)
    (hc : ∀ b, (Finset.univ.filter fun x ↦ f x = b).card = c) :
    f <$> ($ᵗ α) =ᵈ ($ᵗ β) :=
  evalDistEq_iff_forall_prEvent_eq_output.mpr (probOutput_map_uniform_of_fibers f c hc)

/-- **An affine map over a surjective additive map sends the uniform draw to the uniform draw.** -/
theorem map_uniformSample_evalDistEq_of_affine {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [SampleableType G] [SampleableType H] (φ : G →+ H)
    (hs : Function.Surjective φ) (e : H) :
    (fun x ↦ e + φ x) <$> ($ᵗ G) =ᵈ ($ᵗ H) := by
  classical exact map_uniformSample_evalDistEq_of_fibers _ _ (card_fiber_affine φ hs e)

/-- An event is the sum over the outputs `o` of `f` of the event with `f x = o`. -/
theorem prEvent_eq_tsum_fiber {X O : Type} (mx : ProbComp X) (f : X → O) (p : X → Prop) :
    Pr{let x ← mx}[p x] = ∑' o, Pr{let x ← mx}[f x = o ∧ p x] := by
  classical
  rw [prEvent_eq_tsum_ite mx p, tsum_congr fun o ↦ prEvent_eq_tsum_ite mx _, tsum_comm]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : p x
  · simp only [hx, and_true, ↓reduceIte]
    simp_rw [@eq_comm _ (f x)]
    rw [tsum_ite_eq]
  · simp [hx]

end Fibers

section Composition

variable {α M R A V : Type} [SampleableType R] [SampleableType V]

/-- **Composition over the levels** ([CFW26] Theorem 4.7, the step of the induction over the
levels): the values `v r₁` of a level are uniform over its randomness `r₁`,
and from every state `s` the values `tail s r₂` of the levels after it have the law `T`. Then the
values of the level and of the levels after it, from the state `next r₁` that the level passes
on, are the uniform values and an independent draw of `T`. -/
theorem map_uniform_prod_tail_evalDistEq {S B : Type} [SampleableType M] (v : M → V)
    (hv : v <$> ($ᵗ M) =ᵈ ($ᵗ V)) (next : M → S) (tail : S → R → B) (T : ProbComp B)
    (ht : ∀ s, tail s <$> ($ᵗ R) =ᵈ T) :
    (fun p : M × R ↦ (v p.1, tail (next p.1) p.2)) <$> ($ᵗ (M × R)) =ᵈ
      (do let a ← $ᵗ V; let b ← T; return (a, b)) := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  have h1 : (fun p : M × R ↦ (v p.1, tail (next p.1) p.2)) <$>
      (do let a ← $ᵗ M; let b ← $ᵗ R; pure (a, b)) =
      ($ᵗ M) >>= fun m ↦ (fun b ↦ (v m, b)) <$> (tail (next m) <$> ($ᵗ R)) := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  have h2 : (($ᵗ M) >>= fun m ↦ (fun b ↦ (v m, b)) <$> T) =
      (v <$> ($ᵗ M)) >>= fun a ↦ (do let b ← T; return (a, b)) := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  rw [h1]
  refine (EvalDistEq.bind_right ($ᵗ M) fun m ↦ (ht (next m)).map (fun b ↦ (v m, b))).trans ?_
  rw [h2]
  exact hv.bind_left _

/-- **Two blocks of uniform values compose**: `g` sends the uniform draw of `M` to the uniform
draw of `A`, and for every `m`, `f m` sends the uniform draw of `R` to the uniform draw of `V`;
then `(g m, f m r)` over a uniform pair `(m, r)` is uniform on `A × V`. -/
theorem map_uniform_prod_evalDistEq [SampleableType M] [SampleableType A] (g : M → A)
    (hg : g <$> ($ᵗ M) =ᵈ ($ᵗ A)) (f : M → R → V) (hf : ∀ m, f m <$> ($ᵗ R) =ᵈ ($ᵗ V)) :
    (fun p : M × R ↦ (g p.1, f p.1 p.2)) <$> ($ᵗ (M × R)) =ᵈ ($ᵗ (A × V)) := by
  simpa only [← SampleableType.uniformSample_prod_eq_bind] using
    map_uniform_prod_tail_evalDistEq g hg (fun m ↦ m) f ($ᵗ V) hf

omit [SampleableType V] in
/-- **A view and a continuation on its public part** ([CFW26] Theorem 4.7, with the simulator of
the levels after a level run on the public state that the level passes on). The history `m` has
the public part `v m` of law `A`, and from every history the continuation `tail m` has the law
`S (v m)`. Then the public part and the continuation are a draw `a` of `A` and a draw of `S a`. -/
theorem bind_prod_evalDistEq {B : Type} (P : ProbComp M) (v : M → V) (A : ProbComp V)
    (hv : v <$> P =ᵈ A) (tail : M → ProbComp B) (S : V → ProbComp B)
    (ht : ∀ m, tail m =ᵈ S (v m)) :
    (P >>= fun m ↦ (fun b ↦ (v m, b)) <$> tail m) =ᵈ
      (A >>= fun a ↦ (fun b ↦ (a, b)) <$> S a) := by
  refine (EvalDistEq.bind_right P fun m ↦ (ht m).map fun b ↦ (v m, b)).trans ?_
  simpa only [bind_map_left] using hv.bind_left fun a ↦ (fun b ↦ (a, b)) <$> S a

end Composition

section Pad

open LeanVM.Parameters

/-- **A nonzero affine image of a uniform pad is uniform**: `a + γ ζ_pad` with `γ ≠ 0` and a
uniform pad `ζ_pad` is uniform in `E`. -/
theorem map_add_mul_uniform_evalDistEq (a : E) {γ : E} (hγ : γ ≠ 0) :
    (fun pad : E ↦ a + γ * pad) <$> ($ᵗ E) =ᵈ ($ᵗ E) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective
    ((AddGroup.addLeft_bijective a).comp (mulLeft_bijective₀ γ hγ))

end Pad

end

end LeanPcs.Zk
