/-
  LeanPcs.Zk.Hvzk.Coins

  The padded answers of the code switches, and the coins of the honest prover as uniform draws.
-/

module

public import Security.LeanPcsCompleteness
public import LeanPcs.Zk.Masks

/-!
# The padded answers and the coins

[CFW26] Lemma 9.4: an answer `a + ⟨w, pad⟩` with a uniform pad and a pad weight `w` that is not
zero is uniform, for every `a`. The code switch from level `i` pads its answer
`⟨eq(z, ·), F⟩ + Σ_j β_j r_ood[j]` with the uniform cells `r_ood[j]` of `E` of the pad of the next
message (`Prover.codeSwitch`).

* `dot_ofFn`: `dot l (ofFn f)` is the sum `Σ_i l_i f_i`.
* `switchOod_evalDistEq`: with some `β_j ≠ 0` and a uniform `r_ood`, the answer of a code switch is
  uniform for every folded lane.

The honest prover draws its randomness with the coins of the model (`Prover.uniformWord`,
`Prover.draws`, `Prover.uniformElement`). Read as VCVio computations (`Coins.toProbComp`), they are
the uniform draws that the statements of zero knowledge use.

* `uniformWord_evalDistEq`: a word is a uniform element of `K`.
* `draws_evalDistEq`: `count` draws of a uniform element are the list of a uniform function on
  `Fin count`.
* `uniformElement_evalDistEq`: an element of three uniform words is a uniform element of `E`.
* `queryCoins`: the number of challenges of the queries of a level.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanPcs LeanPcs.Prover OracleComp

@[expose] public section

/-! ## The padded answers -/

/-- `dot l (ofFn f)` is the sum `Σ_i l_i f_i` when `l` has the length of `f`. -/
theorem dot_ofFn {n : ℕ} (l : List E) (hl : l.length = n) (f : Fin n → E) :
    dot l (List.ofFn f) = ∑ i : Fin n, l.getD i 0 * f i := by
  subst hl
  rw [dot, ← List.sum_eq_foldl]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) ↦ (a :: l).getD i 0 * f i)).symm

/-- `r_ood ↦ Σ_q β_q r_ood[q]` is onto `E` if some `β_q` is not zero. -/
private theorem dot_ofFn_surjective {betas : List E} (hbetas : ∃ β ∈ betas, β ≠ 0) :
    Function.Surjective fun pad : Fin betas.length → E ↦ dot betas (List.ofFn pad) := by
  obtain ⟨β, hβ, hβ0⟩ := hbetas
  obtain ⟨q, rfl⟩ := List.get_of_mem hβ
  intro e
  refine ⟨Pi.single q (e / betas.get q), ?_⟩
  simp only [dot_ofFn _ rfl]
  rw [Finset.sum_eq_single q (fun b _ hb ↦ by simp [hb]) (by simp)]
  simpa using mul_div_cancel₀ e hβ0

/-- **The padded answer of a code switch** ([CFW26] Lemma 9.4). If some pad weight `β_q` is not
zero, then for every folded lane `o` the answer `⟨eq(z, ·), o⟩ + Σ_q β_q r_ood[q]` with a uniform
pad `r_ood` is uniform in `E`. -/
theorem switchOod_evalDistEq (eqZ lane : List E) {betas : List E} (hbetas : ∃ β ∈ betas, β ≠ 0) :
    (fun pad : Fin betas.length → E ↦ dot eqZ lane + dot betas (List.ofFn pad)) <$>
      ($ᵗ (Fin betas.length → E)) =ᵈ ($ᵗ E) := by
  let φ : (Fin betas.length → E) →+ E :=
    { toFun := fun pad ↦ dot betas (List.ofFn pad)
      map_zero' := by simp [dot_ofFn _ rfl]
      map_add' := fun a c ↦ by simp [dot_ofFn _ rfl, mul_add, Finset.sum_add_distrib] }
  exact map_uniformSample_evalDistEq_of_affine φ (dot_ofFn_surjective hbetas) _

/-! ## The coins -/

/-- **A word is uniform in `K`**: a coin of `2^64` values read as the bits of a word. -/
theorem uniformWord_evalDistEq : Rpm.Coins.toProbComp uniformWord =ᵈ ($ᵗ K) := by
  have hbij : Function.Bijective fun i : Fin (2 ^ 64) ↦ K.ofBits i.val := by
    refine ⟨fun i j h ↦ Fin.ext ?_, fun a ↦ ⟨a.lane.toFin, by simp [K.ofBits]⟩⟩
    have h := congrArg (fun a : K ↦ a.lane.toNat) h
    simpa [K.ofBits, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h
  have hcoin : ($[0..2 ^ 64 - 1] : ProbComp (Fin (2 ^ 64 - 1 + 1))) =ᵈ ($ᵗ (Fin (2 ^ 64))) :=
    EvalDistEq.of_evalDist_eq
      ((ProbComp.evalDist_uniformFin _).trans SampleableType.evalDist_uniformSample.symm)
  change Rpm.Coins.toProbComp ((fun i ↦ K.ofBits i.val) <$> Rpm.coin (2 ^ 64 - 1)) =ᵈ _
  rw [Rpm.Coins.toProbComp_map, Rpm.toProbComp_coin]
  exact (hcoin.map _).trans (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij)

/-- **`count` draws are a uniform function**: if one draw is uniform in `α`, then `count` draws
are `List.ofFn` of a uniform function `Fin count → α`. -/
theorem draws_evalDistEq {α : Type} [SampleableType α] (draw : Rpm.Coins α)
    (hdraw : Rpm.Coins.toProbComp draw =ᵈ ($ᵗ α)) :
    ∀ count, Rpm.Coins.toProbComp (draws count draw) =ᵈ List.ofFn <$> ($ᵗ (Fin count → α))
  | 0 => by
    have h : ∀ f : Fin 0 → α, List.ofFn f = [] := fun _ ↦ List.ofFn_zero
    rw [show (List.ofFn : (Fin 0 → α) → List α) = fun _ ↦ [] from funext h]
    exact (EvalDistEq.map_const ($ᵗ (Fin 0 → α)) ([] : List α)).symm
  | count + 1 => by
    have hcons := (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (Fin.consEquiv fun _ : Fin (count + 1) ↦ α).bijective).map List.ofFn
    rw [Functor.map_map] at hcons
    refine EvalDistEq.trans ?_ hcons
    rw [SampleableType.uniformSample_prod_eq_bind]
    have hstep : Rpm.Coins.toProbComp (draws (count + 1) draw) =
        Rpm.Coins.toProbComp draw >>= fun a ↦
          (a :: ·) <$> Rpm.Coins.toProbComp (draws count draw) := by
      simp only [draws, List.replicate_succ, List.mapM_cons, id, Rpm.Coins.toProbComp]
      simp only [Rpm.Free.bind_def, Rpm.Free.interp_bind, map_eq_bind_pure_comp]
      rfl
    rw [hstep]
    simp only [map_bind]
    refine hdraw.bind fun a ↦ ?_
    have h := (draws_evalDistEq draw hdraw count).map (a :: ·)
    rw [Functor.map_map] at h
    simp only [map_pure, bind_pure_comp]
    convert h using 2
    funext f
    simp [Fin.consEquiv, List.ofFn_succ]


/-- **An element of three uniform words is uniform in `E`.** -/
theorem uniformElement_evalDistEq : Rpm.Coins.toProbComp uniformElement =ᵈ ($ᵗ E) := by
  have hdraws : uniformElement = (fun l : List K ↦
      E.ofLimbs (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) <$> draws 3 uniformWord := rfl
  rw [hdraws, Rpm.Coins.toProbComp_map]
  refine ((draws_evalDistEq _ uniformWord_evalDistEq 3).map _).trans ?_
  rw [Functor.map_map]
  convert SampleableType.map_uniformSample_evalDistEq_of_bijective ofLimbs_bijective using 2
  funext w
  simp

/-! ## The count of query challenges -/

/-- The number of challenges that `sampleQueriesAux d fuel rem` reads. -/
def queryCoins (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, rem => if rem = 0 then 0 else queryCoins d fuel (rem - min (192 / d) rem) + 1

end

end LeanPcs.Zk
