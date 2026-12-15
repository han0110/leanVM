/-
  LeanPcs.Zk.Hvzk.Last

  Honest-verifier zero knowledge of the last level of the opening with the base case: the joint law
  of the mask messages, the mask value, the answer and the opened rows with the mask lane.
-/

module

public import LeanPcs.Zk.Hvzk.Honest
public import LeanPcs.Zk.Hvzk.Level0
import LeanVM.Protocol.Verifier.EqKernel
public import Spec.Schemes.LeanPcsVerifier
public import LeanPcs.ToVCVio.Uniform

/-!
# The base case and the last level

[CFW26] Construction 7.2 and Lemma 7.3 with `R = M = E`. The last oracle holds the lanes and the
mask lane `g`, uniform in `E^(dim_L)`. The prover sends `μ* = ⟨w̄, g⟩` (`Prover.baseCase`),
receives `γ*` and sends `answer = g + γ* F`, `F = [f̄ | r̄ | s̄ | v̄]` the folded lane. The verifier
checks `⟨w̄, answer⟩ = μ* + γ* τ` by a sumcheck on the main cells, and completes each opened row by
`g(x) = P_answer(x) + γ* F(x)`, so the proof carries the rows of the lanes only.

* `baseAnswer_evalDistEq`: `answer` is uniform for every `F` and `γ*`.
* `dot_baseAnswer`: `⟨w̄, answer⟩ = ⟨w̄, g⟩ + γ* ⟨w̄, F⟩`, so `μ* = ⟨w̄, answer⟩ - γ* τ` with the
  honest claim `τ = ⟨w̄, F⟩`.

[CFW26] Lemma 6.5 and Lemma 7.3 at fixed challenges. The last level has no code switch. The view
holds the mask messages, `μ*`, `answer` and the rows of the lanes at the queried leaves, the view on
the wire. The sumcheck on the main cells and the completed leaves are functions of the view and the
challenges. The simulator reads the claim of the level, so that it can set `μ*` from a uniform
`answer` and the target of the rounds.

* `laneSum`, `roundClaim_laneRounds`: the claim `Σ_u ⟨W_u, M_u⟩` of lanes, and the completeness of
  the rounds. From it, the claim after the rounds is `⟨w̄, F⟩`.
* `foldAll_getD`, `laneValue_foldAll`: the folded lane is `Σ_u eq(γ, u) m_u`, and its value at a
  leaf is the fold of the row `Σ_u eq(γ, u) P_u(x)`.
* `lastView`, `lastSimulator`, `lastView_evalDistEq`: the view of the last level, its simulator
  and their law. The simulator reads the weights, the claim and the challenges only.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanPcs LeanPcs.Prover
  OracleComp Finset

@[expose] public section

/-! ## The base case -/

/-- **The answer of the base case is uniform** ([CFW26] Lemma 7.3). For every folded lane
`(f̄, r̄, s̄, v̄)` and every `γ*`, `(f*, r*, s*, v*) = g + γ* (f̄, r̄, s̄, v̄)` with a uniform mask
lane `g` is uniform in `E^(dim_L)`. -/
theorem baseAnswer_evalDistEq {D : ℕ} (lane : Fin D → E) (combination : E) :
    (fun baseCaseMask : Fin D → E ↦ baseCaseMask + combination • lane) <$> ($ᵗ (Fin D → E)) =ᵈ
      ($ᵗ (Fin D → E)) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (AddGroup.addRight_bijective _)

/-- The answer of the base case, `(f*, r*, s*, v*) = g + γ* (f̄, r̄, s̄, v̄)`, as the prover sends
it. -/
def baseAnswer (combination : E) (baseCaseMask lane : List E) : List E :=
  List.zipWith (fun s m ↦ s + combination * m) baseCaseMask lane

/-- **The mask value is fixed by the answer** ([CFW26] Lemma 7.3). For a mask lane and a folded
lane of one length, `⟨w, (f*, r*, s*, v*)⟩ = ⟨w, g⟩ + γ* ⟨w, (f̄, r̄, s̄, v̄)⟩`. -/
theorem dot_baseAnswer (weight : List E) (combination : E) {baseCaseMask lane : List E}
    (hlen : baseCaseMask.length = lane.length) :
    dot weight (baseAnswer combination baseCaseMask lane) =
      dot weight baseCaseMask + combination * dot weight lane := by
  simp only [dot_eq_sum, baseAnswer]
  induction weight generalizing baseCaseMask lane with
  | nil => simp
  | cons w weight ih =>
    cases baseCaseMask with
    | nil => cases lane <;> simp_all
    | cons s baseCaseMask =>
      cases lane with
      | nil => simp at hlen
      | cons m lane =>
        simp only [List.zipWith_cons_cons, List.sum_cons, ih (by simpa using hlen)]
        ring

/-! ## The rounds are complete -/

/-- The claim `Σ_u ⟨W_u, M_u⟩` of the lanes `M` with the weights `W`. -/
def laneSum (W M : List (List E)) : E :=
  ∑ u ∈ range M.length, dot (W.getD u []) (M.getD u [])

private theorem foldLanePairs_getD_getD (r : E) {lanes : List (List E)} {p : ℕ}
    (h : ∀ lane ∈ lanes, lane.length = p) {u c : ℕ} (hu : 2 * u + 1 < lanes.length) (hc : c < p) :
    ((foldLanePairs r lanes).getD u []).getD c 0 =
      (lanes.getD (2 * u) []).getD c 0 * (1 + r) + (lanes.getD (2 * u + 1) []).getD c 0 * r := by
  have hlane : (foldLanePairs r lanes).getD u [] = List.zipWith (fun a b ↦ a * (1 + r) + b * r)
      (lanes.getD (2 * u) []) (lanes.getD (2 * u + 1) []) := by
    simp [foldLanePairs, show u < lanes.length / 2 by omega]
  rw [hlane, getD_zipWith _ (by rw [length_getD_of_forall h (by omega)]; exact hc)
    (by rw [length_getD_of_forall h hu]; exact hc)]

/-- **One round is complete**: the fold of the claim at `r` by the pair of the round is the claim
of the folded lanes, in characteristic two. -/
private theorem laneSum_foldLanePairs (r : E) (k : ℕ) {W M : List (List E)} {p : ℕ}
    (hW : ∀ lane ∈ W, lane.length = p) (hM : ∀ lane ∈ M, lane.length = p)
    (hWc : W.length = 2 ^ (k + 1)) (hMc : M.length = 2 ^ (k + 1)) :
    laneSum (foldLanePairs r W) (foldLanePairs r M) =
      (laneRound W M).1 + (laneSum W M + (laneRound W M).2) * r + (laneRound W M).2 * r ^ 2 := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [hpow, Nat.mul_div_cancel_left _ two_pos]
  have hlen : ∀ {lanes : List (List E)}, (∀ lane ∈ lanes, lane.length = p) → ∀ u < lanes.length,
      (lanes.getD u []).length = p := fun h u hu ↦ length_getD_of_forall h hu
  have hz : ∀ {lanes : List (List E)}, (∀ lane ∈ lanes, lane.length = p) → lanes.length = 2 ^ (k +
    1) →
      ∀ u < 2 ^ k, (List.zipWith (· + ·) (lanes.getD (2 * u) []) (lanes.getD (2 * u + 1) [])).length
        =
        p := fun h hc u hu ↦ by
    rw [List.length_zipWith, hlen h _ (by omega), hlen h _ (by omega), min_self]
  have hfold : ∀ {lanes : List (List E)}, (∀ lane ∈ lanes, lane.length = p) →
      lanes.length = 2 ^ (k + 1) → (foldLanePairs r lanes).length = 2 ^ k := fun h hc ↦ by
    simp [foldLanePairs, hc, hdiv]
  simp only [laneSum, laneRound, hfold hM hMc, hMc, hdiv]
  rw [sum_range_two_pow_succ]
  simp only [add_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  have h0 : 2 * u + 1 < 2 ^ (k + 1) := by omega
  rw [dot_eq_sum_range (p := p) (length_getD_of_forall (foldLanePairs_length r hW) (by
      rw [hfold hW hWc]; exact hu)) (length_getD_of_forall (foldLanePairs_length r hM) (by
      rw [hfold hM hMc]; exact hu)),
    dot_eq_sum_range (hlen hW _ (by omega)) (hlen hM _ (by omega)),
    dot_eq_sum_range (hlen hW _ (by omega)) (hlen hM _ (by omega)),
    dot_eq_sum_range (hz hW hWc u hu) (hz hM hMc u hu)]
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun c hc ↦ ?_
  have hc := mem_range.1 hc
  rw [foldLanePairs_getD_getD r hW (by omega) hc, foldLanePairs_getD_getD r hM (by omega) hc,
    getD_zipWith _ (by rw [hlen hW _ (by omega)]; exact hc)
      (by rw [hlen hW _ (by rw [hWc]; exact h0)]; exact hc),
    getD_zipWith _ (by rw [hlen hM _ (by omega)]; exact hc)
      (by rw [hlen hM _ (by rw [hMc]; exact h0)]; exact hc)]
  linear_combination (-(r * (W.getD (2 * u + 1) []).getD c 0 * (M.getD (2 * u + 1) []).getD c 0))
    * CharTwo.two_eq_zero (R := E)

/-- **The rounds are complete** (the sumcheck): on `2^|γ|` lanes of one length, the claim after the
rounds from the claim of the lanes is the product of the folded weight and the folded lane. -/
theorem roundClaim_laneRounds (γ : List E) {W M : List (List E)} {p : ℕ}
    (hW : ∀ lane ∈ W, lane.length = p) (hM : ∀ lane ∈ M, lane.length = p)
    (hWc : W.length = 2 ^ γ.length) (hMc : M.length = 2 ^ γ.length) :
    roundClaim (laneSum W M) (laneRounds γ W M) γ =
      dot ((foldAll γ W).getD 0 []) ((foldAll γ M).getD 0 []) := by
  induction γ generalizing W M with
  | nil =>
    simp only [List.length_nil, pow_zero] at hMc
    simp [laneSum, hMc, roundClaim, laneRounds, foldAll]
  | cons a γ ih =>
    rw [laneRounds, roundClaim, ← laneSum_foldLanePairs a γ.length hW hM hWc hMc]
    exact ih (foldLanePairs_length a hW) (foldLanePairs_length a hM)
      (by simp [foldLanePairs, hWc, pow_succ]) (by simp [foldLanePairs, hMc, pow_succ])

/-! ## The fold of the lanes -/

/-- After the rounds at `γ` the lanes keep their length. -/
theorem foldAll_length (γ : List E) {lanes : List (List E)} {p : ℕ}
    (h : ∀ lane ∈ lanes, lane.length = p) : ∀ lane ∈ foldAll γ lanes, lane.length = p := by
  induction γ generalizing lanes with
  | nil => exact h
  | cons a γ ih => exact ih (foldLanePairs_length a h)

/-- **The folded lane** is `Σ_u eq(γ, u) m_u`, cell by cell. -/
theorem foldAll_getD (γ : List E) {lanes : List (List E)} {p : ℕ}
    (h : ∀ lane ∈ lanes, lane.length = p) (hc : lanes.length = 2 ^ γ.length) {c : ℕ} (hcp : c < p) :
    ((foldAll γ lanes).getD 0 []).getD c 0 =
      ∑ u ∈ range (2 ^ γ.length), (eqKernel γ).getD u 0 * (lanes.getD u []).getD c 0 := by
  induction γ generalizing lanes with
  | nil => simp [foldAll, eqKernel]
  | cons a γ ih =>
    have hc' : lanes.length = 2 ^ (γ.length + 1) := by rw [hc, List.length_cons]
    rw [List.length_cons, sum_range_two_pow_succ]
    refine (ih (foldLanePairs_length a h) (by simp [foldLanePairs, hc', pow_succ])).trans
      (sum_congr rfl fun u hu ↦ ?_)
    have hu := mem_range.1 hu
    obtain ⟨h0, h1⟩ := eqKernel_cons_getD a γ hu
    rw [foldLanePairs_getD_getD a h (by rw [hc', pow_succ]; omega) hcp, h0, h1]
    ring

/-- **The value of the folded lane** at a point is the fold of the row,
`P_(f̄, r̄, s̄, v̄)(x) = Σ_u eq(γ, u) P_u(x)`. -/
theorem laneValue_foldAll (level : Level) (γ : List E)
    {lanes : List (List E)} {p : ℕ} (h : ∀ lane ∈ lanes, lane.length = p)
    (hc : lanes.length = 2 ^ γ.length) (x : ℕ) :
    laneValue level ((foldAll γ lanes).getD 0 []) x = ∑ u ∈ range (2 ^ γ.length),
      (eqKernel γ).getD u 0 * laneValue level (lanes.getD u []) x := by
  have hlen : ((foldAll γ lanes).getD 0 []).length = p :=
    length_getD_of_forall (foldAll_length γ h) (by
      rw [length_foldAll γ hc]; exact Nat.one_pos)
  rw [laneValue, hlen, sum_congr rfl fun c hc' ↦ by
    rw [foldAll_getD γ h hc (mem_range.1 hc'), sum_mul], sum_comm]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [laneValue, length_getD_of_forall h (by rw [hc]; exact mem_range.1 hu), mul_sum]
  exact sum_congr rfl fun c _ ↦ by ring

/-! ## The view of the last level -/

variable (level : Level)

/-- The type of the view of the last level: the mask sum and the round messages, the mask value
`μ*`, the answer and the opened rows of the lanes. -/
abbrev LastView (γ : List E) (queries : List ℕ) : Type :=
  (E × (Fin γ.length → E × E)) × E × (Fin level.laneLen → E) ×
    (Fin queries.length → Fin (2 ^ level.fold) → E)

/-- **The view of the last level** at the challenges `γ`, the combination `γ*` and the leaves in
sample order. The mask sum, the round messages and the rows are those of `levelView`. Then
`μ* = ⟨w̄, g⟩` and `answer = g + γ* F`. The randomness is the masks, the seeds and the mask lane
`g`. -/
def lastView (data weights : List (List E)) (γ : List E) (combination : E) (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin level.laneLen → E)) : LastView level γ queries :=
  let view := levelView level data weights γ [] [] queries (r.1, r.2.1, Fin.elim0)
  let lane := (foldAll γ (levelLanes level data r.1 r.2.1)).getD 0 []
  (view.1, dot ((foldAll γ (levelWeights level weights)).getD 0 []) (List.ofFn r.2.2),
    fun e ↦ r.2.2 e + combination * lane.getD e 0, view.2.2)

/-- **The messages of the last level from its answer**: the mask value
`μ* = ⟨w̄, answer⟩ - γ* τ`, with `τ` the claim after the rounds from `μ~ + claim`. -/
def lastMessages (weights : List (List E)) (γ : List E) (claim combination : E)
    (queries : List ℕ) (transcript : E × (Fin γ.length → E × E))
    (rows : Fin queries.length → Fin (2 ^ level.fold) → E)
    (answer : Fin level.laneLen → E) : LastView level γ queries :=
  (transcript, dot ((foldAll γ (levelWeights level weights)).getD 0 []) (List.ofFn answer) -
      combination * roundClaim (transcript.1 + claim) (List.ofFn transcript.2) γ,
    answer, rows)

/-- **The simulator of the last level** ([CFW26] Lemma 7.3): a uniform mask sum and round
messages, uniform values of each lane at the distinct leaves, copied in sample order, and a
uniform answer, from which `lastMessages` derives `μ*`. It reads the weights, the claim of the
level and the challenges. -/
def lastSimulator (weights : List (List E)) (γ : List E) (claim combination : E)
    (queries : List ℕ) : ProbComp (LastView level γ queries) :=
  do
  let transcript ← $ᵗ (E × (Fin γ.length → E × E))
  let values ← $ᵗ (Fin (2 ^ level.fold) → Fin queries.dedup.length → E)
  let answer ← $ᵗ (Fin level.laneLen → E)
  return lastMessages level weights γ claim combination queries transcript
    (fun q u ↦ values u (dedupIndex queries q)) answer

/-! ## The proof -/

variable {level}

/-- Each lane of a level has `dim_i` cells. -/
theorem length_mem_levelLanes (hmask : level.maskLen = 2) {data : List (List E)}
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) {γ : List E}
    (σ : Fin (γ.length + 1) → Fin 2 → E) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E) :
    ∀ lane ∈ levelLanes level data σ seeds, lane.length = level.laneLen := by
  have hS : ∀ lane ∈ List.ofFn fun u ↦ List.ofFn (seeds u), lane.length = level.seedLen := by
    simp
  exact length_mem_packLanes level hdataLen hS
    fun lane h ↦ (length_mem_maskLanes σ lane h).trans hmask.symm

/-- **The claim of packed lanes** with the weights `levelWeights` is the mask sum plus the claim
of the data cells, the seeds having the weight `0`. The masks have `2 h` cells, `h ≤ 3`. -/
theorem laneSum_packLanes {half : ℕ} (hmask : level.maskLen = 2 * half) (hhalf : half ≤ 3)
    {data weights S M : List (List E)} (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hS : S.length = 2 ^ level.fold) (hSLen : ∀ lane ∈ S, lane.length = level.seedLen)
    (hM : M.length = 2 ^ level.fold) (hMLen : ∀ lane ∈ M, lane.length = level.maskLen) :
    laneSum (levelWeights level weights) (packLanes level data S M) =
      (∑ u ∈ range (2 ^ level.fold), dot ((maskWeights level.maskLen 0 level.fold).getD u [])
        (M.getD u [])) + laneSum weights data := by
  have hMW : (maskWeights level.maskLen 0 level.fold).length = 2 ^ level.fold := by
    simp [maskWeights]
  have hlen : (packLanes level data S M).length = 2 ^ level.fold := by
    simp [packLanes, hdata, hS, hM]
  simp only [laneSum, hlen, hdata, ← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  have hWt : ((weights.getD u []).take (2 ^ level.mainVars)).length = 2 ^ level.mainVars := by
    rw [List.length_take, length_getD_of_forall hweightsLen (by omega)]
    omega
  have hDt : ((data.getD u []).take (2 ^ level.mainVars)).length = 2 ^ level.mainVars := by
    rw [List.length_take, length_getD_of_forall hdataLen (by omega)]
    omega
  have hSt : (S.getD u []).length = level.seedLen := length_getD_of_forall hSLen (by omega)
  have hMt : ((maskWeights level.maskLen 0 level.fold).getD u []).length =
      (M.getD u []).length := by
    rw [maskWeights_getD _ _ hu, length_maskWeight_two_mul, length_getD_of_forall hMLen (by omega),
      hmask]
    simp [generators, hhalf]
  have hsplit : dot (weights.getD u []) (data.getD u []) =
      dot ((weights.getD u []).take (2 ^ level.mainVars))
          ((data.getD u []).take (2 ^ level.mainVars)) +
        dot ((weights.getD u []).drop (2 ^ level.mainVars))
          ((data.getD u []).drop (2 ^ level.mainVars)) := by
    conv_lhs => rw [← List.take_append_drop (2 ^ level.mainVars) (weights.getD u []),
      ← List.take_append_drop (2 ^ level.mainVars) (data.getD u [])]
    exact dot_append_append _ _ (by rw [hWt, hDt])
  rw [levelWeights, getD_packLanes level (by simp [hweights]) (by rw [hMW, hweights]),
    getD_packLanes level (by rw [hS, hdata]) (by rw [hM, hdata]),
    show (List.replicate (2 ^ level.fold) (List.replicate level.seedLen (0 : E))).getD u [] =
      List.replicate level.seedLen 0 from by simp [List.getD_eq_getElem?_getD, hu],
    dot_append_append _ _ (by
      simp only [List.length_append, List.length_replicate, hWt, hDt, hSt, hMt]),
    dot_append_append _ _ (by simp only [List.length_append, List.length_replicate, hWt, hDt, hSt]),
    dot_append_append _ _ (by rw [hWt, hDt]), dot_replicate_zero, add_zero, hsplit]
  ring

/-- **The claim of the lanes of a level** is the mask sum plus the claim of the data cells, the
seeds having the weight `0`. -/
theorem laneSum_levelLanes (hmask : level.maskLen = 2) {data weights : List (List E)}
    {γ : List E} (hγ : γ.length = level.fold) (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen)
    (σ : Fin (γ.length + 1) → Fin 2 → E) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E) :
    laneSum (levelWeights level weights) (levelLanes level data σ seeds) =
      (∑ u ∈ range (2 ^ level.fold), dot ((maskWeights level.maskLen 0 level.fold).getD u [])
        ((maskLanes γ.length (maskLists σ)).getD u [])) + laneSum weights data :=
  laneSum_packLanes (half := 1) hmask (by decide) hdata hdataLen hweights hweightsLen (by simp)
    (by simp) (by rw [length_maskLanes, hγ]) fun lane h ↦
      (length_mem_maskLanes σ lane h).trans hmask.symm

/-- The lanes' rounds read back as a function of `Fin γ.length`. -/
theorem ofFn_getD_laneRounds (γ : List E) (W M : List (List E)) :
    List.ofFn (fun j : Fin γ.length ↦ (laneRounds γ W M).getD j 0) = laneRounds γ W M :=
  List.ext_getElem (by simp [length_laneRounds]) fun i h1 h2 ↦ by
    simp [List.getElem?_eq_getElem h2]

/-- The answer as the list `g + γ* F`. -/
private theorem ofFn_baseAnswer {D : ℕ} (baseCaseMask : Fin D → E) (combination : E) {lane : List E}
    (hlane : lane.length = D) :
    List.ofFn (fun e : Fin D ↦ baseCaseMask e + combination * lane.getD e 0) =
      baseAnswer combination (List.ofFn baseCaseMask) lane :=
  List.ext_getElem (by simp [baseAnswer, hlane]) fun i h1 h2 ↦ by
    have hi : i < lane.length := by simp at h1; omega
    simp [baseAnswer, List.getElem?_eq_getElem hi]

/-- Each weight lane of a level has `dim_i` cells. -/
theorem length_mem_levelWeights (hmask : level.maskLen = 2 ∨ level.maskLen = 6)
    {weights : List (List E)}
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) :
    ∀ lane ∈ levelWeights level weights, lane.length = level.laneLen := by
  have hMW : ∀ lane ∈ maskWeights level.maskLen 0 level.fold, lane.length = level.maskLen := by
    intro lane hlane
    simp only [maskWeights, List.mem_map, List.mem_range] at hlane
    obtain ⟨u, -, rfl⟩ := hlane
    rcases hmask with h | h <;> simp [maskWeight, h, generators]
  exact length_mem_packLanes level hweightsLen
    (fun lane h ↦ by rw [List.eq_of_mem_replicate h, List.length_replicate]) hMW

/-- **The claim after the rounds of a level** is `⟨w̄, F⟩`, if the data cells satisfy the claim
`Σ_u ⟨w_u, data_u⟩ = claim` (the rounds are complete). -/
theorem roundClaim_levelView (hmask : level.maskLen = 2) {data weights : List (List E)}
    {γ : List E} (hγ : γ.length = level.fold) (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) {claim : E}
    (hclaim : laneSum weights data = claim) (eqZ betas : List E) (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin betas.length → E)) :
    roundClaim ((levelView level data weights γ eqZ betas queries r).1.1 + claim)
        (List.ofFn (levelView level data weights γ eqZ betas queries r).1.2) γ =
      dot ((foldAll γ (levelWeights level weights)).getD 0 [])
        ((foldAll γ (levelLanes level data r.1 r.2.1)).getD 0 []) := by
  rw [← roundClaim_laneRounds γ (length_mem_levelWeights (.inl hmask) hweightsLen)
    (length_mem_levelLanes hmask hdataLen r.1 r.2.1) (by simp [levelWeights, packLanes,
      maskWeights, hweights, hγ]) (by simp [levelLanes, packLanes, hdata, length_maskLanes, hγ]),
    laneSum_levelLanes hmask hγ hdata hdataLen hweights hweightsLen, hclaim]
  simp only [levelView, ofFn_getD_laneRounds]

/-- **The fold of an opened row** is the value of the folded lane at its leaf. -/
theorem dot_eqKernel_levelView (hmask : level.maskLen = 2) {data : List (List E)}
    {γ : List E} (hγ : γ.length = level.fold) (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (weights : List (List E)) (eqZ betas : List E) (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin betas.length → E)) (q : Fin queries.length) :
    dot (eqKernel γ)
        (List.ofFn ((levelView level data weights γ eqZ betas queries r).2.2 q))
      = laneValue level ((foldAll γ (levelLanes level data r.1 r.2.1)).getD 0 [])
        queries[q] := by
  rw [laneValue_foldAll level γ (length_mem_levelLanes hmask hdataLen r.1 r.2.1)
    (by simp [levelLanes, packLanes, hdata, length_maskLanes, hγ]),
    dot_eq_sum_range (p := 2 ^ γ.length)
    (eqKernel_length γ) (by rw [List.length_ofFn, hγ])]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu : u < 2 ^ level.fold := hγ ▸ mem_range.1 hu
  rw [List.getD_eq_getElem (List.ofFn _) _ (by simpa using hu), List.getElem_ofFn]
  rfl

/-- **The last level is zero knowledge** ([CFW26] Lemma 6.5 and Lemma 7.3 at fixed challenges).
For all data cells and weights of the lanes with the claim `Σ_u ⟨w_u, data_u⟩ = claim`, all
challenges `γ`, `γ*` and leaves in sample order with at most `t + 1` distinct leaves of the
domain, the mask sum, the round messages, `μ*`, the answer and the opened rows of uniform masks,
seeds and mask lane have the law of `lastSimulator`. -/
theorem lastView_evalDistEq
    (hmask : level.maskLen = 2) (hm : level.logDomain < 64)
    (hdim : level.laneLen < 2 ^ level.logDomain) {data weights : List (List E)}
    {γ : List E} (hγ : γ.length = level.fold) (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) {claim : E}
    (hclaim : laneSum weights data = claim) (combination : E) {queries : List ℕ}
    (hqueries : ∀ p ∈ queries, p < 2 ^ level.logDomain)
    (hcount : queries.dedup.length ≤ level.seedLen) :
    lastView level data weights γ combination queries <$> ($ᵗ _) =ᵈ
      lastSimulator level weights γ claim combination queries := by
  let D : E × (Fin γ.length → E × E) := ((0 : E), fun j ↦ (laneRounds γ weights data).getD j 0)
  let tr : (Fin (γ.length + 1) → Fin 2 → E) → E × (Fin γ.length → E × E) := fun σ ↦
    D + maskMessages level.maskLen γ (maskLanes γ.length (maskLists σ))
  let Q : (Fin (γ.length + 1) → Fin 2 → E) → Fin (2 ^ level.fold) →
      Fin queries.dedup.length → E := fun σ u b ↦
    laneValue level ((packLanes level data (List.replicate (2 ^ level.fold)
      (List.replicate level.seedLen 0)) (maskLanes γ.length (maskLists σ))).getD u [])
      (dedupPoints queries b)
  let copy : (Fin (2 ^ level.fold) → Fin queries.dedup.length → E) →
      Fin queries.length → Fin (2 ^ level.fold) → E := fun values q u ↦
    values u (dedupIndex queries q)
  let col : (Fin (γ.length + 1) → Fin 2 → E) → (Fin (2 ^ level.fold) → Fin level.seedLen → E) →
      Fin queries.length → Fin (2 ^ level.fold) → E := fun σ seeds ↦
    copy fun u ↦ Q σ u + seedPart level (dedupPoints queries) (seeds u)
  let lane : (Fin (γ.length + 1) → Fin 2 → E) → (Fin (2 ^ level.fold) → Fin level.seedLen → E) →
      List E := fun σ seeds ↦ (foldAll γ (levelLanes level data σ seeds)).getD 0 []
  let ans : (Fin (γ.length + 1) → Fin 2 → E) → (Fin (2 ^ level.fold) → Fin level.seedLen → E) →
      (Fin level.laneLen → E) → Fin level.laneLen → E := fun σ seeds baseCaseMask e ↦
    baseCaseMask e + combination * (lane σ seeds).getD e 0
  have hlanes := fun (σ : Fin (γ.length + 1) → Fin 2 → E) seeds ↦
    length_mem_levelLanes hmask hdataLen σ seeds
  have hcount' : ∀ (σ : Fin (γ.length + 1) → Fin 2 → E) seeds,
      (levelLanes level data σ seeds).length = 2 ^ γ.length :=
    fun σ seeds ↦ by simp [levelLanes, packLanes, hdata, length_maskLanes, hγ]
  have hlaneLen : ∀ (σ : Fin (γ.length + 1) → Fin 2 → E) seeds,
      (lane σ seeds).length = level.laneLen := fun σ seeds ↦
    length_getD_of_forall (foldAll_length γ (hlanes σ seeds)) (by
      rw [length_foldAll γ (hcount' σ seeds)]; exact Nat.one_pos)
  have hview : lastView level data weights γ combination queries = fun r ↦
      lastMessages level weights γ claim combination queries (tr r.1) (col r.1 r.2.1)
        (ans r.1 r.2.1 r.2.2) := by
    funext r
    have ht := levelView_transcript hmask hγ hdata hdataLen hweights
      hweightsLen [] [] queries (r.1, r.2.1, Fin.elim0)
    have hc : ∀ q u, (levelView level data weights γ [] [] queries
        (r.1, r.2.1, Fin.elim0)).2.2 q u = col r.1 r.2.1 q u := fun q u ↦ by
      rw [levelView_row hγ hdata hdataLen [] [] queries _ q u]
      simp only [col, copy, Q, Pi.add_apply, dedupPoints, dedup_getElem_dedupIndex]
    have htarget : roundClaim ((tr r.1).1 + claim) (List.ofFn (tr r.1).2) γ =
        dot ((foldAll γ (levelWeights level weights)).getD 0 []) (lane r.1 r.2.1) := by
      rw [show tr r.1 = _ from ht.symm]
      exact roundClaim_levelView hmask hγ hdata hdataLen hweights hweightsLen hclaim [] []
        queries (r.1, r.2.1, Fin.elim0)
    refine Prod.ext ht (Prod.ext ?_ (Prod.ext rfl (funext fun q ↦ funext (hc q))))
    simp only [lastView, lastMessages, ans]
    rw [htarget, ofFn_baseAnswer _ _ (hlaneLen r.1 r.2.1),
      dot_baseAnswer _ _ (by rw [List.length_ofFn, hlaneLen])]
    ring
  -- The masks give uniform messages ([CFW26] Lemma 6.2).
  have htr := levelTranscript_evalDistEq level hmask γ D
  -- The seeds give uniform values at the distinct leaves ([CFW26] Lemma 3.29).
  have hx : Function.Surjective (seedPart level (F := E) (dedupPoints queries)) :=
    LeanPcs.seedPart_surjective level E _ hm hdim hcount
      (fun b ↦ hqueries _ (List.mem_dedup.1 (List.getElem_mem b.isLt)))
      (dedupPoints_injective queries)
  have hcol : ∀ σ, col σ <$> ($ᵗ (Fin (2 ^ level.fold) → Fin level.seedLen → E)) =ᵈ
      copy <$> ($ᵗ (Fin (2 ^ level.fold) → Fin queries.dedup.length → E)) := fun σ ↦ by
    have h := (seedLanes_evalDistEq hx (Q σ)).map copy
    simp only [Functor.map_map] at h
    exact h
  -- The mask lane gives a uniform answer ([CFW26] Lemma 7.3).
  have hans : ∀ σ seeds, ans σ seeds <$> ($ᵗ (Fin level.laneLen → E)) =ᵈ
      ($ᵗ (Fin level.laneLen → E)) :=
    fun σ seeds ↦ baseAnswer_evalDistEq (fun e ↦ (lane σ seeds).getD e 0) combination
  have hinner : ∀ σ, (fun p : (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin level.laneLen → E) ↦ (col σ p.1, ans σ p.1 p.2)) <$> ($ᵗ _) =ᵈ
      (do let c ← copy <$> ($ᵗ (Fin (2 ^ level.fold) → Fin queries.dedup.length → E))
          let a ← $ᵗ (Fin level.laneLen → E); return (c, a)) :=
    fun σ ↦ map_prod_evalDistEq (col σ) _ (hcol σ) (ans σ) _ (hans σ)
  have houter := map_prod_evalDistEq (M := Fin (γ.length + 1) → Fin 2 → E)
    (R := (Fin (2 ^ level.fold) → Fin level.seedLen → E) × (Fin level.laneLen → E)) tr _ htr
    (fun σ p ↦ (col σ p.1, ans σ p.1 p.2)) _ hinner
  have hmap := houter.map fun t ↦
    lastMessages level weights γ claim combination queries t.1 t.2.1 t.2.2
  rw [Functor.map_map] at hmap
  rw [hview]
  refine hmap.trans ?_
  convert EvalDistEq.refl (lastSimulator level weights γ claim combination queries) using 1
  simp only [lastSimulator, map_bind, bind_assoc, map_pure, bind_map_left, pure_bind]
  rfl

end

end LeanPcs.Zk
