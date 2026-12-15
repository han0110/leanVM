/-
  LeanPcs.Zk.Hvzk.Level

  Honest-verifier zero knowledge of one level of the opening after level `0`: the joint law of the
  mask messages, the padded answer of the code switch and the opened rows.
-/

module

public import LeanPcs.Zk.Hvzk.Coins
public import LeanPcs.Zk.Hvzk.Seeds
public import LeanPcs.Zk.Masks
import LeanVM.Protocol.Whir.Complete.Tables

/-!
# One level

[CFW26] Lemma 6.5 and Lemma 9.10 at fixed challenges, in the sequential form of Theorem 4.7. The
view of a level after `0` is its mask sum and round messages, the padded answer of its code switch
and its rows at the queried leaves, in the order of the transcript (`levelView`). Its cells are
the data cells `f_u, v_u` from the message of the level before, the seeds and the mask cells of
`σ`. The randomness is `σ`, the seeds and the pad `r_ood` of the next message.

* `map_prod_evalDistEq`: a value with a law `A` and a value with the law `B` for every value of
  the first are a draw of `A` and an independent draw of `B`.
* `packLanes`: the lanes `[f | r | s | v]` of the data cells `[f | v]`, the seeds and the mask
  cells.
* `levelTranscript_eq`: the mask sum and the round messages of the lanes are the rounds of the data
  cells plus the mask messages (`maskMessages`).
* `levelLanes`, `levelWeights`, `levelView`, `levelSimulator`: the lanes and weights of a level, the
  view and its simulator. The simulator reads the level, the challenges and the queried leaves.
  It draws the values at the distinct leaves and copies them in sample order (`dedupIndex`).
* `levelView_evalDistEq`: for all data cells and weights, all challenges, pad weights not all zero
  and at most `t + 1` distinct leaves, the view has the law of the simulator.
* `levelNextClaim`: the claim of the next level, a function of the view and the challenges.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanPcs LeanPcs.Prover
  OracleComp Finset
open LeanVM.Protocol.Whir.Complete (dot_nil_right dot_cons sumE_eq)

@[expose] public section

/-! ## Composition -/

/-- **Two values in sequence** ([CFW26] Theorem 4.7): if `v m` has the law `A` and `tail m r` has
the law `B` for every `m`, then the pair is a draw of `A` and an independent draw of `B`. -/
theorem map_prod_evalDistEq {M R V B : Type} [SampleableType M] [SampleableType R] (v : M → V)
    (A : ProbComp V) (hv : v <$> ($ᵗ M) =ᵈ A) (tail : M → R → B) (T : ProbComp B)
    (ht : ∀ m, tail m <$> ($ᵗ R) =ᵈ T) :
    (fun p : M × R ↦ (v p.1, tail p.1 p.2)) <$> ($ᵗ (M × R)) =ᵈ
      (do let a ← A; let b ← T; return (a, b)) := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  have h1 : (fun p : M × R ↦ (v p.1, tail p.1 p.2)) <$>
      (do let a ← $ᵗ M; let b ← $ᵗ R; pure (a, b)) =
      ($ᵗ M) >>= fun m ↦ (fun b ↦ (v m, b)) <$> (tail m <$> ($ᵗ R)) := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  have h2 : (($ᵗ M) >>= fun m ↦ (fun b ↦ (v m, b)) <$> T) =
      (v <$> ($ᵗ M)) >>= fun a ↦ (do let b ← T; return (a, b)) := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  rw [h1]
  refine (EvalDistEq.bind_right ($ᵗ M) fun m ↦ (ht m).map (fun b ↦ (v m, b))).trans ?_
  rw [h2]
  exact hv.bind_left _

/-! ## The view -/

variable (level : Level)

/-- The masks `σ_0, ..., σ_k` of `p` cells each as the cell lists of `Prover.LaneRandomness`. -/
def maskLists {α : Type} {k p : ℕ} (σ : Fin (k + 1) → Fin p → α) : List (List α) :=
  List.ofFn fun i ↦ List.ofFn (σ i)

/-- **The lanes `[f | r | s | v]`** of the data cells `data u = [f | v]`, with the seeds
`S u` and the mask cells `M u` after the `2^μ` main cells. -/
def packLanes {α : Type} (data S M : List (List α)) : List (List α) :=
  List.zipWith (· ++ ·) (List.zipWith (· ++ ·) (List.zipWith (· ++ ·)
    (data.map (·.take (2 ^ level.mainVars))) S) M) (data.map (·.drop (2 ^ level.mainVars)))

/-- **The lanes of a level after `0`** at the challenges `γ`: the data cells `data u` with the
seeds of lane `u` and the mask cells of `σ`. -/
def levelLanes {γ : List E} (data : List (List E)) (σ : Fin (γ.length + 1) → Fin 2 → E)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E) : List (List E) :=
  packLanes level data (List.ofFn fun u ↦ List.ofFn (seeds u))
    (maskLanes γ.length (maskLists σ))

/-- **The weights of a level after `0`**: `weights u` on the data cells, `0` on the seeds and
`sl(u)` on the mask cells. -/
def levelWeights (weights : List (List E)) : List (List E) :=
  packLanes level weights (List.replicate (2 ^ level.fold) (List.replicate level.seedLen 0))
    (maskWeights level.maskLen 0 level.fold)

/-- The lanes folded at all the challenges `γ`. -/
def foldAll (γ : List E) (lanes : List (List E)) : List (List E) :=
  γ.foldl (fun lanes r ↦ foldLanePairs r lanes) lanes

/-- The index of the sample `q` among the distinct leaves. -/
def dedupIndex (queries : List ℕ) (q : Fin queries.length) : Fin queries.dedup.length :=
  ⟨queries.dedup.idxOf queries[q],
    List.idxOf_lt_length_of_mem (List.mem_dedup.2 (List.getElem_mem q.isLt))⟩

/-- The type of the view of a level: the mask sum and the round messages, the padded answer and
the opened rows. -/
abbrev LevelView (γ : List E) (queries : List ℕ) : Type :=
  (E × (Fin γ.length → E × E)) × E × (Fin queries.length → Fin (2 ^ level.fold) → E)

/-- **The view of a level after `0`** at the challenges `γ`, the out-of-domain weights `eqZ`, the
pad weights `betas` and the leaves in sample order. It is the mask sum `Σ_u ⟨sl(u), s_u⟩`, the
round messages `(c_0, c_2)`, the answer `⟨eq(z, ·), F⟩ + Σ_j β_j r_ood[j]` and the value of each
lane at each leaf. -/
def levelView (data weights : List (List E)) (γ eqZ betas : List E) (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin betas.length → E)) : LevelView level γ queries :=
  let lanes := levelLanes level data r.1 r.2.1
  ((∑ u ∈ range (2 ^ level.fold), dot ((maskWeights level.maskLen 0 level.fold).getD u [])
      ((maskLanes γ.length (maskLists r.1)).getD u []),
    fun j ↦ (laneRounds γ (levelWeights level weights) lanes).getD j 0),
    dot eqZ ((foldAll γ lanes).getD 0 []) + dot betas (List.ofFn r.2.2),
    fun q u ↦ laneValue level (lanes.getD u []) queries[q])

/-- **The simulator of a level after `0`**: a uniform mask sum and round messages, a uniform
answer and uniform values of each lane at the distinct leaves, copied in sample order. -/
def levelSimulator (γ : List E) (queries : List ℕ) : ProbComp (LevelView level γ queries) :=
  do
  let transcript ← $ᵗ (E × (Fin γ.length → E × E))
  let values ← $ᵗ (Fin (2 ^ level.fold) → Fin queries.dedup.length → E)
  let answer ← $ᵗ E
  return (transcript, answer, fun q u ↦ values u (dedupIndex queries q))

/-- **The claim of the next level** ([CFW26] Construction 9.9): the claim after the rounds from
`μ~ + ε μ`, plus `λ y`, plus `Σ_q λ^(q+2) ⟨eq(γ, ·), col(w_q)⟩`. It reads the view, the claim `μ`
and the challenges only. -/
def levelNextClaim {γ : List E} {queries : List ℕ} (claim epsilon lam : E)
    (view : LevelView level γ queries) : E :=
  roundClaim (view.1.1 + epsilon * claim) (List.ofFn view.1.2) γ + lam * view.2.1 +
    dot (powersFrom (lam * lam) lam queries.length)
      (List.ofFn fun q ↦ dot (eqKernel γ) (List.ofFn (view.2.2 q)))

/-! ## The proof -/

private theorem dot_eq_zero_of_forall {w : List E} (h : ∀ a ∈ w, a = 0) (m : List E) :
    dot w m = 0 := by
  induction w generalizing m with
  | nil => simp [dot]
  | cons a w ih =>
    cases m with
    | nil => exact dot_nil_right _
    | cons b m =>
      rw [dot_cons, h a List.mem_cons_self, ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]
      ring

private theorem zero_of_mem_getD {W : List (List E)} (h : ∀ lane ∈ W, ∀ a ∈ lane, a = 0)
    (i : ℕ) : ∀ a ∈ W.getD i [], a = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : W[i]? with
  | none => simp
  | some lane => exact h lane (List.mem_of_getElem? hi)

private theorem zero_of_mem_zipWith {l l' : List E} (h : ∀ a ∈ l, a = 0) (h' : ∀ a ∈ l', a = 0)
    {f : E → E → E} (hf : f 0 0 = 0) : ∀ a ∈ List.zipWith f l l', a = 0 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  rw [List.getElem_zipWith, h _ (List.getElem_mem _), h' _ (List.getElem_mem _), hf]

/-- **Zero weights give zero rounds.** -/
theorem laneRounds_zero (γ : List E) {W : List (List E)}
    (h : ∀ lane ∈ W, ∀ a ∈ lane, a = 0) (M : List (List E)) :
    laneRounds γ W M = List.replicate γ.length 0 := by
  induction γ generalizing W M with
  | nil => rfl
  | cons r γ ih =>
    rw [laneRounds, ih _ (foldLanePairs r M), List.length_cons, List.replicate_succ]
    · simp only [laneRound, dot_eq_zero_of_forall (zero_of_mem_getD h _),
        dot_eq_zero_of_forall (zero_of_mem_zipWith (zero_of_mem_getD h _) (zero_of_mem_getD h _)
          (f := (· + ·)) (add_zero 0)), sum_const_zero]
      rfl
    · simp only [foldLanePairs, List.mem_map, List.mem_range]
      rintro _ ⟨u, -, rfl⟩
      exact zero_of_mem_zipWith (zero_of_mem_getD h _) (zero_of_mem_getD h _) (by ring)

/-- The rounds on lanes have one round message for each challenge. -/
theorem length_laneRounds (γ : List E) (W M : List (List E)) :
    (laneRounds γ W M).length = γ.length := by
  induction γ generalizing W M with
  | nil => rfl
  | cons r γ ih => simp [laneRounds, ih]

/-- An entry of the sum of two lists of one length is the sum of the entries. -/
theorem getD_zipWith_add {l l' : List (E × E)} (h : l.length = l'.length) (j : ℕ) :
    (List.zipWith (· + ·) l l').getD j 0 = l.getD j 0 + l'.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hj : j < l.length
  · simp [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (h ▸ hj)]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hj),
      List.getElem?_eq_none (h ▸ Nat.le_of_not_lt hj : l'.length ≤ j)]

/-- Lanes of `p` cells and lanes of `q` cells side by side have `p + q` cells. -/
theorem length_of_mem_zipWith_append {A B : List (List E)} {p q : ℕ}
    (hA : ∀ lane ∈ A, lane.length = p) (hB : ∀ lane ∈ B, lane.length = q) :
    ∀ lane ∈ List.zipWith (· ++ ·) A B, lane.length = p + q := by
  intro lane hlane
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hlane
  rw [List.getElem_zipWith, List.length_append, hA _ (List.getElem_mem _),
    hB _ (List.getElem_mem _)]

private theorem getD_map_lanes {α : Type} (f : List α → List α) (hf : f [] = [])
    (lanes : List (List α))
    (u : ℕ) : (lanes.map f).getD u [] = f (lanes.getD u []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases lanes[u]? <;> simp [hf]

/-- Lane `u` of `packLanes` is the main cells of `data u`, `S u`, `M u` and the rest of `data u`. -/
theorem getD_packLanes {α : Type} {data S M : List (List α)} (hS : S.length = data.length)
    (hM : M.length = data.length) (u : ℕ) :
    (packLanes level data S M).getD u [] =
      (data.getD u []).take (2 ^ level.mainVars) ++ S.getD u [] ++ M.getD u [] ++
        (data.getD u []).drop (2 ^ level.mainVars) := by
  rw [packLanes, getD_zipWith_append (by simp [hS, hM]), getD_zipWith_append (by simp [hS, hM]),
    getD_zipWith_append (by simp [hS]), getD_map_lanes _ (List.take_nil),
    getD_map_lanes _ (List.drop_nil)]

private theorem zipWith_take_drop (n : ℕ) (lanes : List (List E)) :
    List.zipWith (· ++ ·) (lanes.map (·.take n)) (lanes.map (·.drop n)) = lanes := by
  induction lanes with
  | nil => rfl
  | cons lane lanes ih => simp [ih]

private theorem length_mem_take {lanes : List (List E)} {n p : ℕ}
    (h : ∀ lane ∈ lanes, lane.length = n + p) : ∀ lane ∈ lanes.map (·.take n), lane.length = n := by
  simp only [List.mem_map]
  rintro _ ⟨lane, hl, rfl⟩
  simp [h lane hl]

private theorem length_mem_drop {lanes : List (List E)} {n p : ℕ}
    (h : ∀ lane ∈ lanes, lane.length = n + p) : ∀ lane ∈ lanes.map (·.drop n), lane.length = p := by
  simp only [List.mem_map]
  rintro _ ⟨lane, hl, rfl⟩
  simp [h lane hl]

/-- Each lane of `packLanes` has `dim_i` cells. -/
theorem length_mem_packLanes {data S M : List (List E)}
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hS : ∀ lane ∈ S, lane.length = level.seedLen) (hM : ∀ lane ∈ M, lane.length = level.maskLen) :
    ∀ lane ∈ packLanes level data S M, lane.length = level.laneLen := by
  intro lane hlane
  rw [length_of_mem_zipWith_append (length_of_mem_zipWith_append (length_of_mem_zipWith_append
    (length_mem_take hdataLen) hS) hM) (length_mem_drop hdataLen) lane hlane]
  simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
  omega


/-- A level of `fold` lane bits has `2^fold` mask lanes, of `p` cells each. -/
theorem length_mem_maskLanes {α : Type} [AddCommMonoid α] {k p : ℕ} (σ : Fin (k + 1) → Fin p → α) :
    ∀ lane ∈ maskLanes k (maskLists σ), lane.length = p := by
  intro lane hlane
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hlane
  refine length_laneMask u fun i hi ↦ ?_
  rw [maskLists, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn, List.length_ofFn]

/-- **The mask sum and the round messages of a level** on the lanes `packLanes` of data cells
`data u`, seeds `S u` and mask cells `M u`, with the weights `levelWeights`: they are the rounds of
the data cells plus the mask messages of the mask cells. The masks have `2 h` cells, `h ≤ 3`. -/
theorem levelTranscript_eq {half : ℕ} (hmask : level.maskLen = 2 * half) (hhalf : half ≤ 3)
    {data weights M S : List (List E)} {γ : List E} (hγ : γ.length = level.fold)
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hM : M.length = 2 ^ level.fold) (hMLen : ∀ lane ∈ M, lane.length = level.maskLen)
    (hS : S.length = 2 ^ level.fold) (hSLen : ∀ lane ∈ S, lane.length = level.seedLen) :
    ((∑ u ∈ range (2 ^ level.fold), dot ((maskWeights level.maskLen 0 level.fold).getD u [])
        (M.getD u []),
      fun j ↦ (laneRounds γ (levelWeights level weights) (packLanes level data S M)).getD j 0) :
        E × (Fin γ.length → E × E)) =
      ((0 : E), fun j : Fin γ.length ↦ (laneRounds γ weights data).getD j 0) +
        maskMessages level.maskLen γ M := by
  have hMW : (maskWeights level.maskLen 0 level.fold).length = 2 ^ level.fold := by
    simp [maskWeights]
  have hMWlen : ∀ lane ∈ maskWeights level.maskLen 0 level.fold, lane.length = level.maskLen := by
    intro lane hlane
    simp only [maskWeights, List.mem_map, List.mem_range] at hlane
    obtain ⟨u, -, rfl⟩ := hlane
    rw [length_maskWeight_two_mul, hmask]
    simp [generators, hhalf]
  have hZ : ∀ lane ∈ List.replicate (2 ^ level.fold) (List.replicate level.seedLen (0 : E)),
      lane.length = level.seedLen := fun lane h ↦ by
    rw [List.eq_of_mem_replicate h, List.length_replicate]
  have hWt := length_mem_take hweightsLen
  have hDt := length_mem_take hdataLen
  have hsplit : laneRounds γ weights data = List.zipWith (· + ·)
      (laneRounds γ (weights.map (·.take (2 ^ level.mainVars)))
        (data.map (·.take (2 ^ level.mainVars))))
      (laneRounds γ (weights.map (·.drop (2 ^ level.mainVars)))
        (data.map (·.drop (2 ^ level.mainVars)))) := by
    conv_lhs => rw [← zipWith_take_drop (2 ^ level.mainVars) weights,
      ← zipWith_take_drop (2 ^ level.mainVars) data]
    exact laneRounds_append γ hWt hDt (by simp) (by simp) (by simp [hweights, hdata])
  have hR : laneRounds γ (levelWeights level weights) (packLanes level data S M) =
      List.zipWith (· + ·) (laneRounds γ weights data)
        (laneRounds γ (maskWeights level.maskLen 0 level.fold) M) := by
    rw [levelWeights, packLanes, packLanes,
      laneRounds_append γ (length_of_mem_zipWith_append (length_of_mem_zipWith_append hWt hZ)
          hMWlen) (length_of_mem_zipWith_append (length_of_mem_zipWith_append hDt hSLen) hMLen)
        (by simp [hweights, hMW]) (by simp [hdata, hM, hS])
        (by simp [hweights, hMW, hdata, hM, hS]),
      laneRounds_append γ (length_of_mem_zipWith_append hWt hZ)
        (length_of_mem_zipWith_append hDt hSLen) (by simp [hweights, hMW])
        (by simp [hdata, hM, hS]) (by simp [hweights, hdata, hS]),
      laneRounds_append γ hWt hDt (by simp [hweights]) (by simp [hdata, hS])
        (by simp [hweights, hdata]),
      laneRounds_zero γ (W := List.replicate (2 ^ level.fold)
        (List.replicate level.seedLen 0)) (fun lane h a ha ↦ by
        rw [List.eq_of_mem_replicate h] at ha; exact List.eq_of_mem_replicate ha) _, hsplit]
    refine List.ext_getElem (by simp [length_laneRounds]) fun j _ _ ↦ ?_
    simp only [List.getElem_zipWith, List.getElem_replicate]
    abel
  have hw : maskWeights level.maskLen 0 γ.length = maskWeights level.maskLen 0 level.fold := by
    rw [hγ]
  have hpow : 2 ^ γ.length = 2 ^ level.fold := by rw [hγ]
  simp only [maskMessages, Prod.mk_add_mk, zero_add, hw, hpow]
  congr 1
  funext j
  rw [hR, getD_zipWith_add (by simp only [length_laneRounds])]
  rfl

variable {level}

/-- **The messages of the masked lane sum** are the mask messages of `σ` plus the rounds of the
data cells. The seeds have the weight `0`. -/
theorem levelView_transcript (hmask : level.maskLen = 2) {data weights : List (List E)}
    {γ : List E} (hγ : γ.length = level.fold) (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen)
    (eqZ betas : List E) (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin betas.length → E)) :
    (levelView level data weights γ eqZ betas queries r).1 =
      ((0 : E), fun j : Fin γ.length ↦ (laneRounds γ weights data).getD j 0) +
        maskMessages level.maskLen γ (maskLanes γ.length (maskLists r.1)) := by
  simp only [levelView, levelLanes]
  refine levelTranscript_eq level (half := 1) hmask (by decide) hγ hdata hdataLen hweights
    hweightsLen (by rw [length_maskLanes, hγ])
    (fun lane h ↦ (length_mem_maskLanes r.1 lane h).trans hmask.symm) (by simp)
    (fun lane h ↦ ?_)
  obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
  simp

/-- The distinct leaves. -/
def dedupPoints (queries : List ℕ) (b : Fin queries.dedup.length) : ℕ := queries.dedup[b]

/-- The distinct leaf at `dedupIndex queries q` is the leaf of query `q`. -/
theorem dedup_getElem_dedupIndex (queries : List ℕ) (q : Fin queries.length) :
    queries.dedup[dedupIndex queries q] = queries[q] :=
  List.getElem_idxOf _

/-- The distinct leaves are distinct. -/
theorem dedupPoints_injective (queries : List ℕ) : Function.Injective (dedupPoints queries) :=
  fun _ _ h ↦ Fin.ext ((List.nodup_dedup queries).getElem_inj_iff.1 h)

variable (level) in
/-- **The masks give uniform messages** ([CFW26] Lemma 6.2): the mask messages of uniform masks of
a level after `0`, plus any fixed transcript `D`, are uniform. -/
theorem levelTranscript_evalDistEq (hmask : level.maskLen = 2)
    (γ : List E) (D : E × (Fin γ.length → E × E)) :
    (fun σ : Fin (γ.length + 1) → Fin 2 → E ↦
        D + maskMessages level.maskLen γ (maskLanes γ.length (maskLists σ))) <$>
      ($ᵗ (Fin (γ.length + 1) → Fin 2 → E)) =ᵈ ($ᵗ (E × (Fin γ.length → E × E))) := by
  rw [hmask]
  have h := ((LeanPcs.maskMessages_evalDistEq γ).map (D + ·)).trans
    (SampleableType.map_uniformSample_evalDistEq_of_bijective (AddGroup.addLeft_bijective D))
  rw [Functor.map_map] at h
  exact h

/-- **An opened value** is the value of the lane with zero seeds plus `seedPart` of the seeds at
the leaf. -/
theorem levelView_row {data weights : List (List E)} {γ : List E} (hγ : γ.length = level.fold)
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (eqZ betas : List E) (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin betas.length → E)) (q : Fin queries.length) (u : Fin (2 ^ level.fold)) :
    (levelView level data weights γ eqZ betas queries r).2.2 q u =
      laneValue level ((packLanes level data (List.replicate (2 ^ level.fold)
          (List.replicate level.seedLen 0)) (maskLanes γ.length (maskLists r.1))).getD u [])
          queries[q] +
        seedPart level (dedupPoints queries) (r.2.1 u) (dedupIndex queries q) := by
  have hMR : (maskLanes γ.length (maskLists r.1)).length = data.length := by
    rw [length_maskLanes, hγ, hdata]
  have hmain : ((data.getD u []).take (2 ^ level.mainVars)).length = 2 ^ level.mainVars := by
    rw [List.length_take, length_getD_of_forall hdataLen (by omega)]
    omega
  simp only [levelView, levelLanes]
  rw [getD_packLanes level (by simp [hdata]) hMR, getD_packLanes level (by simp [hdata]) hMR,
    List.getD_eq_getElem (List.ofFn fun u ↦ List.ofFn (r.2.1 u)) _ (by simp), List.getElem_ofFn,
    List.getD_eq_getElem (List.replicate _ _) _ (by simp), List.getElem_replicate,
    laneValue_seeds level _ _ _ hmain]
  simp only [dedupPoints, dedup_getElem_dedupIndex, seedPart, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]

/-- **One level after `0` is zero knowledge** ([CFW26] Lemma 6.5 and Lemma 9.10 at fixed
challenges). For all data cells and weights of the lanes, all challenges `γ`, `z`, pad weights
`β` not all zero and leaves in sample order with at most `t + 1` distinct leaves of the domain,
the mask sum, the round messages, the padded answer and the opened values of uniform masks, seeds
and pad have the law of `levelSimulator`. -/
theorem levelView_evalDistEq
    (hmask : level.maskLen = 2) (hm : level.logDomain < 64)
    (hdim : level.laneLen < 2 ^ level.logDomain) {data weights : List (List E)}
    {γ : List E} (hγ : γ.length = level.fold) (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen)
    (eqZ : List E) {betas : List E} (hbetas : ∃ β ∈ betas, β ≠ 0) {queries : List ℕ}
    (hqueries : ∀ p ∈ queries, p < 2 ^ level.logDomain)
    (hcount : queries.dedup.length ≤ level.seedLen) :
    levelView level data weights γ eqZ betas queries <$> ($ᵗ _) =ᵈ
      levelSimulator level γ queries := by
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
  let ans : (Fin (γ.length + 1) → Fin 2 → E) → (Fin (2 ^ level.fold) → Fin level.seedLen → E) →
      (Fin betas.length → E) → E := fun σ seeds θ ↦
    dot eqZ ((foldAll γ (levelLanes level data σ seeds)).getD 0 []) +
      dot betas (List.ofFn θ)
  have hview : levelView level data weights γ eqZ betas queries =
      fun r ↦ (tr r.1, ans r.1 r.2.1 r.2.2, col r.1 r.2.1) := by
    funext r
    refine Prod.ext (levelView_transcript hmask hγ hdata hdataLen hweights hweightsLen eqZ betas
      queries r) (Prod.ext rfl ?_)
    funext q u
    rw [levelView_row hγ hdata hdataLen eqZ betas queries r q u]
    simp only [col, copy, Q, Pi.add_apply, dedupPoints, dedup_getElem_dedupIndex]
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
  -- The pad gives a uniform answer ([CFW26] Lemma 9.4).
  have hans : ∀ σ seeds, ans σ seeds <$> ($ᵗ (Fin betas.length → E)) =ᵈ ($ᵗ E) :=
    fun σ seeds ↦ switchOod_evalDistEq eqZ _ hbetas
  have hinner : ∀ σ, (fun p : (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin betas.length → E) ↦ (col σ p.1, ans σ p.1 p.2)) <$> ($ᵗ _) =ᵈ
      (do let c ← copy <$> ($ᵗ (Fin (2 ^ level.fold) → Fin queries.dedup.length → E))
          let y ← $ᵗ E; return (c, y)) :=
    fun σ ↦ map_prod_evalDistEq (col σ) _ (hcol σ) (ans σ) _ (hans σ)
  have houter := map_prod_evalDistEq (M := Fin (γ.length + 1) → Fin 2 → E)
    (R := (Fin (2 ^ level.fold) → Fin level.seedLen → E) × (Fin betas.length → E)) tr _ htr
    (fun σ p ↦ (col σ p.1, ans σ p.1 p.2)) _ hinner
  have hmap := houter.map fun t ↦ (t.1, t.2.2, t.2.1)
  rw [Functor.map_map] at hmap
  rw [hview]
  refine hmap.trans ?_
  convert EvalDistEq.refl (levelSimulator level γ queries) using 1
  simp only [levelSimulator, map_bind, bind_assoc, map_pure, bind_map_left, pure_bind]
  rfl

end

end LeanPcs.Zk
