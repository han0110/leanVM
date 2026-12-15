/-
  LeanPcs.Zk.Hvzk.Honest

  The honest prover's tables of a level as lanes: the rounds of `Prover.sumcheckRounds` on
  `cellMajor` are `laneRounds`, and its mask sum is the sum over the mask cells of the lanes.
-/

module

public import LeanPcs.Zk.Hvzk.Level
import LeanVM.Protocol.Whir.Complete.Tables

/-!
# The honest rounds as lanes

`Prover.sumcheckRounds` runs `sumcheckBy prodRound prodFold` on the tables `cellMajor` of the
weights and of the lanes of a level, cell `c` of lane `u` at `c 2^l + u`. A round binds the lowest
lane bit.

* `foldPairsA_cellMajor`: the fold of a table at `r` is the table of the lanes folded at `r`
  (`foldLanePairs`).
* `wire_prodRound_cellMajor`: the coefficients that a round sends are `(c_0, c_2)` of `laneRound`.
* `laneSumcheck`, `sumcheckBy_cellMajor`: the honest rounds on `2^k` lanes of one length are the
  rounds of `laneRound` on the lanes, folded at each challenge. They end in the tables of the lanes
  folded at all the challenges.
* `toList_cellMajor`, `length_foldAll`: after the rounds the folded weight and lane are
  `(foldAll γ lanes).getD 0 []`.
* `levelRounds_maskSum`: the mask sum that `Prover.sumcheckRounds` sends is `Σ_u ⟨sl(u), s_u⟩`.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover LeanPcs
  LeanPcs.Prover Finset
open LeanVM.Protocol.Whir.Complete (sumE_eq)

@[expose] public section

/-! ## Tables and lanes -/

/-- Entry `i` of the blocks `f 0, ..., f (n-1)` of one length `m` is entry `i % m` of block
`i / m`. -/
theorem getD_flatMap_range {α : Type} (f : ℕ → List α) {m : ℕ}
    (hf : ∀ c, (f c).length = m) (d : α) :
    ∀ (n : ℕ), ((List.range n).flatMap f).length = n * m ∧
      ∀ i < n * m, ((List.range n).flatMap f).getD i d = (f (i / m)).getD (i % m) d
  | 0 => ⟨by simp, fun i hi ↦ by simp at hi⟩
  | n + 1 => by
    obtain ⟨hlen, hget⟩ := getD_flatMap_range f hf d n
    have hrange : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
      rw [List.range_succ, List.flatMap_append]; simp
    rw [hrange, List.length_append, hlen, hf]
    refine ⟨by ring, fun i hi ↦ ?_⟩
    by_cases h : i < n * m
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact h), hget i h]
    · have hq : i / m = n := Nat.div_eq_of_lt_le (by omega) hi
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, hq, Nat.mod_eq_sub_mul_div,
        hq, mul_comm]

/-- The blocks of `cellMajor`, one for each cell, of one entry for each lane. -/
theorem length_cellBlock (lanes : List (List E)) (c : ℕ) :
    (((lanes.toArray.map List.toArray).map (·.getD c 0)).toList).length = lanes.length := by
  simp

/-- The table of lanes of one length `p` has `p` entries per lane. -/
theorem cellMajor_size {lanes : List (List E)} {p : ℕ}
    (h : ∀ lane ∈ lanes, lane.length = p) : (cellMajor lanes).size = p * lanes.length := by
  cases lanes with
  | nil => simp [cellMajor]
  | cons lane lanes =>
    rw [cellMajor, List.size_toArray, (getD_flatMap_range _ (length_cellBlock _) 0 _).1]
    simp [h lane List.mem_cons_self]

/-- Entry `i` of the table is cell `i / |lanes|` of lane `i % |lanes|`. -/
theorem cellMajor_getElem (lanes : List (List E)) {i : ℕ}
    (hi : i < (cellMajor lanes).size) :
    (cellMajor lanes)[i] = (lanes.getD (i % lanes.length) []).getD (i / lanes.length) 0 := by
  obtain ⟨hl, hget⟩ := getD_flatMap_range _ (length_cellBlock lanes) (0 : E)
    ((lanes.toArray.map List.toArray).getD 0 #[]).size
  have hi' : i < ((lanes.toArray.map List.toArray).getD 0 #[]).size * lanes.length := by
    rw [← hl]; simpa [cellMajor] using hi
  have hpos : 0 < lanes.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi'
  have hmod := Nat.mod_lt i hpos
  simp only [cellMajor, List.getElem_toArray]
  rw [← List.getD_eq_getElem _ 0, hget i hi', List.getD_eq_getElem _ _ (by simpa using hmod)]
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hmod]

private theorem divMod_two_mul {h u : ℕ} (hh : 0 < h) {b : ℕ} (hb : b < 2) :
    (2 * u + b) / (2 * h) = u / h ∧ (2 * u + b) % (2 * h) = 2 * (u % h) + b := by
  have hq := Nat.div_add_mod u h
  have hm := Nat.mod_lt u hh
  exact (Nat.div_mod_unique (by omega)).2 ⟨by linarith, by omega⟩

/-- Entry `2 u + b` of the table of `2 h` lanes is cell `u / h` of lane `2 (u % h) + b`. -/
private theorem cellMajor_getD_pair {lanes : List (List E)} {p h : ℕ}
    (hlen : ∀ lane ∈ lanes, lane.length = p) (hcount : lanes.length = 2 * h) {u : ℕ}
    (hu : u < p * h) {b : ℕ} (hb : b < 2) :
    (cellMajor lanes).getD (2 * u + b) 0 = (lanes.getD (2 * (u % h) + b) []).getD (u / h) 0 := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hu
  obtain ⟨hd, hm⟩ := divMod_two_mul (u := u) hh hb
  have hi : 2 * u + b < (cellMajor lanes).size := by
    rw [cellMajor_size hlen, hcount, Nat.mul_left_comm]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some,
    cellMajor_getElem, hcount, hd, hm]

private theorem foldLanePairs_getD (r : E) (lanes : List (List E)) {u : ℕ}
    (hu : u < lanes.length / 2) :
    (foldLanePairs r lanes).getD u [] = List.zipWith (fun a b ↦ a * (1 + r) + b * r)
      (lanes.getD (2 * u) []) (lanes.getD (2 * u + 1) []) := by
  simp [foldLanePairs, hu]

/-- An entry of `zipWith f l l'` below both lengths is `f` of the entries. -/
theorem getD_zipWith (f : E → E → E) {l l' : List E} {c : ℕ} (hl : c < l.length)
    (hl' : c < l'.length) : (List.zipWith f l l').getD c 0 = f (l.getD c 0) (l'.getD c 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hl,
    List.getElem?_eq_getElem hl']

/-- **The fold of a table** of `2 h` lanes of one length is the table of the lanes folded. -/
theorem foldPairsA_cellMajor (r : E) {lanes : List (List E)} {p h : ℕ}
    (hlen : ∀ lane ∈ lanes, lane.length = p) (hcount : lanes.length = 2 * h) :
    foldPairsA r (cellMajor lanes) = cellMajor (foldLanePairs r lanes) := by
  have hf : (foldLanePairs r lanes).length = h := by simp [foldLanePairs, hcount]
  have hsize := cellMajor_size (foldLanePairs_length r hlen)
  refine Array.ext (by simp [foldPairsA, cellMajor_size hlen, hsize, hf, hcount]; ring_nf; omega)
    fun i h1 h2 ↦ ?_
  rw [hsize, hf] at h2
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h2
  have hc : i / h < p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hb := Nat.mod_lt i hh
  have hlane : ∀ k < 2 * h, i / h < (lanes.getD k []).length := fun k hk ↦ by
    rw [length_getD_of_forall hlen (by omega)]; exact hc
  obtain ⟨hd0, hm0⟩ := divMod_two_mul (u := i) hh (b := 0) (by norm_num)
  obtain ⟨hd1, hm1⟩ := divMod_two_mul (u := i) hh (b := 1) (by norm_num)
  rw [cellMajor_getElem, hf]
  simp only [foldPairsA, Array.getElem_ofFn, cellMajor_getElem, hcount]
  simp only [add_zero] at hd0 hm0
  rw [hd0, hm0, hd1, hm1, foldLanePairs_getD r lanes (by omega)]
  exact (getD_zipWith (fun a b ↦ a * (1 + r) + b * r) (hlane _ (by omega))
    (hlane _ (by omega))).symm

/-! ## The coefficients of a round -/

/-- `Σ_{u < n}` of `n` polynomials of three coefficients. -/
private theorem sumCoeffs_three (n : ℕ) (a b c : ℕ → E) :
    sumCoeffs 3 n (fun u ↦ [a u, b u, c u]) =
      [∑ u ∈ range n, a u, ∑ u ∈ range n, b u, ∑ u ∈ range n, c u] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumCoeffs, List.range_succ, List.foldl_append, ← sumCoeffs, ih]
    simp [addCoeffs, sum_range_succ]

/-- A round sends the three coefficients of a polynomial of degree two. -/
theorem length_prodRound (st : Array E × Array E) : (prodRound st).length = 3 := by
  simp only [prodRound, sumCoeffs_three, List.length_cons, List.length_nil]

/-- A sum over the entries `c h + v` of `p` blocks of `h` is the sum over the blocks and in each. -/
theorem sum_range_mul_divMod {α : Type} [AddCommMonoid α] (g : ℕ → ℕ → α) (p : ℕ)
    {h : ℕ} (hh : 0 < h) :
    ∑ u ∈ range (p * h), g (u % h) (u / h) = ∑ c ∈ range p, ∑ v ∈ range h, g v c := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun v hv ↦ ?_
    obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hh).2
      ⟨(by ring : v + h * p = p * h + v), mem_range.1 hv⟩
    rw [h1, h2]

/-- **The coefficients that a round sends** on the tables of `2 h` weight lanes and `2 h` lanes of
one length are `(c_0, c_2)` of `laneRound`. -/
theorem wire_prodRound_cellMajor {W M : List (List E)} {p h : ℕ}
    (hW : ∀ lane ∈ W, lane.length = p) (hM : ∀ lane ∈ M, lane.length = p) (hWc : W.length = 2 * h)
    (hMc : M.length = 2 * h) :
    wire none (prodRound (cellMajor W, cellMajor M)) = [(laneRound W M).1, (laneRound W M).2] := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [List.length_eq_zero_iff.1 hWc, List.length_eq_zero_iff.1 hMc]
    simp [prodRound, cellMajor, sumCoeffs, wire, laneRound]
  have hsize : (cellMajor W).size / 2 = p * h := by
    rw [cellMajor_size hW, hWc, Nat.mul_left_comm]; omega
  have e0 : ∀ {lanes : List (List E)}, (∀ lane ∈ lanes, lane.length = p) → lanes.length = 2 * h →
      ∀ u < p * h, (cellMajor lanes).getD (2 * u) 0 = (lanes.getD (2 * (u % h)) []).getD (u / h) 0
          :=
    fun hlen hcount u hu ↦ by simpa using cellMajor_getD_pair hlen hcount hu (b := 0) (by norm_num)
  have e1 : ∀ {lanes : List (List E)}, (∀ lane ∈ lanes, lane.length = p) → lanes.length = 2 * h →
      ∀ u < p * h, (cellMajor lanes).getD (2 * u + 1) 0 =
        (lanes.getD (2 * (u % h) + 1) []).getD (u / h) 0 :=
    fun hlen hcount u hu ↦ cellMajor_getD_pair hlen hcount hu (by norm_num)
  have l0 : ∀ {lanes : List (List E)}, (∀ lane ∈ lanes, lane.length = p) → lanes.length = 2 * h →
      ∀ v < h, (lanes.getD (2 * v) []).length = p :=
    fun hlen hcount v hv ↦ length_getD_of_forall hlen (by omega)
  have l1 : ∀ {lanes : List (List E)}, (∀ lane ∈ lanes, lane.length = p) → lanes.length = 2 * h →
      ∀ v < h, (lanes.getD (2 * v + 1) []).length = p :=
    fun hlen hcount v hv ↦ length_getD_of_forall hlen (by omega)
  have hpair : ∀ {lanes : List (List E)}, (∀ lane ∈ lanes, lane.length = p) → lanes.length = 2 * h →
      ∀ v < h,
        (List.zipWith (· + ·) (lanes.getD (2 * v) []) (lanes.getD (2 * v + 1) [])).length = p :=
    fun hlen hcount v hv ↦ by
      rw [List.length_zipWith, l0 hlen hcount v hv, l1 hlen hcount v hv, min_self]
  have hc0 : ∑ u ∈ range (p * h), (cellMajor W).getD (2 * u) 0 * (cellMajor M).getD (2 * u) 0 =
      ∑ v ∈ range h, dot (W.getD (2 * v) []) (M.getD (2 * v) []) := by
    rw [sum_congr rfl fun u hu ↦ by
        rw [e0 hW hWc u (mem_range.1 hu), e0 hM hMc u (mem_range.1 hu)],
      sum_range_mul_divMod (fun v c ↦ (W.getD (2 * v) []).getD c 0 *
        (M.getD (2 * v) []).getD c 0) p hh, sum_comm]
    exact sum_congr rfl fun v hv ↦ (dot_eq_sum_range (l0 hW hWc v (mem_range.1 hv))
      (l0 hM hMc v (mem_range.1 hv))).symm
  have hc2 : ∑ u ∈ range (p * h),
      ((cellMajor W).getD (2 * u) 0 + (cellMajor W).getD (2 * u + 1) 0) *
        ((cellMajor M).getD (2 * u) 0 + (cellMajor M).getD (2 * u + 1) 0) =
      ∑ v ∈ range h, dot (List.zipWith (· + ·) (W.getD (2 * v) []) (W.getD (2 * v + 1) []))
        (List.zipWith (· + ·) (M.getD (2 * v) []) (M.getD (2 * v + 1) [])) := by
    rw [sum_congr rfl fun u hu ↦ by
        rw [e0 hW hWc u (mem_range.1 hu), e0 hM hMc u (mem_range.1 hu),
          e1 hW hWc u (mem_range.1 hu), e1 hM hMc u (mem_range.1 hu)],
      sum_range_mul_divMod (fun v c ↦
        ((W.getD (2 * v) []).getD c 0 + (W.getD (2 * v + 1) []).getD c 0) *
          ((M.getD (2 * v) []).getD c 0 + (M.getD (2 * v + 1) []).getD c 0)) p hh, sum_comm]
    refine sum_congr rfl fun v hv ↦ ?_
    have hv := mem_range.1 hv
    rw [dot_eq_sum_range (hpair hW hWc v hv) (hpair hM hMc v hv)]
    refine sum_congr rfl fun c hc ↦ ?_
    have hc := mem_range.1 hc
    rw [getD_zipWith _ (by rw [l0 hW hWc v hv]; exact hc) (by rw [l1 hW hWc v hv]; exact hc),
      getD_zipWith _ (by rw [l0 hM hMc v hv]; exact hc) (by rw [l1 hM hMc v hv]; exact hc)]
  simp only [prodRound, hsize, sumCoeffs_three, wire, List.headD_cons, List.drop_succ_cons,
    List.drop_zero, laneRound, hMc, Nat.mul_div_cancel_left _ two_pos, hc0, hc2]

/-! ## The rounds -/

/-- **The rounds on lanes**: in each round the pair `(c_0, c_2)` of `laneRound`, the challenge `r`,
then the rounds on the lanes folded at `r`. It ends in the challenges and the tables of the folded
weights and lanes. -/
def laneSumcheck : ℕ → List (List E) → List (List E) → Script (List E × Array E × Array E)
  | 0, W, M => .ret ([], (cellMajor W, cellMajor M))
  | k + 1, W, M =>
    (Script.sendList [(laneRound W M).1, (laneRound W M).2]).bind fun _ ↦
    Script.sampleE.bind fun r ↦
      (laneSumcheck k (foldLanePairs r W) (foldLanePairs r M)).bind fun s ↦ .ret (r :: s.1, s.2)

/-- **The honest rounds are the rounds on lanes** (`Prover.sumcheckRounds`): `sumcheckBy prodRound
prodFold` on the tables of `2^k` weight lanes and `2^k` lanes of one length is `laneSumcheck`. -/
theorem sumcheckBy_cellMajor (k : ℕ) {W M : List (List E)} {p : ℕ}
    (hW : ∀ lane ∈ W, lane.length = p) (hM : ∀ lane ∈ M, lane.length = p) (hWc : W.length = 2 ^ k)
    (hMc : M.length = 2 ^ k) :
    sumcheckBy prodRound prodFold (List.replicate k none) (cellMajor W, cellMajor M) =
      laneSumcheck k W M := by
  induction k generalizing W M with
  | zero => rfl
  | succ k ih =>
    have hWc' : W.length = 2 * 2 ^ k := by rw [hWc, pow_succ, mul_comm]
    have hMc' : M.length = 2 * 2 ^ k := by rw [hMc, pow_succ, mul_comm]
    simp only [List.replicate_succ, sumcheckBy, laneSumcheck,
      wire_prodRound_cellMajor hW hM hWc' hMc', prodFold]
    refine congrArg _ (funext fun _ ↦ congrArg _ (funext fun r ↦ ?_))
    rw [foldPairsA_cellMajor r hW hWc', foldPairsA_cellMajor r hM hMc',
      ih (foldLanePairs_length r hW) (foldLanePairs_length r hM) (by simp [foldLanePairs, hWc'])
        (by simp [foldLanePairs, hMc'])]

/-- After the rounds at `γ` one lane is left. -/
theorem length_foldAll (γ : List E) {lanes : List (List E)} (h : lanes.length = 2 ^ γ.length) :
    (foldAll γ lanes).length = 1 := by
  induction γ generalizing lanes with
  | nil => exact h
  | cons r γ ih => exact ih (by simp [foldLanePairs, h, pow_succ])

/-- The table of one lane is the lane. -/
theorem toList_cellMajor {lanes : List (List E)} (h : lanes.length = 1) :
    (cellMajor lanes).toList = lanes.getD 0 [] := by
  obtain ⟨lane, rfl⟩ := List.length_eq_one_iff.1 h
  have hs := cellMajor_size (lanes := [lane]) (p := lane.length) (by simp)
  refine List.ext_getElem (by simp [hs]) fun i h1 h2 ↦ ?_
  have h2' : i < lane.length := by simpa using h2
  rw [Array.getElem_toList, cellMajor_getElem _ (by simpa using h1)]
  show ([lane].getD (i % [lane].length) []).getD (i / [lane].length) 0 = lane[i]'h2'
  rw [List.length_singleton, Nat.mod_one, Nat.div_one, List.getD_cons_zero,
    List.getD_eq_getElem _ _ h2']

/-! ## The mask sum -/

theorem sum_zipIdx {α β : Type} [AddCommMonoid β] (l : List α) (d : α)
    (f : α × ℕ → β) : (l.zipIdx.map f).sum = ∑ u ∈ range l.length, f (l.getD u d, u) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.zipIdx_cons, List.zipIdx_succ, List.map_cons, List.map_map, List.sum_cons, ih,
      List.length_cons, sum_range_succ', add_comm]
    rfl

variable (level : Level)

/-- **The mask sum of `Prover.sumcheckRounds`** on the lanes `packLanes` of data cells, seeds `S u`
and mask cells `M u` is `Σ_u ⟨sl(u), M_u⟩`. -/
theorem levelRounds_maskSum {data M S : List (List E)} (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hM : M.length = 2 ^ level.fold) (hMLen : ∀ lane ∈ M, lane.length = level.maskLen)
    (hS : S.length = 2 ^ level.fold) (hSLen : ∀ lane ∈ S, lane.length = level.seedLen) :
    sumE ((packLanes level data S M).zipIdx.map fun (lane, u) ↦
      dot (laneMaskWeight level u)
        ((lane.drop (2 ^ level.mainVars + level.seedLen)).take level.maskLen)) =
    ∑ u ∈ range (2 ^ level.fold), dot ((maskWeights level.maskLen 0 level.fold).getD u [])
      (M.getD u []) := by
  have hlen : (packLanes level data S M).length = 2 ^ level.fold := by
    simp [packLanes, hdata, hM, hS]
  rw [sumE_eq, sum_zipIdx _ [], hlen]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  have hmain : ((data.getD u []).take (2 ^ level.mainVars) ++ S.getD u []).length =
      2 ^ level.mainVars + level.seedLen := by
    rw [List.length_append, List.length_take, length_getD_of_forall hdataLen (by omega),
      length_getD_of_forall hSLen (by omega)]
    omega
  rw [getD_packLanes level (by rw [hS, hdata]) (by rw [hM, hdata]), List.append_assoc (_ ++ _)]
  dsimp only
  rw [List.drop_left' hmain, List.take_left' (length_getD_of_forall hMLen (by omega)),
    maskWeights_getD _ _ hu, zero_add, laneMaskWeight]

end

end LeanPcs.Zk
