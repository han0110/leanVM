/-
  LeanPcs.Zk.Hidden.Levels

  The leaves of the levels after `0` that the run of the honest opening has not opened, jointly with
  the run on a tape. The first Keccak block of a leaf before its opening or outside the opened
  positions, and of a pair before the opening batch. The word that the run commits for a level.
-/

module

public import LeanPcs.Zk.Hidden.Level0
import LeanVM.Protocol.Rpm.Paths
import LeanVM.Prover.Corr

/-!
# The hidden leaves of the levels after `0`

[CFW26] Lemma B.1 at the code switches and the last level, jointly with the run, as
`LeanPcs/Zk/Hidden/Level0.lean` does at level `0`. A shift of the seeds of lane `u` of the level at
depth `j` by `y_u b`, with `b` a seed vector that is `1` at the leaf `v` and `Σ_u eq(γ, u) y_u = 0`
at a code switch, keeps the law of the coins, the transcript, the answer and the folded lane of the
level, so it keeps the run before the query event of the level. At the last level the lane `g` moves
by `-γ* (Σ_u eq(γ, u) y_u) b` on its seeds, so `(f*, r*, s*, v*)` stays and the shift needs no
condition on `y`. If `b` also vanishes at the positions of the level, the shift keeps the whole run.
The leaf at `v` moves by `y_u` in lane `u`, and at the last level its entry of `g` moves by
`-γ* Σ_u eq(γ, u) y_u`. The shifts number at least `|E|^(2^l - 1)` at a code switch and `|E|^(2^l)`
at the last level, `l` the fold of the level.

* `seedsShift`, `baseCaseMaskShift`, `tailShift`, `tailViewAt_tailShift`, `tailShift_evalDistEq`:
  the shifts of the coins of the levels after `0`, which keep their view and their law.
* `run_codeSwitch_shift`, `run_last_shift`, `run_codeSwitch_before`, `tail_before`,
  `openRun_before`: a shift at depth `j` keeps the history before the query event number `j + 1`.
* `oracleLanes`, `tailLeaf`: the oracle of a code switch and its leaf from the honest coins.
* `tailLeaf_tailShift_of_lt`: a shift at depth `j` keeps the leaves of the levels before it.
* `causalCommits`, `commits_codeSwitch`, `commits_tail`, `commits_open`: the words that the run
  commits, each with the history at its commitment.
* `tailLeaf_of_commit`: the committed word of the level `j + 1` is the words of `tailLeaf` at the
  challenges along each history that extends its commitment.
* `prEvent_tailBlock_le_of_shift`: the first Keccak block of a leaf given an event that the
  shifts keep.
* `prEvent_tailBlock_prefix_rows_onTape_le`, `prEvent_tailBlock_prefix_pair_onTape_le`: the first
  Keccak block of a leaf at a prefix before the openings of its level or that the tape does not
  open, and two equal first blocks of a level, with the bound `|K|^-12`.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover OracleComp Finset
open scoped ENNReal

@[expose] public section

/-! ## The shifts of the seeds of a level after `0` -/

section Shift

variable {level : Level}

/-- **The seeds of a level after `0` shifted** by `y_u b` on lane `u`. -/
def seedsShift {R T : ℕ} (y : ℕ → E) (b : ℕ → K) (seeds : Fin R → Fin T → E) :
    Fin R → Fin T → E :=
  fun u e ↦ seeds u e + y u * algebraMap K E (b e)

/-- **The fold weight of a shift**, `Σ_u eq(γ, u) y_u`. The folded lane moves by this weight times
the seed cells `seedCells level b`. -/
def foldWeight (γ : List E) (y : ℕ → E) : E :=
  ∑ u ∈ range (2 ^ γ.length), (eqKernel γ).getD u 0 * y u

/-- The value of the seed vector `b` of `level` at leaf `v`, `Σ_c b_c X_(position (2^μ + c))(x_v)`
(`seedPart`). -/
def seedValue (level : Level) (b : ℕ → K) (v : ℕ) : K :=
  seedPart level (fun _ : Fin 1 ↦ v) (fun e : Fin level.seedLen ↦ b e) 0

/-- The cells of a lane of `level` with `b` on the seeds and `0` elsewhere. -/
def seedCells (level : Level) (b : ℕ → K) : List E :=
  List.replicate (2 ^ level.mainVars) 0 ++
    List.ofFn (fun e : Fin level.seedLen ↦ algebraMap K E (b e)) ++
    List.replicate (level.maskLen + level.auxLen) 0

/-- **The lane `g` of the last level shifted** by `-γ* (Σ_u eq(γ, u) y_u) b` on its seeds, so
that `(f*, r*, s*, v*) = g + γ* (f̄, r̄, s̄, v̄)` stays. -/
def baseCaseMaskShift (level : Level) (c : LastChallenges) (y : ℕ → E) (b : ℕ → K)
    (baseCaseMask : Fin level.laneLen → E) : Fin level.laneLen → E :=
  fun e ↦ baseCaseMask e - c.combination * foldWeight c.γ y * (seedCells level b).getD e 0

private theorem length_seedCells (level : Level) (b : ℕ → K) :
    (seedCells level b).length = level.laneLen := by
  simp [seedCells, Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

/-- A cell of the seed cells outside the seeds is `0`. -/
private theorem seedCells_getD (b : ℕ → K) {e : ℕ}
    (he : ¬ (2 ^ level.mainVars ≤ e ∧ e < 2 ^ level.mainVars + level.seedLen)) :
    (seedCells level b).getD e 0 = 0 := by
  simp only [seedCells, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_replicate, List.length_ofFn, List.getElem?_replicate, List.getElem?_ofFn]
  split_ifs <;> simp_all

/-- Lane `u` of a level after `0` is its main cells, its seeds, its mask cells and its aux
cells. -/
private theorem levelLanes_getD {γ : List E} (hγ : γ.length = level.fold) {data : List (List E)}
    (hdata : data.length = 2 ^ level.fold) (σ : Fin (γ.length + 1) → Fin 2 → E)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E) (u : Fin (2 ^ level.fold)) :
    (levelLanes level data σ seeds).getD u [] =
      (data.getD u []).take (2 ^ level.mainVars) ++ List.ofFn (seeds u) ++
        ((maskLanes γ.length (maskLists σ)).getD u [] ++
          (data.getD u []).drop (2 ^ level.mainVars)) := by
  rw [levelLanes, getD_packLanes level (by simp [hdata]) (by rw [length_maskLanes, hdata, hγ]),
    List.getD_eq_getElem (List.ofFn fun u ↦ List.ofFn (seeds u)) _ (by simp), List.getElem_ofFn,
    List.append_assoc (_ ++ _)]

/-- **A cell of a shifted lane** moves by `y_u` times the seed cell of `b`. -/
private theorem levelLanes_seedsShift_getD (hmask : level.maskLen = 2) {γ : List E}
    (hγ : γ.length = level.fold) {data : List (List E)} (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (σ : Fin (γ.length + 1) → Fin 2 → E) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E)
    (y : ℕ → E) (b : ℕ → K) (u : Fin (2 ^ level.fold)) (c : ℕ) :
    ((levelLanes level data σ (seedsShift y b seeds)).getD u []).getD c 0 =
      ((levelLanes level data σ seeds).getD u []).getD c 0 +
        y u * (seedCells level b).getD c 0 := by
  have hD := length_getD_of_forall hdataLen (show u.val < data.length by omega)
  have hM := length_getD_of_forall (length_mem_maskLanes σ)
    (show u.val < (maskLanes γ.length (maskLists σ)).length by
      rw [length_maskLanes, hγ]; omega)
  rw [levelLanes_getD hγ hdata, levelLanes_getD hγ hdata,
    show seedsShift y b seeds u = seeds u + fun e : Fin level.seedLen ↦ y u * algebraMap K E (b e)
      from rfl,
    getD_append_ofFn_add, List.length_take, List.length_append, List.length_drop, hD, hM,
    show min (2 ^ level.mainVars) (2 ^ level.mainVars + level.auxLen) = 2 ^ level.mainVars by omega,
    show 2 + (2 ^ level.mainVars + level.auxLen - 2 ^ level.mainVars) =
      level.maskLen + level.auxLen by
      omega, getD_replicate_ofFn_mul, seedCells]

/-- **The value of a shifted lane** at leaf `v` moves by `y_u` times the seed value of `b`. -/
private theorem laneValue_seedsShift {γ : List E} (hγ : γ.length = level.fold)
    {data : List (List E)} (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (σ : Fin (γ.length + 1) → Fin 2 → E) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E)
    (y : ℕ → E) (b : ℕ → K) (u : Fin (2 ^ level.fold)) (v : ℕ) :
    laneValue level ((levelLanes level data σ (seedsShift y b seeds)).getD u []) v =
      laneValue level ((levelLanes level data σ seeds).getD u []) v +
        y u * algebraMap K E (seedValue level b v) := by
  have hF : ((data.getD u []).take (2 ^ level.mainVars)).length = 2 ^ level.mainVars := by
    rw [List.length_take, length_getD_of_forall hdataLen (by omega)]
    omega
  rw [levelLanes_getD hγ hdata, levelLanes_getD hγ hdata, ← List.append_assoc,
    ← List.append_assoc, laneValue_seeds level _ _ _ hF,
    laneValue_seeds level _ _ _ hF]
  simp only [seedValue, seedPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk, seedsShift, add_mul,
    sum_add_distrib, map_sum, map_mul, mul_sum, mul_assoc, add_assoc, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- **The folded lane of a shifted level** moves by the fold weight times the seed cells of `b`. -/
private theorem foldAll_seedsShift_getD (hmask : level.maskLen = 2) {γ : List E}
    (hγ : γ.length = level.fold) {data : List (List E)} (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (σ : Fin (γ.length + 1) → Fin 2 → E) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E)
    (y : ℕ → E) (b : ℕ → K) {c : ℕ} (hc : c < level.laneLen) :
    ((foldAll γ (levelLanes level data σ (seedsShift y b seeds))).getD 0 []).getD c 0 =
      ((foldAll γ (levelLanes level data σ seeds)).getD 0 []).getD c 0 +
        foldWeight γ y * (seedCells level b).getD c 0 := by
  have hcount : ∀ s : Fin (2 ^ level.fold) → Fin level.seedLen → E,
      (levelLanes level data σ s).length = 2 ^ γ.length := fun _ ↦ by
    simp [levelLanes, packLanes, hdata, length_maskLanes, hγ]
  rw [foldAll_getD γ (length_mem_levelLanes hmask hdataLen _ _) (hcount _) hc,
    foldAll_getD γ (length_mem_levelLanes hmask hdataLen _ _) (hcount _) hc, foldWeight, sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu : u < 2 ^ level.fold := hγ ▸ mem_range.1 hu
  rw [levelLanes_seedsShift_getD hmask hγ hdata hdataLen σ seeds y b ⟨u, hu⟩]
  ring

/-- **The folded lane of a level is the same after a shift** whose fold weight is zero. -/
private theorem foldAll_seedsShift (hmask : level.maskLen = 2) {γ : List E}
    (hγ : γ.length = level.fold) {data : List (List E)} (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (σ : Fin (γ.length + 1) → Fin 2 → E) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E)
    {y : ℕ → E} (hy : foldWeight γ y = 0) (b : ℕ → K) :
    foldAll γ (levelLanes level data σ (seedsShift y b seeds)) =
      foldAll γ (levelLanes level data σ seeds) := by
  have hcount : ∀ s : Fin (2 ^ level.fold) → Fin level.seedLen → E,
      (levelLanes level data σ s).length = 2 ^ γ.length := fun _ ↦ by
    simp [levelLanes, packLanes, hdata, length_maskLanes, hγ]
  have hlen : ∀ s, ((foldAll γ (levelLanes level data σ s)).getD 0 []).length =
      level.laneLen :=
    fun s ↦ length_getD_of_forall (foldAll_length γ (length_mem_levelLanes hmask hdataLen σ s))
      (by rw [length_foldAll γ (hcount s)]; exact Nat.one_pos)
  refine List.ext_getElem (by rw [length_foldAll γ (hcount _), length_foldAll γ (hcount _)])
    fun i h₁ h₂ ↦ ?_
  obtain rfl : i = 0 := by rw [length_foldAll γ (hcount _)] at h₁; omega
  rw [← List.getD_eq_getElem _ [] h₁, ← List.getD_eq_getElem _ [] h₂]
  refine List.ext_getElem (by rw [hlen, hlen]) fun c hc₁ _ ↦ ?_
  rw [← List.getD_eq_getElem _ 0 hc₁, ← List.getD_eq_getElem _ 0 (by rwa [hlen, ← hlen]),
    foldAll_seedsShift_getD hmask hγ hdata hdataLen σ seeds y b (by rwa [hlen] at hc₁),
    hy, zero_mul, add_zero]

/-- **A shift keeps the view of a level after `0`** if its fold weight is zero and `b` vanishes at
the leaves. -/
private theorem levelView_seedsShift (hmask : level.maskLen = 2) {data weights : List (List E)}
    {γ : List E} (hγ : γ.length = level.fold) (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen)
    (eqZ betas : List E) (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin betas.length → E)) {y : ℕ → E} (hy : foldWeight γ y = 0) (b : ℕ → K)
    (hb : ∀ p ∈ queries, seedValue level b p = 0) :
    levelView level data weights γ eqZ betas queries (r.1, seedsShift y b r.2.1, r.2.2) =
      levelView level data weights γ eqZ betas queries r := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [levelView_transcript hmask hγ hdata hdataLen hweights hweightsLen,
      levelView_transcript hmask hγ hdata hdataLen hweights hweightsLen]
  · simp only [levelView]
    rw [foldAll_seedsShift hmask hγ hdata hdataLen _ _ hy]
  · funext q u
    simp only [levelView]
    rw [laneValue_seedsShift hγ hdata hdataLen, hb queries[q] (List.getElem_mem q.isLt),
      map_zero, mul_zero, add_zero]

/-- The value of a lane less `k` times a lane of the same length. -/
private theorem laneValue_ofFn_sub {n : ℕ} (f : Fin n → E) (k : E) {l : List E} (hl : l.length = n)
    (v : ℕ) :
    laneValue level (List.ofFn fun e ↦ f e - k * l.getD e 0) v =
      laneValue level (List.ofFn f) v - k * laneValue level l v := by
  simp only [laneValue, List.length_ofFn, hl, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e he ↦ ?_
  have he := mem_range.1 he
  simp [List.getD_eq_getElem?_getD, he]
  ring

/-- The value of the seed cells of `b` is the seed value of `b`. -/
private theorem laneValue_seedCells (b : ℕ → K) (v : ℕ) :
    laneValue level (seedCells level b) v =
      algebraMap K E (seedValue level b v) := by
  have h := laneValue_seeds level (List.replicate (2 ^ level.mainVars) (0 : E))
    (List.replicate (level.maskLen + level.auxLen) 0) [] (List.length_replicate ..)
    (fun e : Fin level.seedLen ↦ algebraMap K E (b e)) v
  simp only [List.append_nil] at h
  rw [seedCells, h, List.replicate_append_replicate, List.replicate_append_replicate,
    laneValue, List.length_replicate, sum_eq_zero fun i hi ↦ by
      rw [List.getD_replicate, zero_mul]; exact mem_range.1 hi, zero_add]
  simp only [seedValue, seedPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_mul,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- The seed cells of the folded weight are zero. -/
private theorem foldAll_levelWeights_seed (hmask : level.maskLen = 2) {weights : List (List E)}
    {γ : List E} (hγ : γ.length = level.fold) (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) {e : ℕ}
    (he : 2 ^ level.mainVars ≤ e) (he' : e < 2 ^ level.mainVars + level.seedLen) :
    ((foldAll γ (levelWeights level weights)).getD 0 []).getD e 0 = 0 := by
  have hWc : (levelWeights level weights).length = 2 ^ γ.length := by
    simp [levelWeights, packLanes, maskWeights, hweights, hγ]
  rw [foldAll_getD γ (length_mem_levelWeights (.inl hmask) hweightsLen) hWc
    (by simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]; omega)]
  refine sum_eq_zero fun u hu ↦ ?_
  have hu : u < 2 ^ level.fold := hγ ▸ mem_range.1 hu
  have htake : ((weights.getD u []).take (2 ^ level.mainVars)).length = 2 ^ level.mainVars := by
    rw [List.length_take, length_getD_of_forall hweightsLen (by omega)]
    omega
  rw [levelWeights, getD_packLanes level (by simp [hweights]) (by simp [maskWeights, hweights]),
    show (List.replicate (2 ^ level.fold) (List.replicate level.seedLen (0 : E))).getD u [] =
      List.replicate level.seedLen 0 from by simp [List.getD_eq_getElem?_getD, hu],
    List.getD_append _ _ _ _
      (by simp only [List.length_append, List.length_replicate, htake]; omega),
    List.getD_append _ _ _ _
      (by simp only [List.length_append, List.length_replicate, htake]; omega),
    List.getD_append_right _ _ _ _ (by omega), htake]
  simp

/-- **A shift of the seeds and of `g` keeps the mask value `μ*` and the answer `(f*, r*, s*, v*)` of
the last level**, at any fold weight. -/
private theorem lastView_baseCaseMaskShift_answer (hmask : level.maskLen = 2)
    {data weights : List (List E)} (c : LastChallenges) (hγ : c.γ.length = level.fold)
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen)
    (r : (Fin (c.γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin level.laneLen → E)) (y : ℕ → E) (b : ℕ → K) :
    (lastView level data weights c.γ c.combination c.queries
        (r.1, seedsShift y b r.2.1, baseCaseMaskShift level c y b r.2.2)).2.1 =
      (lastView level data weights c.γ c.combination c.queries r).2.1 ∧
    (lastView level data weights c.γ c.combination c.queries
        (r.1, seedsShift y b r.2.1, baseCaseMaskShift level c y b r.2.2)).2.2.1 =
      (lastView level data weights c.γ c.combination c.queries r).2.2.1 := by
  have hW := length_mem_levelWeights (.inl hmask) hweightsLen
  have hWc : (levelWeights level weights).length = 2 ^ c.γ.length := by
    simp [levelWeights, packLanes, maskWeights, hweights, hγ]
  have hWlen : ((foldAll c.γ (levelWeights level weights)).getD 0 []).length = level.laneLen :=
    length_getD_of_forall (foldAll_length _ hW) (by rw [length_foldAll _ hWc]; exact Nat.one_pos)
  simp only [lastView]
  refine ⟨?_, ?_⟩
  · have hseed := fun e (he : 2 ^ level.mainVars ≤ e)
        (he' : e < 2 ^ level.mainVars + level.seedLen) ↦
      foldAll_levelWeights_seed hmask hγ hweights hweightsLen he he'
    generalize (foldAll c.γ (levelWeights level weights)).getD 0 [] = w at hWlen hseed ⊢
    rw [dot_eq_sum_of_le (by rw [List.length_ofFn, hWlen]),
      dot_eq_sum_of_le (by rw [List.length_ofFn, hWlen])]
    simp only [List.length_ofFn]
    refine sum_congr rfl fun e he ↦ ?_
    have he : e < level.laneLen := mem_range.1 he
    rw [List.getD_eq_getElem (List.ofFn _) _ (by simpa using he),
      List.getD_eq_getElem (List.ofFn _) _ (by simpa using he), List.getElem_ofFn,
      List.getElem_ofFn, baseCaseMaskShift]
    by_cases hs : 2 ^ level.mainVars ≤ e ∧ e < 2 ^ level.mainVars + level.seedLen
    · rw [hseed e hs.1 hs.2, zero_mul, zero_mul]
    · rw [seedCells_getD b hs, mul_zero, sub_zero]
  · funext e
    simp only [baseCaseMaskShift]
    rw [foldAll_seedsShift_getD hmask hγ hdata hdataLen _ _ y b e.isLt]
    ring

/-- **A shift of the seeds and of `g` keeps the view of the last level** if `b` vanishes at
the leaves. Any fold weight. -/
private theorem lastView_baseCaseMaskShift (hmask : level.maskLen = 2)
    {data weights : List (List E)}
    (c : LastChallenges) (hγ : c.γ.length = level.fold) (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen)
    (r : (Fin (c.γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin level.laneLen → E)) (y : ℕ → E) (b : ℕ → K)
    (hb : ∀ p ∈ c.queries, seedValue level b p = 0) :
    lastView level data weights c.γ c.combination c.queries
        (r.1, seedsShift y b r.2.1, baseCaseMaskShift level c y b r.2.2) =
      lastView level data weights c.γ c.combination c.queries r := by
  have hb' : ∀ q : Fin c.queries.length, seedValue level b c.queries[q] = 0 :=
    fun q ↦ hb _ (List.getElem_mem q.isLt)
  obtain ⟨h2, h3⟩ := lastView_baseCaseMaskShift_answer hmask c hγ hdata hdataLen hweights
    hweightsLen r y b
  refine Prod.ext ?_ (Prod.ext h2 (Prod.ext h3 ?_))
  · simp only [lastView]
    rw [levelView_transcript hmask hγ hdata hdataLen hweights hweightsLen,
      levelView_transcript hmask hγ hdata hdataLen hweights hweightsLen]
  · funext q u
    simp only [lastView, levelView]
    rw [laneValue_seedsShift hγ hdata hdataLen, hb' q, map_zero, mul_zero, add_zero]

end Shift

/-! ## The shifts of the coins of the levels after `0` -/

/-- The fold challenges of the level at depth `j`. -/
def gammaAt (cs : List SwitchChallenges) (c : LastChallenges) (j : ℕ) : List E :=
  (cs.map (·.γ) ++ [c.γ]).getD j []

/-- The positions of the level at depth `j`. -/
def positionsOf (cs : List SwitchChallenges) (c : LastChallenges) (j : ℕ) : List ℕ :=
  (cs.map (·.queries) ++ [c.queries]).getD j []

/-- **The shift of the coins of the levels after `0`** at depth `j`. It moves the seeds of lane `u`
by `y_u b`, and at the last level `g` by `baseCaseMaskShift`. -/
def tailShift : (levels : List Level) → (cs : List SwitchChallenges) → (c : LastChallenges) →
    ℕ → (ℕ → E) → (ℕ → K) → TailCoins levels cs c → TailCoins levels cs c
  | [last], [], c, j, y, b, r => match j with
    | 0 => (r.1, seedsShift y b r.2.1, baseCaseMaskShift last c y b r.2.2)
    | _ + 1 => r
  | _ :: next :: more, _ :: cs, c, j, y, b, (r, t) => match j with
    | 0 => ((r.1, seedsShift y b r.2.1, r.2.2), t)
    | j + 1 => (r, tailShift (next :: more) cs c j y b t)
  | [], _, _, _, _, _, t | [_], _ :: _, _, _, _, _, t | _ :: _ :: _, [], _, _, _, _, t => t

/-- **A shift of the coins of the levels after `0` keeps their view** if its fold weight is zero
at a level that switches its code and `b` vanishes at the leaves of depth `j`. -/
theorem tailViewAt_tailShift (τ : ℕ → E) (y : ℕ → E) (b : ℕ → K) :
    ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges) (p j : ℕ),
    (∀ l ∈ levels, l.maskLen = 2) → tailAt τ levels p = (cs, c) →
    ∀ {level : Level}, levels.head? = some level → ∀ (weights data : List (List E)),
    data.length = 2 ^ level.fold →
    (∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) →
    weights.length = 2 ^ level.fold →
    (∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) →
    (j < cs.length → foldWeight (gammaAt cs c j) y = 0) →
    (∀ L ∈ levels[j]?, ∀ q ∈ positionsOf cs c j, seedValue L b q = 0) →
    ∀ t : TailCoins levels cs c,
    tailViewAt levels cs c weights data (tailShift levels cs c j y b t) =
      tailViewAt levels cs c weights data t
  | [last], [], c, p, 0, hmask, htape, level, hhead, weights, data, hdata, hdataLen, hweights,
      hweightsLen, _, hb, t => by
    cases Option.some.inj hhead
    simp only [tailAt, Prod.mk.injEq, true_and] at htape
    subst htape
    have hsW : ∀ lane ∈ scaleLanes (lastAt τ last p).epsilon weights,
        lane.length = 2 ^ last.mainVars + last.auxLen := by
      simp only [scaleLanes, List.mem_map]
      rintro _ ⟨lane, hlane, rfl⟩
      rw [List.length_map, hweightsLen lane hlane]
    exact lastView_baseCaseMaskShift (hmask last List.mem_cons_self) _
      (length_tapeValues τ _ _) hdata hdataLen (by simp [scaleLanes, hweights]) hsW t y b
      fun q hq ↦ hb last (by simp) q hq
  | [_], [], _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | level :: next :: more, ch :: cs, c, p, 0, hmask, htape, level', hhead, weights, data, hdata,
      hdataLen, hweights, hweightsLen, hy, hb, (r, t) => by
    cases Option.some.inj hhead
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, -⟩, -⟩ := htape
    have hm := hmask level List.mem_cons_self
    have hγ : (switchAt τ level p).1.γ.length = level.fold := length_tapeValues τ _ _
    have hsW : ∀ lane ∈ scaleLanes (switchAt τ level p).1.epsilon weights,
        lane.length = 2 ^ level.mainVars + level.auxLen := by
      simp only [scaleLanes, List.mem_map]
      rintro _ ⟨lane, hlane, rfl⟩
      rw [List.length_map, hweightsLen lane hlane]
    have hy : foldWeight (switchAt τ level p).1.γ y = 0 := hy (by simp)
    simp only [tailShift, tailViewAt]
    congr 1
    · exact levelView_seedsShift hm hγ hdata hdataLen (by simp [scaleLanes, hweights]) hsW
        _ _ _ r hy b fun q hq ↦ hb level (by simp) q hq
    · simp only [nextData]
      rw [foldAll_seedsShift hm hγ hdata hdataLen _ _ hy]
  | level :: next :: more, ch :: cs, c, p, j + 1, hmask, htape, level', hhead, weights, data,
      hdata, hdataLen, hweights, hweightsLen, hy, hb, (r, t) => by
    cases Option.some.inj hhead
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
    simp only [tailShift, tailViewAt]
    congr 1
    exact tailViewAt_tailShift τ y b (next :: more) cs c _ j
      (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl)) (Prod.ext htail₁ htail₂) rfl _ _
      (length_cutLanes _ _) (length_mem_cutLanes _ _) (length_cutLanes _ _)
      (length_mem_cutLanes _ _) (fun hj ↦ hy (by simpa using hj))
      (fun L hL q hq ↦ hb L (by simpa using hL) q hq) t
  | [], _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by simp at h
  | [_], _ :: _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp [tailAt] at h
  | _ :: _ :: _, [], _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp [tailAt] at h

private theorem foldWeight_neg (γ : List E) (y : ℕ → E) : foldWeight γ (-y) = -foldWeight γ y := by
  simp [foldWeight, sum_neg_distrib]

/-- **A shift keeps the law of the coins of the levels after `0`.** -/
theorem tailShift_evalDistEq (y : ℕ → E) (b : ℕ → K) :
    ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges) (j : ℕ),
    tailShift levels cs c j y b <$> tailCoins levels cs c =ᵈ tailCoins levels cs c
  | [last], [], c, 0 => by
    let g : (Fin (c.γ.length + 1) → Fin 2 → E) × (Fin (2 ^ last.fold) → Fin last.seedLen → E) ×
        (Fin last.laneLen → E) → (Fin (c.γ.length + 1) → Fin 2 → E) ×
        (Fin (2 ^ last.fold) → Fin last.seedLen → E) × (Fin last.laneLen → E) :=
      fun r ↦ (r.1, seedsShift y b r.2.1, baseCaseMaskShift last c y b r.2.2)
    have hg : Function.Bijective g := Function.bijective_iff_has_inverse.2
      ⟨fun r ↦ (r.1, seedsShift (-y) b r.2.1, baseCaseMaskShift last c (-y) b r.2.2),
        fun r ↦ Prod.ext rfl (Prod.ext (funext fun u ↦ funext fun e ↦ by
          simp only [g, seedsShift, Pi.neg_apply]; ring) (funext fun e ↦ by
          simp only [g, baseCaseMaskShift, foldWeight_neg]; ring)),
        fun r ↦ Prod.ext rfl (Prod.ext (funext fun u ↦ funext fun e ↦ by
          simp only [g, seedsShift, Pi.neg_apply]; ring) (funext fun e ↦ by
          simp only [g, baseCaseMaskShift, foldWeight_neg]; ring))⟩
    change g <$> ($ᵗ _) =ᵈ ($ᵗ ((Fin (c.γ.length + 1) → Fin 2 → E) ×
      (Fin (2 ^ last.fold) → Fin last.seedLen → E) × (Fin last.laneLen → E)))
    exact SampleableType.map_uniformSample_evalDistEq_of_bijective hg
  | [_], [], _, _ + 1 => by
    simp only [tailShift, id_map']
    exact EvalDistEq.refl _
  | level :: next :: more, ch :: cs, c, 0 => by
    let g : (Fin (ch.γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
        (Fin ch.betas.length → E) → (Fin (ch.γ.length + 1) → Fin 2 → E) ×
        (Fin (2 ^ level.fold) → Fin level.seedLen → E) × (Fin ch.betas.length → E) :=
      fun r ↦ (r.1, seedsShift y b r.2.1, r.2.2)
    have hg : Function.Bijective g := Function.bijective_iff_has_inverse.2
      ⟨fun r ↦ (r.1, seedsShift (-y) b r.2.1, r.2.2),
        fun r ↦ Prod.ext rfl (Prod.ext (funext fun u ↦ funext fun e ↦ by
          simp only [g, seedsShift, Pi.neg_apply]; ring) rfl),
        fun r ↦ Prod.ext rfl (Prod.ext (funext fun u ↦ funext fun e ↦ by
          simp only [g, seedsShift, Pi.neg_apply]; ring) rfl)⟩
    have e : tailCoins (level :: next :: more) (ch :: cs) c = ($ᵗ _) >>= fun r ↦
        (fun t ↦ (r, t)) <$> tailCoins (next :: more) cs c := by
      simp only [tailCoins, bind_pure_comp]
      rfl
    rw [map_tailCoins_cons_cons, e]
    have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hg).bind
      fun r ↦ EvalDistEq.refl ((fun t ↦ (r, t)) <$> tailCoins (next :: more) cs c)
    rw [bind_map_left] at h
    exact h
  | level :: next :: more, ch :: cs, c, j + 1 => by
    have e : tailCoins (level :: next :: more) (ch :: cs) c = ($ᵗ _) >>= fun r ↦
        (fun t ↦ (r, t)) <$> tailCoins (next :: more) cs c := by
      simp only [tailCoins, bind_pure_comp]
      rfl
    rw [map_tailCoins_cons_cons, e]
    exact (EvalDistEq.refl _).bind fun r ↦ by
      have h := (tailShift_evalDistEq y b (next :: more) cs c j).map (fun t ↦ (r, t))
      rwa [Functor.map_map] at h
  | [], _, _, _ | [_], _ :: _, _, _ | _ :: _ :: _, [], _, _ => by
    simp only [tailShift, id_map']
    exact EvalDistEq.refl _

/-- **The lanes of the level at depth `j`** from the data cells of the first of the levels and
their coins, with `g` after them at the last level, the oracle of `Model.Prover.whirLevels`. -/
def tailOracle : (levels : List Level) → (cs : List SwitchChallenges) →
    (c : LastChallenges) → List (List E) → TailCoins levels cs c → ℕ → List (List E)
  | [last], [], _, data, r, j => match j with
    | 0 => levelLanes last data r.1 r.2.1 ++ [List.ofFn r.2.2]
    | _ + 1 => []
  | level :: next :: more, ch :: cs, c, data, (r, t), j => match j with
    | 0 => levelLanes level data r.1 r.2.1
    | j + 1 =>
      tailOracle (next :: more) cs c (nextData level next data ch.γ ch.betas r) t j
  | [], _, _, _, _, _ | [_], _ :: _, _, _, _, _ | _ :: _ :: _, [], _, _, _, _ => []

/-- **The lanes of the level at depth `j` after a shift** at depth `j` move at leaf `v` by `y_u`
times the seed value of `b`, if the fold weight of the shift is zero at a level that switches its
code. -/
private theorem laneValue_tailShift (τ : ℕ → E) (y : ℕ → E) (b : ℕ → K)
    (v : ℕ) : ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges) (p j : ℕ),
    (∀ l ∈ levels, l.maskLen = 2) → tailAt τ levels p = (cs, c) →
    ∀ {level L : Level}, levels.head? = some level → levels[j]? = some L →
    ∀ (data : List (List E)),
    data.length = 2 ^ level.fold →
    (∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) →
    (j < cs.length → foldWeight (gammaAt cs c j) y = 0) →
    ∀ (t : TailCoins levels cs c) (u : Fin (2 ^ L.fold)),
    laneValue L
        ((tailOracle levels cs c data (tailShift levels cs c j y b t) j).getD u []) v =
      laneValue L ((tailOracle levels cs c data t j).getD u []) v +
        y u * algebraMap K E (seedValue L b v)
  | [last], [], c, p, 0, hmask, htape, level, L, hhead, hL, data, hdata, hdataLen, _, t, u => by
    cases Option.some.inj hhead
    cases Option.some.inj hL
    simp only [tailAt, Prod.mk.injEq, true_and] at htape
    subst htape
    have hγ : (lastAt τ last p).γ.length = last.fold := length_tapeValues τ _ _
    have hl : ∀ s : Fin (2 ^ last.fold) → Fin last.seedLen → E,
        u < (levelLanes last data t.1 s).length := fun _ ↦ by
      simp [levelLanes, packLanes, hdata, length_maskLanes, hγ]
    simp only [tailOracle, tailShift]
    rw [List.getD_append _ _ _ _ (hl _), List.getD_append _ _ _ _ (hl _)]
    exact laneValue_seedsShift hγ hdata hdataLen _ _ y b u v
  | level :: next :: more, ch :: cs, c, p, 0, hmask, htape, level', L, hhead, hL, data, hdata,
      hdataLen, _, (r, t), u => by
    cases Option.some.inj hhead
    cases Option.some.inj hL
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, -⟩, -⟩ := htape
    have hγ : (switchAt τ level p).1.γ.length = level.fold := length_tapeValues τ _ _
    simp only [tailOracle, tailShift]
    exact laneValue_seedsShift hγ hdata hdataLen _ _ y b u v
  | level :: next :: more, ch :: cs, c, p, j + 1, hmask, htape, level', L, hhead, hL, data, hdata,
      hdataLen, hy, (r, t), u => by
    cases Option.some.inj hhead
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
    simp only [tailOracle, tailShift]
    exact laneValue_tailShift τ y b v (next :: more) cs c _ j
      (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl)) (Prod.ext htail₁ htail₂) rfl hL _
      (length_cutLanes _ _) (length_mem_cutLanes _ _) (fun hj ↦ hy (by simpa using hj)) t u
  | [_], [], _, _, _ + 1, _, _, _, _, _, hL, _, _, _, _, _, _ => by simp at hL
  | [], _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | [_], _ :: _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [tailAt] at h
  | _ :: _ :: _, [], _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [tailAt] at h

/-- **The values of the lanes of a level at a zero of the seed vector** are the same after a shift
of the seeds. -/
private theorem map_laneValue_levelLanes_seedsShift {level : Level}
    {γ : List E} (hγ : γ.length = level.fold) {data : List (List E)}
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (σ : Fin (γ.length + 1) → Fin 2 → E) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E)
    (y : ℕ → E) (b : ℕ → K) (v : ℕ) (hb : seedValue level b v = 0) :
    (levelLanes level data σ (seedsShift y b seeds)).map (laneValue level · v) =
      (levelLanes level data σ seeds).map (laneValue level · v) := by
  have hlen : ∀ s : Fin (2 ^ level.fold) → Fin level.seedLen → E,
      (levelLanes level data σ s).length = 2 ^ level.fold := fun _ ↦ by
    simp [levelLanes, packLanes, hdata, length_maskLanes, hγ]
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ ↦ ?_
  have hi : i < 2 ^ level.fold := by simpa [hlen] using h₁
  have h := laneValue_seedsShift hγ hdata hdataLen σ seeds y b ⟨i, hi⟩ v
  rw [hb, map_zero, mul_zero, add_zero] at h
  simpa [List.getD_eq_getElem?_getD, hlen, hi] using h

/-- **The values of the lanes of the level at depth `j` at a zero of the seed vector** are the same
after a shift at depth `j`, the lane `g` of the last level included. -/
private theorem map_laneValue_tailShift (τ : ℕ → E) (y : ℕ → E) (b : ℕ → K)
    (v : ℕ) : ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges) (p j : ℕ),
    (∀ l ∈ levels, l.maskLen = 2) → tailAt τ levels p = (cs, c) →
    ∀ {level L : Level}, levels.head? = some level → levels[j]? = some L →
    ∀ (data : List (List E)),
    data.length = 2 ^ level.fold →
    (∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) →
    seedValue L b v = 0 → ∀ (t : TailCoins levels cs c),
    (tailOracle levels cs c data (tailShift levels cs c j y b t) j).map
        (laneValue L · v) =
      (tailOracle levels cs c data t j).map (laneValue L · v)
  | [last], [], c, p, 0, hmask, htape, level, L, hhead, hL, data, hdata, hdataLen, hb, t => by
    cases Option.some.inj hhead
    cases Option.some.inj hL
    simp only [tailAt, Prod.mk.injEq, true_and] at htape
    subst htape
    have hγ : (lastAt τ last p).γ.length = last.fold := length_tapeValues τ _ _
    simp only [tailOracle, tailShift, List.map_append, List.map_cons, List.map_nil]
    rw [map_laneValue_levelLanes_seedsShift hγ hdata hdataLen _ _ y b v hb,
      show baseCaseMaskShift last (lastAt τ last p) y b t.2.2 = fun e ↦ t.2.2 e -
        ((lastAt τ last p).combination * foldWeight (lastAt τ last p).γ y) *
          (seedCells last b).getD e 0 from rfl,
      laneValue_ofFn_sub _ _ (length_seedCells last b), laneValue_seedCells, hb,
      map_zero, mul_zero, sub_zero]
  | level :: next :: more, ch :: cs, c, p, 0, hmask, htape, level', L, hhead, hL, data,
      hdata, hdataLen, hb, (r, t) => by
    cases Option.some.inj hhead
    cases Option.some.inj hL
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, -⟩, -⟩ := htape
    have hγ : (switchAt τ level p).1.γ.length = level.fold := length_tapeValues τ _ _
    simp only [tailOracle, tailShift]
    exact map_laneValue_levelLanes_seedsShift hγ hdata hdataLen _ _ y b v hb
  | level :: next :: more, ch :: cs, c, p, j + 1, hmask, htape, level', L, hhead, hL, data,
      hdata, hdataLen, hb, (r, t) => by
    cases Option.some.inj hhead
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
    simp only [tailOracle, tailShift]
    exact map_laneValue_tailShift τ y b v (next :: more) cs c _ j
      (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl)) (Prod.ext htail₁ htail₂) rfl hL _
      (length_cutLanes _ _) (length_mem_cutLanes _ _) hb t
  | [_], [], _, _, _ + 1, _, _, _, _, _, hL, _, _, _, _, _ => by simp at hL
  | [], _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | [_], _ :: _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by simp [tailAt] at h
  | _ :: _ :: _, [], _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by simp [tailAt] at h

/-- **The oracle of a level before depth `j`** is the same after a shift at depth `j`. -/
private theorem tailOracle_tailShift_of_lt (y : ℕ → E) (b : ℕ → K) :
    ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges)
    (data : List (List E)) (j k : ℕ), k < j → ∀ t : TailCoins levels cs c,
    tailOracle levels cs c data (tailShift levels cs c j y b t) k =
      tailOracle levels cs c data t k
  | [_], [], _, _, _ + 1, _, _, _ => rfl
  | _ :: _ :: _, _ :: _, _, _, _ + 1, 0, _, (_, _) => rfl
  | _ :: next :: more, _ :: cs, c, _, j + 1, k + 1, h, (_, t) =>
    tailOracle_tailShift_of_lt y b (next :: more) cs c _ j k (by omega) t
  | [_], [], _, _, 0, _, h, _ | _ :: _ :: _, _ :: _, _, _, 0, _, h, _ => by omega
  | [], _, _, _, _, _, _, _ | [_], _ :: _, _, _, _, _, _, _ | _ :: _ :: _, [], _, _, _, _, _, _ =>
    rfl

/-- A vector over the lanes of a level, `0` after them. -/
def extendLanes {F : ℕ} (y : Fin (2 ^ F) → E) (u : ℕ) : E :=
  if h : u < 2 ^ F then y ⟨u, h⟩ else 0

/-- **The fold weight of a vector over the lanes**, `Σ_u eq(γ, u) y_u`. -/
def laneWeight (γ : List E) (F : ℕ) : (Fin (2 ^ F) → E) →+ E where
  toFun y := foldWeight γ (extendLanes y)
  map_zero' := by simp [foldWeight, extendLanes]
  map_add' y y' := by
    simp only [foldWeight, extendLanes, ← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp

/-- **The shifts at depth `j`**, all vectors over the lanes at the last level and those with fold
weight zero at a level that switches its code. -/
abbrev TailKernel (cs : List SwitchChallenges) (c : LastChallenges) (j F : ℕ) : Type :=
  {y : Fin (2 ^ F) → E // j < cs.length → laneWeight (gammaAt cs c j) F y = 0}

/-- **The shifts at depth `j` number at least `|E|^(2^l - 1)`**, and `|E|^(2^l)` at the last
level. -/
private theorem card_pow_le_card_tailKernel (cs : List SwitchChallenges) (c : LastChallenges)
    (j F : ℕ) : Fintype.card E ^ 2 ^ F ≤
      Fintype.card (TailKernel cs c j F) * Fintype.card E ^ (if j < cs.length then 1 else 0) := by
  classical
  by_cases hj : j < cs.length
  · have h := card_le_card_ker_mul (laneWeight (gammaAt cs c j) F)
    rw [Fintype.card_fun, Fintype.card_fin, ← Fintype.card_subtype] at h
    rw [Fintype.card_congr (Equiv.subtypeEquivRight
      (q := fun y ↦ laneWeight (gammaAt cs c j) F y = 0) fun y ↦ by simp [hj])]
    simpa [hj] using h
  · simp only [hj, ↓reduceIte, pow_zero, mul_one]
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun y h ↦ absurd h hj), Fintype.card_fun,
      Fintype.card_fin]

/-- The coins of the view with the coins of the levels after `0` shifted at depth `j`. -/
def tailShiftCoins {level next : Level} {more : List Level}
    {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges} (j : ℕ) (y : ℕ → E)
    (b : ℕ → K) (z : Level0Coins level ch × TailCoins (next :: more) cs c) :
    Level0Coins level ch × TailCoins (next :: more) cs c :=
  (z.1, tailShift (next :: more) cs c j y b z.2)

private theorem tailShiftCoins_evalDistEq {level next : Level}
    {more : List Level} {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges}
    (j : ℕ) (y : ℕ → E) (b : ℕ → K) :
    tailShiftCoins j y b <$> viewCoins level next more ch cs c =ᵈ
      viewCoins level next more ch cs c := by
  simp only [viewCoins, map_bind, bind_pure_comp, Functor.map_map]
  refine (EvalDistEq.refl _).bind fun r ↦ ?_
  have h := (tailShift_evalDistEq y b (next :: more) cs c j).map (fun t ↦ (r, t))
  rw [Functor.map_map] at h
  exact h

/-- **The values of the lanes at depth `j` at a leaf given an event of the coins** ([CFW26] Lemma
B.1 at a level after `0`). If the event `A` of the coins of the view and the target `W` are kept by
each shift at depth `j` along a seed vector `b` whose value is `1` at the leaf `v`, the values of
the lanes at `v` are `W` and `A` holds at most a `|E|^s / |E|^(2^l)` share of `A`, `s = 1` at a
level that switches its code and `0` at the last. -/
private theorem prEvent_tailValues_mul_le (τ : ℕ → E)
    {level next L : Level} {more : List Level} (hmask : ∀ l ∈ next :: more, l.maskLen = 2)
    {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges} {p j : ℕ}
    (htape : tailAt τ (next :: more) p = (cs, c)) (hL : (next :: more)[j]? = some L)
    (D : Level0Coins level ch → List (List E)) (hD : ∀ r, (D r).length = 2 ^ next.fold)
    (hDlen : ∀ r, ∀ lane ∈ D r, lane.length = 2 ^ next.mainVars + next.auxLen)
    (b : ℕ → K) {v : ℕ} (hb : seedValue L b v = 1)
    (A : Level0Coins level ch × TailCoins (next :: more) cs c → Prop)
    (hA : ∀ (y : TailKernel cs c j L.fold) z, A (tailShiftCoins j (extendLanes y.1) b z) ↔ A z)
    (W : Level0Coins level ch × TailCoins (next :: more) cs c → Fin (2 ^ L.fold) → E)
    (hW : ∀ (y : TailKernel cs c j L.fold) z, W (tailShiftCoins j (extendLanes y.1) b z) = W z) :
    Pr{let z ← viewCoins level next more ch cs c}[A z ∧ (fun u : Fin (2 ^ L.fold) ↦
        laneValue L ((tailOracle (next :: more) cs c (D z.1) z.2 j).getD u []) v) =
          W z] * ((Fintype.card E ^ 2 ^ L.fold : ℕ) : ℝ≥0∞) ≤
      Pr{let z ← viewCoins level next more ch cs c}[A z] *
        ((Fintype.card E ^ (if j < cs.length then 1 else 0) : ℕ) : ℝ≥0∞) := by
  have h := prEvent_and_mul_card_le _ A (fun z (u : Fin (2 ^ L.fold)) ↦
      laneValue L ((tailOracle (next :: more) cs c (D z.1) z.2 j).getD u []) v) W
    (Subtype.val_injective (p := fun y : Fin (2 ^ L.fold) → E ↦
      j < cs.length → laneWeight (gammaAt cs c j) L.fold y = 0))
    (fun y ↦ tailShiftCoins j (extendLanes y.1) b) (fun y ↦ tailShiftCoins_evalDistEq j _ b) hA
    hW fun y z ↦ funext fun u ↦ by
      simp only [tailShiftCoins, Pi.add_apply]
      rw [laneValue_tailShift τ _ b v (next :: more) cs c p j hmask htape rfl hL (D z.1)
        (hD _) (hDlen _) y.2 z.2 u, hb, map_one, mul_one]
      simp [extendLanes]
  calc _ ≤ Pr{let z ← viewCoins level next more ch cs c}[A z ∧ (fun u : Fin (2 ^ L.fold) ↦
          laneValue L ((tailOracle (next :: more) cs c (D z.1) z.2 j).getD u [])
            v) = W z] *
          ((Fintype.card (TailKernel cs c j L.fold) : ℝ≥0∞) *
            ((Fintype.card E ^ (if j < cs.length then 1 else 0) : ℕ) : ℝ≥0∞)) := by
        gcongr
        exact_mod_cast card_pow_le_card_tailKernel cs c j L.fold
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr

/-! ## The leaves of the levels after `0` -/

/-- **The oracle of the level `j + 1`** that `Model.Prover.whirLevels` commits, from the folded lane
`lane` of the first level, the fold challenges `gs` of the levels after it and the coins. It is the
lanes of the next message `lane ++ r_ood`, with `g` after them at the last level. -/
def oracleLanes : List Level → List (List E) → List SwitchRandomness →
    List E → ℕ → List (List E)
  | _ :: next :: more, gs, r :: coins, lane, j => match j, gs with
    | 0, _ => Model.Prover.levelLanes next (lane ++ r.pad).toArray r.nextRandomness ++
      if r.baseCaseMask = [] then [] else [r.baseCaseMask]
    | j + 1, g :: gs => oracleLanes (next :: more) gs coins
      ((foldAll g
        (Model.Prover.levelLanes next (lane ++ r.pad).toArray r.nextRandomness)).getD 0 []) j
    | _ + 1, [] => []
  | [], _, _, _, _ | [_], _, _, _, _ | _ :: _ :: _, _, [], _, _ => []

/-- The fold challenges of the levels after `0`. -/
def tailGammas (cs : List SwitchChallenges) (c : LastChallenges) : List (List E) :=
  cs.map (·.γ) ++ [c.γ]

/-- **The oracle of `Model.Prover.whirLevels` is `tailOracle`** at the coins of the view. -/
theorem oracleLanes_levelsCoins (τ : ℕ → E) (level next : Level) :
    ∀ (more : List Level) (cs : List SwitchChallenges) (c : LastChallenges) (p : ℕ),
    tailAt τ (next :: more) p = (cs, c) →
    ∀ (θ lane : List E) (t : TailCoins (next :: more) cs c) (j : ℕ),
    oracleLanes (level :: next :: more) (tailGammas cs c)
        (levelsCoins (next :: more) cs c θ t) lane j =
      tailOracle (next :: more) cs c (cutLanes next (lane ++ θ)) t j
  | [], [], c, p, htape, θ, lane, r, j => by
    simp only [tailAt, Prod.mk.injEq, true_and] at htape
    subst htape
    have hγ : (lastAt τ next p).γ.length = next.fold := length_tapeValues τ _ _
    have hd : next.laneLen ≠ 0 := by simp [Level.laneLen]
    cases j with
    | zero =>
      simp only [levelsCoins, oracleLanes, tailOracle, List.ofFn_eq_nil_iff, hd, ↓reduceIte]
      rw [levelLanes_eq next hγ]
    | succ j => rfl
  | m :: more, ch :: cs, c, p, htape, θ, lane, (r, t), j => by
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
    have hγ : (switchAt τ next p).1.γ.length = next.fold := length_tapeValues τ _ _
    cases j with
    | zero =>
      simp only [levelsCoins, oracleLanes, tailOracle, ↓reduceIte, List.append_nil]
      rw [levelLanes_eq next hγ]
    | succ j =>
      simp only [levelsCoins, oracleLanes, tailGammas, List.map_cons, List.cons_append,
        tailOracle]
      rw [levelLanes_eq next hγ]
      exact oracleLanes_levelsCoins τ next m more cs c _ (Prod.ext htail₁ htail₂) _ _ t j
  | [], _ :: _, _, _, h, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _ => by simp [tailAt] at h

/-- **The leaves of depth `j` on a tape** are those that `positionsAt` reads for its level. -/
theorem positionsOf_tailAt (τ : ℕ → E) : ∀ (levels : List Level) (p j : ℕ) {L : Level},
    levels[j]? = some L → ∃ p', positionsOf (tailAt τ levels p).1 (tailAt τ levels p).2 j =
      positionsAt τ L p'
  | [last], p, 0, L, hL => by
    cases Option.some.inj hL
    exact ⟨_, rfl⟩
  | level :: next :: more, p, 0, L, hL => by
    cases Option.some.inj hL
    exact ⟨_, rfl⟩
  | level :: next :: more, p, j + 1, L, hL => by
    obtain ⟨p', h⟩ := positionsOf_tailAt τ (next :: more) (switchAt τ level p).2 j hL
    exact ⟨p', h⟩
  | [_], _, _ + 1, _, hL | [], _, _, _, hL => by simp at hL

/-- **The leaf at `v` of the level `j + 1`** of the honest coins `x` at the challenges `chals` of
the levels from `0`, the values at `v` of the lanes of its oracle, `L` the level. -/
def tailLeaf (shape : Shape) (levels : List Level)
    (chals : List SwitchChallenges × LastChallenges) (words : Vector K (2 ^ shape.n))
    (x : LaneRandomness K × List SwitchRandomness) (j : ℕ) (L : Level) (v : ℕ) : List E :=
  match levels, chals.1 with
  | level :: next :: more, ch :: cs =>
    (oracleLanes (level :: next :: more) (tailGammas cs chals.2) x.2
      ((foldAll ch.γ ((Model.Prover.levelLanes level words.toArray x.1).map (·.map ofK))).getD 0 [])
        j).map
      fun lane ↦ laneValue L lane v
  | _, _ => []

/-- **The leaf of a level before depth `j`** is the same after a shift at depth `j`: the shift
moves only the coins of that level. A leaf of level `0` (`level0Word`) reads no coin of the levels
after `0`. -/
theorem tailLeaf_tailShift_of_lt (τ : ℕ → E) {shape : Shape}
    {level next : Level} {more : List Level} {ch : SwitchChallenges}
    {cs : List SwitchChallenges} {c : LastChallenges} {p : ℕ}
    (htape : tailAt τ (next :: more) p = (cs, c)) (words : Vector K (2 ^ shape.n))
    (x : LaneRandomness K) (θ : List E) (t : TailCoins (next :: more) cs c) (y : ℕ → E)
    (b : ℕ → K) {j k : ℕ} (hk : k < j) (L : Level) (v : ℕ) :
    tailLeaf shape (level :: next :: more) (ch :: cs, c) words
        (x, levelsCoins (next :: more) cs c θ (tailShift (next :: more) cs c j y b t)) k L v =
      tailLeaf shape (level :: next :: more) (ch :: cs, c) words
        (x, levelsCoins (next :: more) cs c θ t) k L v := by
  simp only [tailLeaf, oracleLanes_levelsCoins τ level next more cs c p htape,
    tailOracle_tailShift_of_lt y b _ cs c _ j k hk]

/-- A bound `X |E|^R ≤ Y |E|^s` with `s ≤ R` is `X ≤ Y |E|^-(R - s)`. -/
private theorem le_mul_inv_of_mul_card_pow_le {X Y : ℝ≥0∞} {R s : ℕ} (hs : s ≤ R)
    (h : X * ((Fintype.card E ^ R : ℕ) : ℝ≥0∞) ≤ Y * ((Fintype.card E ^ s : ℕ) : ℝ≥0∞)) :
    X ≤ Y * ((Fintype.card E ^ (R - s) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hE : (0 : ℝ≥0∞) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hd : ((Fintype.card E ^ s : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hd' : ((Fintype.card E ^ s : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl (ENNReal.natCast_ne_top _))]
  refine (ENNReal.mul_le_mul_iff_left hd hd').1 ?_
  rwa [mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hs]

/-! ## The committed words of the levels after `0` -/

/-- **The words that the run commits**, as `causalRun` runs, each with the history at its
commitment, in order. -/
def causalCommits {α β : Type} (chal : List Ev → E) :
    Script α → PcsProgram β → Commits → List Ev → List (List Ev × Word)
  | .send x k, .read k', cs, h => causalCommits chal k (k' x) cs (h ++ [Ev.read x])
  | .sample k, .sample k', cs, h =>
    causalCommits chal (k (chal h)) (k' (chal h)) cs (h ++ [Ev.sample (chal h)])
  | .grind k, .grind _ k', cs, h => causalCommits chal k k' cs h
  | .commit W k, .commit ht w _ k', cs, h =>
    (h, W) :: causalCommits chal k k' (cs ++ [(ht, w, W)]) h
  | .query k, .query i ps _ k', cs, h => match answerOf cs i ps with
    | some rows => causalCommits chal (k rows) (k' rows) cs (h ++ [Ev.query rows])
    | none => []
  | _, _, _, _ => []

/-- A commitment follows the history before it and precedes the history of the run. -/
theorem prefix_of_mem_causalCommits {α β : Type} (chal : List Ev → E) :
    ∀ (S : Script α) (P : PcsProgram β) (cs : Commits) (h : List Ev) {g : List Ev}
    {W : Word}, (g, W) ∈ causalCommits chal S P cs h → h <+: g ∧ g <+: (causalRun chal S P cs h).1
  | .ret _, P, _, _, _, _, hg => by cases P <;> simp [causalCommits] at hg
  | .send x k, P, cs, h, _, _, hg => by
    cases P <;> simp only [causalCommits, List.not_mem_nil] at hg
    obtain ⟨h1, h2⟩ := prefix_of_mem_causalCommits chal k _ cs _ hg
    exact ⟨(List.prefix_append _ _).trans h1, h2⟩
  | .sample k, P, cs, h, _, _, hg => by
    cases P <;> simp only [causalCommits, List.not_mem_nil] at hg
    obtain ⟨h1, h2⟩ := prefix_of_mem_causalCommits chal _ _ cs _ hg
    exact ⟨(List.prefix_append _ _).trans h1, h2⟩
  | .grind k, P, cs, h, _, _, hg => by
    cases P <;> simp only [causalCommits, List.not_mem_nil] at hg
    exact prefix_of_mem_causalCommits chal k _ cs h hg
  | .commit _ k, P, cs, h, _, _, hg => by
    cases P <;> simp only [causalCommits, List.not_mem_nil, List.mem_cons, Prod.mk.injEq] at hg
    rcases hg with ⟨rfl, -⟩ | hg
    · exact ⟨List.prefix_refl _, prefix_causalRun chal k _ _ _⟩
    · exact prefix_of_mem_causalCommits chal k _ _ h hg
  | .query k, P, cs, h, _, _, hg => by
    cases P <;> simp only [causalCommits, List.not_mem_nil] at hg
    simp only [causalRun]
    split at hg
    · next lanes hlanes =>
      simp only [hlanes]
      obtain ⟨h1, h2⟩ := prefix_of_mem_causalCommits chal _ _ cs _ hg
      exact ⟨(List.prefix_append _ _).trans h1, h2⟩
    · simp at hg

/-- **The commitments of a run read the machine only at the prefixes of its history** that a
challenge follows. -/
private theorem causalCommits_congr {α β : Type} (chal chal' : List Ev → E) :
    ∀ (S : Script α) (P : PcsProgram β) (cs : Commits) (h : List Ev),
    (∀ g c, g ++ [Ev.sample c] <+: (causalRun chal S P cs h).1 → chal g = chal' g) →
    causalCommits chal S P cs h = causalCommits chal' S P cs h
  | .ret _, P, _, _, _ => by cases P <;> rfl
  | .send x k, P, cs, h, hc => by
    cases P <;> simp only [causalCommits]
    exact causalCommits_congr chal chal' k _ cs _ hc
  | .sample k, P, cs, h, hc => by
    cases P with
    | sample k' =>
      have e : chal h = chal' h := hc h (chal h) (prefix_causalRun chal _ _ cs _)
      simp only [causalCommits]
      rw [← e]
      exact causalCommits_congr chal chal' _ _ cs _ hc
    | _ => rfl
  | .grind k, P, cs, h, hc => by
    cases P <;> simp only [causalCommits]
    exact causalCommits_congr chal chal' k _ cs h hc
  | .commit _ k, P, cs, h, hc => by
    cases P <;> simp only [causalCommits]
    rw [causalCommits_congr chal chal' k _ _ h hc]
  | .query k, P, cs, h, hc => by
    cases P with
    | query i ps f k' =>
      simp only [causalRun] at hc
      simp only [causalCommits]
      split
      · next lanes hlanes =>
        simp only [hlanes] at hc
        exact causalCommits_congr chal chal' _ _ cs _ hc
      · rfl
    | _ => rfl

variable {α β : Type} (chal : List Ev → E) in
/-- A program that returns `f` of its value commits the same words. -/
private theorem causalCommits_bind_ret {γ : Type} (f : β → γ) : ∀ (S : Script α)
    (P : PcsProgram β) (cs : Commits) (h : List Ev),
    causalCommits chal S (P.bind fun b ↦ .ret (f b)) cs h = causalCommits chal S P cs h
  | .ret _, P, _, _ => by cases P <;> rfl
  | .send x k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalCommits]
    exact causalCommits_bind_ret f k _ cs _
  | .sample k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalCommits]
    exact causalCommits_bind_ret f _ _ cs _
  | .grind k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalCommits]
    exact causalCommits_bind_ret f k _ cs _
  | .commit _ k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalCommits]
    rw [causalCommits_bind_ret f k _ _ _]
  | .query k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalCommits]
    split
    · exact causalCommits_bind_ret f _ _ cs _
    · rfl

section Steps

variable (τ : ℕ → E) {γ δ : Type}

private theorem causalCommits_sampleN (cs : Commits) : ∀ (n : ℕ) (h : List Ev)
    (F : List E → Script γ) (G : List E → PcsProgram δ),
    causalCommits (onTape τ) ((Script.sampleN n).bind F)
      ((PcsProgram.lift (VerifierProgram.sampleChallenges n)).bind G) cs h =
      causalCommits (onTape τ) (F (tapeValues τ (sampleCount h) n))
        (G (tapeValues τ (sampleCount h) n)) cs (h ++ tapeEvents τ (sampleCount h) n)
  | 0, h, _, _ => by
    simp only [tapeValues, List.range_zero, List.map_nil, tapeEvents, List.append_nil]
    rfl
  | n + 1, h, F, G => by
    simp only [Script.sampleN, VerifierProgram.sampleChallenges, Script.bind_eq,
      VerifierProgram.bind_eq, Script.bind_assoc, Script.sampleE,
      VerifierProgram.sampleChallenge, Script.bind, PcsProgram.bind, causalCommits,
      Script.pure_eq, VerifierProgram.pure_eq, lift_bind, pcsBind_assoc, PcsProgram.lift]
    rw [causalCommits_sampleN cs n]
    simp only [onTape, sampleCount_append, sampleCount, tapeEvents_succ, tapeValues_succ,
      List.append_assoc, List.cons_append, List.nil_append, Nat.zero_add]

private theorem causalCommits_grindBits (bits : ℕ) (F : Unit → Script γ)
    (G : Unit → PcsProgram δ) (cs : Commits) (h : List Ev) :
    causalCommits (onTape τ) ((Script.grindBits bits).bind F)
      ((PcsProgram.lift (VerifierProgram.grindProofOfWork bits)).bind G) cs h =
      causalCommits (onTape τ) (F ()) (G ()) cs h := by
  by_cases hb : bits = 0 <;>
    simp [Script.grindBits, VerifierProgram.grindProofOfWork, hb, Script.bind,
      PcsProgram.bind, causalCommits, PcsProgram.lift]

private theorem causalCommits_follow {β : Type} [Inhabited β] (F : β → Script γ)
    (G : β → PcsProgram δ) (cs : Commits) : ∀ (Q : VerifierProgram β) (h : List Ev)
    {b : β} {m : ℕ}, onCoins τ Q (sampleCount h) = some (b, m) →
    causalCommits (onTape τ) ((Script.follow Q).bind F) ((PcsProgram.lift Q).bind G) cs h =
      causalCommits (onTape τ) (F b) (G b) cs (h ++ tapeEvents τ (sampleCount h) m)
  | .ret _, h, _, _, e => by
    simp only [onCoins, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [PcsProgram.lift, tapeEvents, List.range_zero, List.map_nil, List.append_nil]
    rfl
  | .sample k, h, _, _, e => by
    simp only [onCoins, Option.map_eq_some_iff] at e
    obtain ⟨⟨b, m⟩, e, he⟩ := e
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have ih := causalCommits_follow F G cs (k (τ (sampleCount h)))
      (h ++ [Ev.sample (τ (sampleCount h))]) (by simpa [sampleCount_append, sampleCount] using e)
    simp only [Script.follow, Script.bind, PcsProgram.lift, PcsProgram.bind, causalCommits, onTape]
    rw [ih]
    simp [sampleCount_append, sampleCount, tapeEvents_succ]
  | .grind _ k, h, _, _, e => causalCommits_follow F G cs k h e
  | .fail, _, _, _, e | .read _, _, _, _, e | .commit _ _ _ _, _, _, _, e
  | .query _ _ _, _, _, _, e => by simp [onCoins] at e

private theorem causalCommits_laneSumcheck (cs : Commits) :
    ∀ (k : ℕ) (W M : List (List E)) (claim : E)
    (h : List Ev) (F : List E × Array E × Array E → Script γ) (G : List E × E → PcsProgram δ),
    causalCommits (onTape τ) ((laneSumcheck k W M).bind F)
      ((PcsProgram.lift (sumcheck claim 3 (List.replicate k none))).bind G) cs h =
      causalCommits (onTape τ)
        (F (tapeValues τ (sampleCount h) k, cellMajor (foldAll (tapeValues τ (sampleCount h) k) W),
          cellMajor (foldAll (tapeValues τ (sampleCount h) k) M)))
        (G (tapeValues τ (sampleCount h) k, roundClaim claim
          (laneRounds (tapeValues τ (sampleCount h) k) W M) (tapeValues τ (sampleCount h) k))) cs
        (h ++ roundEvents (laneRounds (tapeValues τ (sampleCount h) k) W M)
          (tapeValues τ (sampleCount h) k))
  | 0, W, M, claim, h, F, G => by
    simp [laneSumcheck, sumcheck, tapeValues, roundEvents, foldAll, laneRounds, roundClaim,
      PcsProgram.lift, PcsProgram.bind]
  | k + 1, W, M, claim, h, F, G => by
    simp only [laneSumcheck, sumcheck, List.replicate_succ, Script.bind_assoc,
      VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      sumcheckRoundPoly, VerifierProgram.readScalars, VerifierProgram.readScalar,
      VerifierProgram.sampleChallenge, Script.sendList, Script.sampleE, Script.bind,
      PcsProgram.bind, causalCommits, lift_bind,
      pcsBind_assoc, PcsProgram.lift, PcsProgram.bind]
    have hp : polyEval [(laneRound W M).1, claim + sumE [(laneRound W M).2], (laneRound W M).2]
        (τ (sampleCount h)) = (laneRound W M).1 + (claim + (laneRound W M).2) * τ (sampleCount h) +
          (laneRound W M).2 * τ (sampleCount h) ^ 2 := by
      simp only [polyEval, sumE, List.foldr, List.foldl]
      ring
    simp only [onTape, sampleCount_append, sampleCount]
    rw [causalCommits_laneSumcheck cs k]
    simp only [tapeValues_succ, foldAll, laneRounds, roundClaim, roundEvents, List.zip_cons_cons,
      List.flatMap_cons, sampleCount_append, sampleCount, List.append_assoc, List.cons_append,
      List.nil_append, List.foldl_cons, Nat.add_zero, Nat.zero_add, hp]

private theorem causalCommits_sendE (x : E) (F : Unit → Script γ) (G : E → PcsProgram δ)
    (cs : Commits) (h : List Ev) :
    causalCommits (onTape τ) ((Script.sendE x).bind F)
      ((PcsProgram.lift VerifierProgram.readScalar).bind G) cs h =
      causalCommits (onTape τ) (F ()) (G x) cs (h ++ [Ev.read x]) := rfl

private theorem causalCommits_sampleE (F : E → Script γ) (G : E → PcsProgram δ) (cs : Commits)
    (h : List Ev) :
    causalCommits (onTape τ) (Script.sampleE.bind F)
      ((PcsProgram.lift VerifierProgram.sampleChallenge).bind G) cs h =
      causalCommits (onTape τ) (F (τ (sampleCount h))) (G (τ (sampleCount h))) cs
        (h ++ [Ev.sample (τ (sampleCount h))]) := rfl

private theorem causalCommits_rounds (level : Level) {lanes : List (List E)} {L : ℕ}
    (hlanes : ∀ lane ∈ lanes, lane.length = L) (hcount : lanes.length = 2 ^ level.fold)
    (weightsOf : E → List (List E)) (claim : E → E) (F : Array E × Array E → Script γ)
    (G : E → E → List E × E → PcsProgram δ) (cs : Commits) (h : List Ev)
    (hW : ∀ lane ∈ roundWeights level weightsOf (τ (sampleCount h)), lane.length = L)
    (hWc : (roundWeights level weightsOf (τ (sampleCount h))).length = 2 ^ level.fold) :
    causalCommits (onTape τ) ((Prover.sumcheckRounds level lanes weightsOf).bind F)
      ((PcsProgram.lift VerifierProgram.readScalar).bind fun m ↦
        (PcsProgram.lift VerifierProgram.sampleChallenge).bind fun e ↦
          (PcsProgram.lift (sumcheck (m + e * claim e) 3 (List.replicate level.fold none))).bind
            (G m e)) cs h =
      causalCommits (onTape τ)
        (F (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold)
            (roundWeights level weightsOf (τ (sampleCount h)))),
          cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold) lanes)))
        (G (roundMaskSum level lanes) (τ (sampleCount h))
          (tapeValues τ (sampleCount h + 1) level.fold,
            roundClaim (roundMaskSum level lanes + τ (sampleCount h) * claim (τ (sampleCount h)))
              (laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
                (roundWeights level weightsOf (τ (sampleCount h))) lanes)
              (tapeValues τ (sampleCount h + 1) level.fold))) cs
        (h ++ [Ev.read (roundMaskSum level lanes), Ev.sample (τ (sampleCount h))] ++
          roundEvents (laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
            (roundWeights level weightsOf (τ (sampleCount h))) lanes)
            (tapeValues τ (sampleCount h + 1) level.fold)) := by
  simp only [Prover.sumcheckRounds, foldRoundsA, Script.bind_eq, Script.bind_assoc]
  rw [causalCommits_sendE, ← roundMaskSum, causalCommits_sampleE]
  have hc : sampleCount (h ++ [Ev.read (roundMaskSum level lanes)]) = sampleCount h := by
    simp [sampleCount_append, sampleCount]
  have hs := sumcheckBy_cellMajor level.fold hW hlanes hWc hcount
  simp only [roundWeights] at hs
  simp only [hc, hs, causalCommits_laneSumcheck]
  simp [sampleCount_append, sampleCount, roundWeights, Script.bind]

private theorem causalCommits_commitS (W : Word) (ht w r : ℕ) (F : Unit → Script γ)
    (G : Unit → PcsProgram δ) (cs : Commits) (h : List Ev) :
    causalCommits (onTape τ) ((Script.commitS W).bind F)
      ((PcsProgram.lift (VerifierProgram.readCommitment ht w r)).bind G) cs h =
      (h, W) :: causalCommits (onTape τ) (F ()) (G ()) (cs ++ [(ht, w, W)]) h := rfl

private theorem causalCommits_follow' {β : Type} [Inhabited β] (F : β → Script γ)
    (G : β → PcsProgram δ) (cs : Commits) (Q : VerifierProgram β) (h : List Ev) {p : ℕ}
    (hp : sampleCount h = p) {b : β} {m : ℕ} (e : onCoins τ Q p = some (b, m)) :
    causalCommits (onTape τ) ((Script.follow Q).bind F) ((PcsProgram.lift Q).bind G) cs h =
      causalCommits (onTape τ) (F b) (G b) cs (h ++ tapeEvents τ p m) := by
  subst hp
  exact causalCommits_follow τ F G cs Q h e

/-- **The commitment of a code switch** of `level` on the lanes `lanes`. The run commits the word of
the next level after the rounds of `level`, then commits the words of the levels after it, if the
query of `level` is answered. -/
theorem commits_codeSwitch (level next : Level)
    (more : List Level) (index : ℕ) (claimOf : E → Model.Claim) (h : List Ev) {p : ℕ}
    (hp : sampleCount h = p) (cs : Commits) (weightsOf : E → List (List E))
    (lanes : List (List E)) (r : SwitchRandomness) (coins : List SwitchRandomness) (g : List E)
    {L : ℕ} (hlanes : ∀ lane ∈ lanes, lane.length = L) (hcount : lanes.length = 2 ^ level.fold)
    (hW : ∀ lane ∈ roundWeights level weightsOf (τ p), lane.length = L)
    (hWc : (roundWeights level weightsOf (τ p)).length = 2 ^ level.fold) :
    ∃ g' rest, causalCommits (onTape τ)
      (Model.Prover.whirLevels (level :: next :: more) (r :: coins) lanes g weightsOf)
      (Model.whirLevels index (level :: next :: more) claimOf) cs h =
      (g', (switchCommit next r
        (cellMajor (foldAll (switchAt τ level p).1.γ lanes)).toList).2.2) :: rest ∧
      sampleCount g' = p + 1 + level.fold ∧
      (rest = [] ∨ ∃ claim h' cs', sampleCount h' = (switchAt τ level p).2 ∧
        rest = causalCommits (onTape τ)
          (Model.Prover.whirLevels (next :: more) coins (Model.Prover.levelLanes next
            ((cellMajor (foldAll (switchAt τ level p).1.γ lanes)).toList ++ r.pad).toArray
            r.nextRandomness)
            r.baseCaseMask fun _ ↦ Model.laneWeights next
              (Model.messageWeight level (cellMajor (foldAll (switchAt τ level p).1.γ
                (roundWeights level weightsOf (τ p)))).toList
                (switchAt τ level p).1.z (switchAt τ level p).1.betas (switchAt τ level p).1.lam
                (switchAt τ level p).1.queries))
          (Model.whirLevels (index + 1) (next :: more) fun _ ↦ claim) cs' h') := by
  subst hp
  obtain ⟨qs, hqs⟩ := onCoins_sampleQueries_count τ level.logDomain level.queries
    (sampleCount h + 1 + level.fold + level.logLaneLen + level.padLen)
  simp only [switchAt, positionsAt_eq τ hqs]
  rw [Model.whirLevels]
  simp only [Model.Prover.whirLevels, bind, pure]
  rw [rounds_bind, causalCommits_rounds τ level hlanes hcount weightsOf
    (fun e ↦ (claimOf e).value) _ _ _ _ hW hWc]
  simp only [Model.Prover.codeSwitch, LeanPcs.Model.codeSwitch, Script.bind_assoc, bind, pure,
    pcsBind_assoc, PcsProgram.bind, MonadLift.monadLift, MonadLiftT.monadLift, liftM, monadLift]
  rw [causalCommits_commitS]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · simp [sampleCount_append, sampleCount, sampleCount_roundEvents, length_tapeValues]
    omega
  rw [causalCommits_sampleN, causalCommits_sampleN]
  simp only [sampleCount_append, sampleCount, sampleCount_roundEvents, length_tapeValues,
    sampleCount_tapeEvents, Nat.zero_add]
  rw [causalCommits_sendE, causalCommits_grindBits,
    causalCommits_follow' τ _ _ _ _ _ (by simp only [sampleCount_append, sampleCount,
      sampleCount_roundEvents, length_tapeValues, sampleCount_tapeEvents, Nat.zero_add,
      add_zero]) hqs, causalCommits_sampleE]
  simp only [Script.queryS, VerifierProgram.queryOpenings, PcsProgram.lift, Script.bind,
    PcsProgram.bind, causalCommits]
  split
  · right
    simp only [causalCommits_bind_ret, sampleCount_append, sampleCount, sampleCount_roundEvents,
      length_tapeValues, sampleCount_tapeEvents, Nat.zero_add, add_zero]
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [sampleCount_append, sampleCount, sampleCount_roundEvents, length_tapeValues,
      sampleCount_tapeEvents, Nat.zero_add, add_zero]
  · left
    rfl

/-- `whirLevels_levelsCoins` with the lengths of the fold challenges read from a tape. -/
private theorem whirLevels_levelsCoins_onTape {next : Level} :
    ∀ {more : List Level} {cs : List SwitchChallenges} {c : LastChallenges} {p : ℕ},
    tailAt τ (next :: more) p = (cs, c) →
    ∀ (θ message : List E) (weightsOf : E → List (List E)) (t : TailCoins (next :: more) cs c),
    ∃ r coins, levelsCoins (next :: more) cs c θ t = r :: coins ∧ r.pad = θ ∧
      Model.Prover.whirLevels (next :: more) coins
        (Model.Prover.levelLanes next message.toArray r.nextRandomness)
        r.baseCaseMask weightsOf = tailScript (next :: more) cs c (cutLanes next message)
          weightsOf t ∧
      Model.Prover.levelLanes next message.toArray r.nextRandomness ++
        (if r.baseCaseMask = [] then [] else [r.baseCaseMask]) =
        tailOracle (next :: more) cs c (cutLanes next message) t 0
  | [], [], c, p, htape, θ, message, weightsOf, r => by
    simp only [tailAt, Prod.mk.injEq, true_and] at htape
    subst htape
    have hγ : (lastAt τ next p).γ.length = next.fold := length_tapeValues τ _ _
    have hd : next.laneLen ≠ 0 := by simp [Level.laneLen]
    refine ⟨_, _, rfl, rfl, by simp only [tailScript]; rw [levelLanes_eq next hγ], ?_⟩
    simp only [tailOracle, List.ofFn_eq_nil_iff, hd, ↓reduceIte]
    rw [levelLanes_eq next hγ]
  | _ :: _, _ :: _, c, p, htape, θ, message, weightsOf, (r, t) => by
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, -⟩, -⟩ := htape
    have hγ : (switchAt τ next p).1.γ.length = next.fold := length_tapeValues τ _ _
    refine ⟨_, _, rfl, rfl, by simp only [tailScript]; rw [levelLanes_eq next hγ], ?_⟩
    simp only [tailOracle, ↓reduceIte, List.append_nil]
    rw [levelLanes_eq next hγ]
  | [], _ :: _, _, _, h, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _ => by simp [tailAt] at h

end Steps

/-- The oracle of the level `j + 1` reads the fold challenges of the first `j` levels after `0`
and the first `j + 1` records of the coins. -/
private theorem oracleLanes_take : ∀ (levels : List Level)
    (gs : List (List E)) (coins : List SwitchRandomness) (lane : List E) (j : ℕ),
    oracleLanes levels (gs.take j) (coins.take (j + 1)) lane j =
      oracleLanes levels gs coins lane j
  | _ :: _ :: _, _, _ :: _, _, 0 => rfl
  | _ :: next :: more, g :: gs, _ :: coins, _, j + 1 => by
    simp only [List.take_succ_cons, oracleLanes]
    exact oracleLanes_take (next :: more) gs coins _ j
  | _ :: _ :: _, [], _ :: _, _, _ + 1 => rfl
  | [], _, _, _, j | [_], _, _, _, j | _ :: _ :: _, _, [], _, j => by cases j <;> rfl

private theorem tapeValues_congr {τ τ' : ℕ → E} {p m : ℕ} (h : ∀ q < p + m, τ' q = τ q) :
    tapeValues τ' p m = tapeValues τ p m :=
  List.map_congr_left fun i hi ↦ h _ (by simp at hi; omega)

private theorem sampleCount_le_of_prefix {g H : List Ev} (h : g <+: H) :
    sampleCount g ≤ sampleCount H := by
  obtain ⟨t, rfl⟩ := h
  rw [sampleCount_append]
  omega

/-- **The commitments of the levels after `0`** on a tape. The word of commitment `j` is the
leaves of the oracle at depth `j + 1` (`tailOracle`), and the fold challenges of the depths `0` to
`j` are read before the commitment. -/
theorem commits_tail (τ : ℕ → E) :
    ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges),
    (∀ l ∈ levels, l.maskLen = 2) →
    ∀ {level : Level}, levels.head? = some level → ∀ (index : ℕ) (claimOf : E → Model.Claim)
    (h : List Ev), tailAt τ levels (sampleCount h) = (cs, c) → ∀ (ics : Commits)
    (weights data : List (List E)) (weightsOf : E → List (List E)),
    data.length = 2 ^ level.fold →
    (∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) →
    weights.length = 2 ^ level.fold →
    (∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) →
    (∀ ε, roundWeights level weightsOf ε = levelWeights level (scaleLanes ε weights)) →
    ∀ (t : TailCoins levels cs c) (j : ℕ) {g : List Ev} {W : Word} {L : Level},
    (causalCommits (onTape τ) (tailScript levels cs c data weightsOf t)
      (Model.whirLevels index levels claimOf) ics h)[j]? = some (g, W) →
    levels.tail[j]? = some L →
    W = Model.Prover.levelWord
      ((tailOracle levels cs c data t (j + 1)).map (Model.Prover.encode L)) ∧
    ∀ τ' : ℕ → E, (∀ q < sampleCount g, τ' q = τ q) →
      (tailGammas (tailAt τ' levels (sampleCount h)).1 (tailAt τ' levels (sampleCount h)).2).take
        (j + 1) = (tailGammas cs c).take (j + 1)
  | [_], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hL => by
    simp at hL
  | level :: next :: more, ch :: cs, c, hmasks, level', hhead, index, claimOf, h, htape, ics,
      weights, data, weightsOf, hdata, hdataLen, hweights, hweightsLen, hweight, (r, t), j, g, W,
      L, hj, hL => by
    cases Option.some.inj hhead
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
    have htail : tailAt τ (next :: more) (switchAt τ level (sampleCount h)).2 = (cs, c) :=
      Prod.ext htail₁ htail₂
    have hmask := hmasks level List.mem_cons_self
    have hmask' := hmasks next (List.mem_cons_of_mem _ List.mem_cons_self)
    have hγ : (switchAt τ level (sampleCount h)).1.γ.length = level.fold :=
      length_tapeValues τ _ _
    obtain ⟨hcount, hlanes⟩ := levelLanes_lengths hdata hdataLen hγ r.1 r.2.1 hmask
    have hWlen := length_mem_levelWeights (.inl hmask)
      (length_mem_scaleLanes (τ (sampleCount h)) hweightsLen)
    have hWc : (levelWeights level (scaleLanes (τ (sampleCount h)) weights)).length =
        2 ^ level.fold := by
      simp [levelWeights, packLanes, scaleLanes, hweights, maskWeights]
    have hF : ∀ (lanes : List (List E)), lanes.length = 2 ^ level.fold →
        (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes)).toList =
          (foldAll (switchAt τ level (sampleCount h)).1.γ lanes).getD 0 [] := fun lanes hc ↦
      toList_cellMajor (length_foldAll _ (by rw [hγ]; exact hc))
    have hF₁ := hF _ (hcount.trans (by rw [hγ]))
    have hFW := hF _ hWc
    have hnextW : ∀ ε, roundWeights next (fun _ ↦ Model.laneWeights next
        (Model.messageWeight level (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ
          (roundWeights level weightsOf (τ (sampleCount h))))).toList
          (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
          (switchAt τ level (sampleCount h)).1.lam (switchAt τ level (sampleCount h)).1.queries))
        ε = levelWeights next (scaleLanes ε (nextWeights level next weights
          (τ (sampleCount h)) (switchAt τ level (sampleCount h)).1.γ
          (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
          (switchAt τ level (sampleCount h)).1.lam (switchAt τ level (sampleCount h)).1.queries)) :=
      fun ε ↦ by
        rw [roundWeights_laneWeights next (Or.inl hmask'), hweight, hFW]
        rfl
    simp only [tailScript] at hj
    obtain ⟨rr, coins, hco, hpad, hscript, horacle⟩ := whirLevels_levelsCoins_onTape τ
      htail (List.ofFn r.2.2) ((foldAll (switchAt τ level (sampleCount h)).1.γ
        (levelLanes level data r.1 r.2.1)).getD 0 [] ++ List.ofFn r.2.2)
      (fun _ ↦ Model.laneWeights next
        (Model.messageWeight level (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ
          (roundWeights level weightsOf (τ (sampleCount h))))).toList
          (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
          (switchAt τ level (sampleCount h)).1.lam (switchAt τ level (sampleCount h)).1.queries)) t
    rw [hco] at hj
    obtain ⟨g₀, rest, heq, hg₀, hrest⟩ := commits_codeSwitch τ level next more index
      claimOf h rfl ics weightsOf _ rr coins [] hlanes (hcount.trans (by rw [hγ]))
      (by rw [hweight]; exact hWlen) (by rw [hweight]; exact hWc)
    rw [heq] at hj
    have hγ' : ∀ τ' : ℕ → E, (∀ q < sampleCount g, τ' q = τ q) →
        sampleCount g₀ ≤ sampleCount g →
        (switchAt τ' level (sampleCount h)).1.γ = (switchAt τ level (sampleCount h)).1.γ :=
      fun τ' hτ' hg ↦ tapeValues_congr (fun q hq ↦ hτ' q (by omega))
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      cases Option.some.inj hL
      refine ⟨?_, fun τ' hτ' ↦ ?_⟩
      · simp only [switchCommit]
        rw [hF₁, hpad, horacle]
        rfl
      · simp only [tailAt, tailGammas, List.map_cons, List.cons_append, List.take_succ_cons,
          List.take_zero, hγ' τ' hτ' le_rfl]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      rcases hrest with rfl | ⟨claim, h', cs', hh', rfl⟩
      · simp at hj
      have hgh := (prefix_of_mem_causalCommits _ _ _ _ _ (List.mem_of_getElem? hj)).1
      rw [hF₁, hpad, hscript] at hj
      obtain ⟨hW', hτ⟩ := commits_tail τ (next :: more) cs c
        (fun l hl ↦ hmasks l (List.mem_cons_of_mem _ hl)) rfl (index + 1) (fun _ ↦ claim) h'
        (by rw [hh']; exact htail) cs' _ _ _ (length_cutLanes _ _) (length_mem_cutLanes _ _)
        (length_cutLanes _ _) (length_mem_cutLanes _ _) hnextW t j hj hL
      refine ⟨hW', fun τ' hτ' ↦ ?_⟩
      have hle : sampleCount g₀ ≤ sampleCount g := by
        have := sampleCount_le_of_prefix hgh
        simp only [hh', switchAt] at this
        omega
      simp only [tailAt, tailGammas, List.map_cons, List.cons_append, List.take_succ_cons,
        hγ' τ' hτ' hle]
      have e := hτ τ' hτ'
      simp only [hh'] at e
      simp only [tailGammas] at e
      rw [← e]
      rfl
  | [], _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | _ :: _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    first | simp at h | simp [tailAt] at h

/-- **The commitments of the honest opening** on a tape. The word of commitment `j` is the leaves
of the oracle of the level `j + 1`, and the fold challenges of the levels `0` to `j` are read
before it. -/
theorem commits_open (τ : ℕ → E) {shape : Shape}
    (hvalid : shape.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (claims : List (List E × E))
    {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c))
    (words : Vector K (2 ^ shape.n)) (r : Level0Coins level ch)
    (t : TailCoins (next :: more) cs c) (j : ℕ) {g : List Ev} {W : Word} {L : Level}
    (hj : (causalCommits (onTape τ) (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level words.toArray ⟨seedLists r.2.1, maskLists r.1⟩) claims
      (levelsCoins (next :: more) cs c (List.ofFn r.2.2) t))
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
      [level0Commit shape level
        (Model.Prover.levelLanes level words.toArray ⟨seedLists r.2.1, maskLists r.1⟩)] [])[j]? =
        some (g, W))
    (hL : (next :: more)[j]? = some L) :
    W = Model.Prover.levelWord ((tailOracle (next :: more) cs c (level0NextData level next
      (firstData level words) ch.γ ch.betas r) t j).map
        (Model.Prover.encode L)) ∧
    ∀ τ' : ℕ → E, (∀ q < sampleCount g, τ' q = τ q) →
      (tailGammas (tailAt τ' (level :: next :: more) 0).1
        (tailAt τ' (level :: next :: more) 0).2).take (j + 1) =
        (tailGammas (ch :: cs) c).take (j + 1) := by
  obtain ⟨-, -, hmasks⟩ := zkLevels_masks hl
  have htape' := htape
  simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape'
  obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape'
  have htail : tailAt τ (next :: more) (switchAt τ level 0).2 = (cs, c) := Prod.ext htail₁ htail₂
  have hmask' := hmasks next List.mem_cons_self
  have hγ : (switchAt τ level 0).1.γ.length = level.fold := length_tapeValues τ _ _
  obtain ⟨hcount, hlanesL, hweight0, hWlen, hWc⟩ := openLanes_lengths hvalid hl claims
    words hγ r.1 r.2.1
  rw [← level0Lanes_eq_levelLanes words (zkLevels_head hvalid hl).2 hγ] at hj
  have hF : ∀ (lanes : List (List E)), lanes.length = 2 ^ level.fold →
      (cellMajor (foldAll (switchAt τ level 0).1.γ lanes)).toList =
        (foldAll (switchAt τ level 0).1.γ lanes).getD 0 [] := fun lanes hc ↦
    toList_cellMajor (length_foldAll _ (by rw [hγ]; exact hc))
  have hF₁ := hF _ hcount
  have hFW := hF _ (hWc (τ 0))
  have hnextW : ∀ ε, roundWeights next (fun _ ↦ Model.laneWeights next
      (Model.messageWeight level (cellMajor (foldAll (switchAt τ level 0).1.γ
        (roundWeights level (fun ε ↦ (Model.inputClaim level claims ε).weights) (τ 0)))).toList
        (switchAt τ level 0).1.z (switchAt τ level 0).1.betas (switchAt τ level 0).1.lam
        (switchAt τ level 0).1.queries)) ε =
      levelWeights next (scaleLanes ε (nextWeights level next
        (firstWeights level claims (τ 0)) (τ 0) (switchAt τ level 0).1.γ
        (switchAt τ level 0).1.z (switchAt τ level 0).1.betas (switchAt τ level 0).1.lam
        (switchAt τ level 0).1.queries)) := fun ε ↦ by
    rw [roundWeights_laneWeights next (Or.inl hmask'), hweight0, hFW]
    rfl
  simp only [Model.Prover.proveWhir] at hj
  obtain ⟨rr, coins, hco, hpad, hscript, horacle⟩ := whirLevels_levelsCoins_onTape τ
    htail (List.ofFn r.2.2) ((foldAll (switchAt τ level 0).1.γ ((level0Lanes level
      (firstData level words) r.1 r.2.1).map (·.map ofK))).getD
        0 [] ++ List.ofFn r.2.2)
    (fun _ ↦ Model.laneWeights next
      (Model.messageWeight level (cellMajor (foldAll (switchAt τ level 0).1.γ
        (roundWeights level (fun ε ↦ (Model.inputClaim level claims ε).weights) (τ 0)))).toList
        (switchAt τ level 0).1.z (switchAt τ level 0).1.betas (switchAt τ level 0).1.lam
        (switchAt τ level 0).1.queries)) t
  rw [hco] at hj
  obtain ⟨g₀, rest, heq, hg₀, hrest⟩ := commits_codeSwitch τ level next more 0 _ []
    (show sampleCount ([] : List Ev) = 0 from rfl) _ _ _ rr coins [] hlanesL hcount
    (by rw [hweight0]; exact hWlen _) (by rw [hweight0]; exact hWc _)
  rw [heq] at hj
  have hγ' : ∀ τ' : ℕ → E, (∀ q < sampleCount g, τ' q = τ q) → sampleCount g₀ ≤ sampleCount g →
      (switchAt τ' level 0).1.γ = (switchAt τ level 0).1.γ :=
    fun τ' hτ' hg ↦ tapeValues_congr (fun q hq ↦ hτ' q (by omega))
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    cases Option.some.inj hL
    refine ⟨?_, fun τ' hτ' ↦ ?_⟩
    · simp only [switchCommit]
      rw [hF₁, hpad, horacle]
      rfl
    · simp only [tailAt, tailGammas, List.map_cons, List.cons_append, List.take_succ_cons,
        List.take_zero, hγ' τ' hτ' le_rfl]
  | succ j =>
    simp only [List.getElem?_cons_succ] at hj
    rcases hrest with rfl | ⟨claim, h', cs', hh', rfl⟩
    · simp at hj
    have hgh := (prefix_of_mem_causalCommits _ _ _ _ _ (List.mem_of_getElem? hj)).1
    rw [hF₁, hpad, hscript] at hj
    obtain ⟨hW', hτ⟩ := commits_tail τ (next :: more) cs c hmasks rfl 1
      (fun _ ↦ claim) h' (by rw [hh']; exact htail) cs' _ _ _ (length_cutLanes _ _)
      (length_mem_cutLanes _ _) (length_cutLanes _ _) (length_mem_cutLanes _ _) hnextW t j hj hL
    refine ⟨hW', fun τ' hτ' ↦ ?_⟩
    have hle : sampleCount g₀ ≤ sampleCount g := by
      have := sampleCount_le_of_prefix hgh
      simp only [hh', switchAt] at this
      omega
    simp only [tailAt, tailGammas, List.map_cons, List.cons_append, List.take_succ_cons,
      hγ' τ' hτ' hle]
    have e := hτ τ' hτ'
    simp only [hh'] at e
    simp only [tailGammas] at e
    rw [← e]
    rfl

/-! ## The leaves of a committed word -/

/-- The three words `c_0, c_1, c_2` of an element of `E`, as `Model.Prover.levelWord` lays them out.
-/
def toWords (x : E) : List K := [x.c0, x.c1, x.c2]

/-- An element of `E` is three words. -/
theorem length_toWords (x : E) : (toWords x).length = 3 := rfl

/-- The lanes of the oracle at depth `j` hold `D` cells, `D` the dimension of its level. -/
private theorem length_mem_tailOracle (τ : ℕ → E) :
    ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges) (p j : ℕ),
    (∀ l ∈ levels, l.maskLen = 2) → tailAt τ levels p = (cs, c) → ∀ {level L : Level},
    levels.head? = some level → levels[j]? = some L → ∀ (data : List (List E)),
    data.length = 2 ^ level.fold →
    (∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) →
    ∀ (t : TailCoins levels cs c),
    ∀ lane ∈ tailOracle levels cs c data t j, lane.length = L.laneLen
  | [last], [], c, p, 0, hmask, _, level, L, hhead, hL, data, _, hdataLen, t => by
    cases Option.some.inj hhead
    cases Option.some.inj hL
    intro lane hlane
    simp only [tailOracle, List.mem_append, List.mem_singleton] at hlane
    rcases hlane with hlane | rfl
    · exact length_mem_levelLanes (hmask last List.mem_cons_self) hdataLen _ _ lane hlane
    · simp
  | level :: next :: more, ch :: cs, c, p, 0, hmask, _, level', L, hhead, hL, data, _,
      hdataLen, (r, t) => by
    cases Option.some.inj hhead
    cases Option.some.inj hL
    exact length_mem_levelLanes (hmask level List.mem_cons_self) hdataLen _ _
  | level :: next :: more, ch :: cs, c, p, j + 1, hmask, htape, level', L, hhead, hL, data, _,
      _, (r, t) => by
    cases Option.some.inj hhead
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
    simp only [tailOracle]
    exact length_mem_tailOracle τ (next :: more) cs c _ j
      (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl)) (Prod.ext htail₁ htail₂) rfl hL _
      (length_cutLanes _ _) (length_mem_cutLanes _ _) t
  | [_], [], _, _, _ + 1, _, _, _, _, _, hL, _, _, _, _ => by simp at hL
  | [], _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | [_], _ :: _, _, _, _, _, h, _, _, _, _, _, _, _, _
  | _ :: _ :: _, [], _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [tailAt] at h

/-- The history `H` before its challenge number `q` is that of a prefix with more challenges. -/
private theorem beforeSample_of_prefix : ∀ {g H : List Ev} {q : ℕ}, g <+: H → q < sampleCount g →
    beforeSample H q = beforeSample g q
  | [], _, _, _, hq => by simp [sampleCount] at hq
  | e :: g, H, q, hg, hq => by
    obtain ⟨t, rfl⟩ := hg
    cases e with
    | sample c =>
      cases q with
      | zero => rfl
      | succ q =>
        simp only [List.cons_append, beforeSample]
        rw [beforeSample_of_prefix (List.prefix_append g t) (by simpa [sampleCount] using hq)]
    | _ =>
      simp only [List.cons_append, beforeSample]
      rw [beforeSample_of_prefix (List.prefix_append g t) (by simpa [sampleCount] using hq)]

/-- **The committed word of a level after `0`** ([CFW26] Construction 9.9, the oracle of the
level `j + 1`). If the honest opening on the machine `chal` commits `W` for the level `j + 1` at the
history `g`, then at each `v` of its domain `W v` is the words of the leaf at `v` at the challenges
along each history `P` that extends `g`. The coins `x` have the shape of the coins of the view at
the challenges of each tape (`hx`). -/
theorem tailLeaf_of_commit {shape : Shape}
    (hvalid : shape.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (claims : List (List E × E))
    (words : Vector K (2 ^ shape.n)) (chal : List Ev → E)
    {x : LaneRandomness K × List SwitchRandomness}
    (hx : ∀ (τ : ℕ → E) (ch : SwitchChallenges) (cs : List SwitchChallenges) (c : LastChallenges),
      tailAt τ (level :: next :: more) 0 = (ch :: cs, c) →
      ∃ (r : Level0Coins level ch) (t : TailCoins (next :: more) cs c),
        x = (⟨seedLists r.2.1, maskLists r.1⟩, levelsCoins (next :: more) cs c (List.ofFn r.2.2) t))
    {j : ℕ} {g : List Ev} {W : Word}
    (hj : (causalCommits chal (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level words.toArray x.1) claims x.2)
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
      [level0Commit shape level (Model.Prover.levelLanes level words.toArray x.1)] [])[j]? =
        some (g, W))
    {P : List Ev} (hP : g <+: P) {L : Level} (hL : (next :: more)[j]? = some L) {v : ℕ}
    (hv : v < 2 ^ L.logDomain) :
    W v = (tailLeaf shape (level :: next :: more)
      (tailAt (tapeAlong chal P) (level :: next :: more) 0) words x j L v).flatMap toWords := by
  set H := (causalRun chal (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level words.toArray x.1) claims x.2)
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
      [level0Commit shape level (Model.Prover.levelLanes level words.toArray x.1)] []).1 with hH
  have hgH : g <+: H := (prefix_of_mem_causalCommits _ _ _ _ _ (List.mem_of_getElem? hj)).2
  rw [causalCommits_congr chal (onTape (tapeAlong chal H)) _ _ _ _ fun g c hg ↦ by
    rw [onTape, tapeAlong, beforeSample_sampleCount g H c hg]] at hj
  clear_value H
  clear hH
  obtain ⟨ch, cs, c, htape⟩ : ∃ ch cs c,
      tailAt (tapeAlong chal H) (level :: next :: more) 0 = (ch :: cs, c) := ⟨_, _, _, rfl⟩
  have htape' := htape
  simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape'
  obtain ⟨⟨hch, htail₁⟩, htail₂⟩ := htape'
  obtain ⟨r, t, rfl⟩ := hx _ _ _ _ htape
  obtain ⟨hW, hγ⟩ := commits_open _ hvalid hl claims htape words r t j hj hL
  have hτ : ∀ q < sampleCount g, tapeAlong chal P q = tapeAlong chal H q := fun q hq ↦ by
    simp only [tapeAlong]
    rw [beforeSample_of_prefix hP hq, beforeSample_of_prefix hgH hq]
  have hγP := hγ _ hτ
  obtain ⟨ch', cs', c', hP'⟩ : ∃ ch' cs' c',
      tailAt (tapeAlong chal P) (level :: next :: more) 0 = (ch' :: cs', c') := ⟨_, _, _, rfl⟩
  rw [hP'] at hγP
  simp only [tailGammas, List.map_cons, List.cons_append, List.take_succ_cons,
    List.cons.injEq] at hγP
  obtain ⟨hγ₁, hγ₂⟩ := hγP
  have hleaf : tailLeaf shape (level :: next :: more) (ch' :: cs', c') words
      (⟨seedLists r.2.1, maskLists r.1⟩, levelsCoins (next :: more) cs c (List.ofFn r.2.2) t)
        j L v =
      tailLeaf shape (level :: next :: more) (ch :: cs, c) words
      (⟨seedLists r.2.1, maskLists r.1⟩, levelsCoins (next :: more) cs c (List.ofFn r.2.2) t)
        j L v := by
    simp only [tailLeaf]
    rw [← oracleLanes_take, ← oracleLanes_take (gs := tailGammas cs c)]
    simp only [tailGammas] at hγ₂ ⊢
    rw [hγ₂, hγ₁]
  rw [hP', hleaf]
  have hs := hvalid
  obtain ⟨-, -, hmasks⟩ := zkLevels_masks hl
  have hLmem : L ∈ Model.zkLevels shape.n shape.logInvRate := by
    rw [hl]
    exact List.mem_cons_of_mem _ (List.mem_of_getElem? hL)
  have hm := logDomain_lt_of_zkLevels hs hLmem
  have hdim := dimension_lt_of_zkLevels hs hLmem
  have hγl : ch.γ.length = level.fold := hch ▸ length_tapeValues _ _ _
  have hlanes := length_mem_tailOracle _ (next :: more) cs c _ j hmasks
    (Prod.ext htail₁ htail₂) rfl hL (level0NextData level next
      (firstData level words) ch.γ ch.betas r)
    (length_cutLanes _ _) (length_mem_cutLanes _ _) t
  rw [hW]
  simp only [tailLeaf, oracleLanes_levelsCoins _ level next more cs c _
    (Prod.ext htail₁ htail₂)]
  rw [← level0Lanes_eq_levelLanes words (zkLevels_head hvalid hl).2 hγl]
  simp only [Model.Prover.levelWord, List.flatMap_map, toWords]
  refine List.flatMap_congr fun lane hlane ↦ ?_
  rw [encode_getD hm hdim.le (hlanes lane hlane).le hv]

/-! ## The run under a shift of the seeds -/

/-- A seed vector of `b : Fin T → K` as a function on `ℕ`, `0` after `T`. -/
def seedExtend {T : ℕ} (b : Fin T → K) (e : ℕ) : K :=
  if h : e < T then b ⟨e, h⟩ else 0

private theorem seedValue_seedExtend (level : Level)
    (b : Fin level.seedLen → K) (v : ℕ) :
    seedValue level (seedExtend b) v = seedPart level (fun _ : Fin 1 ↦ v) b 0 := by
  simp [seedValue, seedExtend]

private theorem getD_map_laneValue (L : Level) (l : List (List E)) (u v : ℕ) :
    (l.map fun lane ↦ laneValue L lane v).getD u 0 =
      laneValue L (l.getD u []) v := by
  rw [show (0 : E) = laneValue L [] v by simp [laneValue], List.getD_map]

/-- **The run of a code switch with shifted seeds** on one commitment list. A shift of the seeds of
the first level with fold weight zero keeps the mask sum, the round messages and the folded lane,
so it keeps the run, whatever the commitments answer. -/
theorem run_codeSwitch_shift (τ : ℕ → E) (level next : Level)
    (more : List Level) (ch : SwitchChallenges) (cs : List SwitchChallenges) (c : LastChallenges)
    (hmask : level.maskLen = 2) (index : ℕ) (claimOf : E → Model.Claim) (h : List Ev)
    (htape : tailAt τ (level :: next :: more) (sampleCount h) = (ch :: cs, c)) (cs₀ : Commits)
    (weights data : List (List E)) (weightsOf : E → List (List E))
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweight : ∀ ε, roundWeights level weightsOf ε = levelWeights level (scaleLanes ε weights))
    (t : TailCoins (level :: next :: more) (ch :: cs) c) {y : ℕ → E}
    (hy : foldWeight ch.γ y = 0) (b : ℕ → K) :
    causalRun (onTape τ) (tailScript (level :: next :: more) (ch :: cs) c data weightsOf
        (tailShift (level :: next :: more) (ch :: cs) c 0 y b t))
      (Model.whirLevels index (level :: next :: more) claimOf) cs₀ h =
    causalRun (onTape τ) (tailScript (level :: next :: more) (ch :: cs) c data weightsOf t)
      (Model.whirLevels index (level :: next :: more) claimOf) cs₀ h := by
  obtain ⟨r, t⟩ := t
  simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
  obtain ⟨⟨rfl, -⟩, -⟩ := htape
  have hγ : (switchAt τ level (sampleCount h)).1.γ.length = level.fold := length_tapeValues τ _ _
  obtain ⟨hcount₁, hlanes₁⟩ :=
    levelLanes_lengths hdata hdataLen hγ r.1 (seedsShift y b r.2.1) hmask
  obtain ⟨hcount₂, hlanes₂⟩ := levelLanes_lengths hdata hdataLen hγ r.1 r.2.1 hmask
  have hsW := length_mem_scaleLanes (τ (sampleCount h)) hweightsLen
  have hWlen := length_mem_levelWeights (.inl hmask) hsW
  have hWc : (levelWeights level (scaleLanes (τ (sampleCount h)) weights)).length =
      2 ^ level.fold := by
    simp [levelWeights, packLanes, scaleLanes, hweights, maskWeights]
  have hfold := foldAll_seedsShift hmask hγ hdata hdataLen r.1 r.2.1 hy b
  have hv1 := levelView_transcript hmask hγ hdata hdataLen
    (by simp [scaleLanes, hweights]) hsW [] [] [] (r.1, seedsShift y b r.2.1, Fin.elim0)
  rw [← levelView_transcript hmask hγ hdata hdataLen
    (by simp [scaleLanes, hweights]) hsW [] [] [] (r.1, r.2.1, Fin.elim0)] at hv1
  simp only [levelView] at hv1
  have hm : roundMaskSum level (levelLanes level data r.1 (seedsShift y b r.2.1)) =
      roundMaskSum level (levelLanes level data r.1 r.2.1) := by
    rw [roundMaskSum_levelLanes hdata hdataLen hγ _ _ hmask,
      roundMaskSum_levelLanes hdata hdataLen hγ _ _ hmask]
  have hr : laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
      (roundWeights level weightsOf (τ (sampleCount h)))
      (levelLanes level data r.1 (seedsShift y b r.2.1)) =
      laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
      (roundWeights level weightsOf (τ (sampleCount h)))
      (levelLanes level data r.1 r.2.1) := by
    rw [hweight]
    exact eq_of_getD_fin 0 (length_laneRounds _ _ _) (length_laneRounds _ _ _)
      (congrArg Prod.snd hv1)
  simp only [tailShift, tailScript]
  generalize levelsCoins (next :: more) cs c (List.ofFn r.2.2) t = coins
  rcases coins with _ | ⟨r', coins⟩
  · rfl
  simp only [Model.Prover.whirLevels, Model.whirLevels, bind, pure]
  rw [rounds_bind, causalRun_rounds τ level hlanes₁ (hcount₁.trans (by rw [hγ])) weightsOf _ _ _ _
      _ (by rw [hweight]; exact hWlen) (by rw [hweight]; exact hWc),
    causalRun_rounds τ level hlanes₂ (hcount₂.trans (by rw [hγ])) weightsOf _ _ _ _
      _ (by rw [hweight]; exact hWlen) (by rw [hweight]; exact hWc)]
  rw [hm, hr, show foldAll (tapeValues τ (sampleCount h + 1) level.fold)
      (levelLanes level data r.1 (seedsShift y b r.2.1)) =
    foldAll (tapeValues τ (sampleCount h + 1) level.fold)
      (levelLanes level data r.1 r.2.1) from hfold]

/-- **The run of the last level with shifted seeds and `g`** on one commitment list (as in
`run_tail_last`). The shift keeps the run, whatever the commitments answer. -/
theorem run_last_shift (τ : ℕ → E) (last : Level)
    (c : LastChallenges) (hmask : last.maskLen = 2) (index : ℕ)
    (claimOf : E → Model.Claim) (h : List Ev)
    (htape : tailAt τ [last] (sampleCount h) = ([], c)) (cs₀ : Commits)
    (weights data : List (List E)) (weightsOf : E → List (List E))
    (hdata : data.length = 2 ^ last.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ last.mainVars + last.auxLen)
    (hweights : weights.length = 2 ^ last.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ last.mainVars + last.auxLen)
    (hweight : ∀ ε, roundWeights last weightsOf ε = levelWeights last (scaleLanes ε weights))
    (t : TailCoins [last] [] c) (y : ℕ → E) (b : ℕ → K) :
    causalRun (onTape τ)
      (tailScript [last] [] c data weightsOf (tailShift [last] [] c 0 y b t))
      (Model.whirLevels index [last] claimOf) cs₀ h =
    causalRun (onTape τ) (tailScript [last] [] c data weightsOf t)
      (Model.whirLevels index [last] claimOf) cs₀ h := by
  obtain rfl : c = lastAt τ last (sampleCount h) := (congrArg Prod.snd htape).symm
  have hγ : (lastAt τ last (sampleCount h)).γ.length = last.fold := length_tapeValues τ _ _
  have hsW := length_mem_scaleLanes (τ (sampleCount h)) hweightsLen
  have hsc : (scaleLanes (τ (sampleCount h)) weights).length = 2 ^ last.fold := by
    simp [scaleLanes, hweights]
  have hv := levelView_transcript hmask hγ hdata hdataLen hsc hsW [] [] []
    (t.1, seedsShift y b t.2.1, Fin.elim0)
  rw [← levelView_transcript hmask hγ hdata hdataLen hsc hsW [] [] []
    (t.1, t.2.1, Fin.elim0)] at hv
  obtain ⟨hμ, hR⟩ := lastView_baseCaseMaskShift_answer hmask _ hγ hdata hdataLen hsc hsW t
    y b
  simp only [levelView] at hv
  simp only [lastView] at hμ hR
  simp only [lastAt] at hγ t hv hμ hR ⊢
  obtain ⟨hcount₁, hlanes₁⟩ := levelLanes_lengths hdata hdataLen hγ t.1
    (seedsShift y b t.2.1) hmask
  obtain ⟨hcount₂, hlanes₂⟩ := levelLanes_lengths hdata hdataLen hγ t.1 t.2.1 hmask
  have hWlen := length_mem_levelWeights (.inl hmask) hsW
  have hWc : (levelWeights last (scaleLanes (τ (sampleCount h)) weights)).length =
      2 ^ last.fold := by
    simp [levelWeights, packLanes, scaleLanes, hweights, maskWeights]
  have hF : ∀ (lanes : List (List E)), lanes.length = 2 ^ last.fold →
      (∀ lane ∈ lanes, lane.length = last.laneLen) →
      (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes)).toList =
        (foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes).getD 0 [] ∧
      ((foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes).getD 0 []).length =
        last.laneLen := fun lanes hc hl ↦
    ⟨toList_cellMajor (length_foldAll _ (by rw [hγ]; exact hc)),
      length_getD_of_forall (foldAll_length _ hl) (by
        rw [length_foldAll _ (by rw [hγ]; exact hc)]; exact Nat.one_pos)⟩
  obtain ⟨hF₁, hF₁l⟩ := hF _ (hcount₁.trans (by rw [hγ])) hlanes₁
  obtain ⟨hF₂, hF₂l⟩ := hF _ (hcount₂.trans (by rw [hγ])) hlanes₂
  obtain ⟨hFW, -⟩ := hF _ hWc hWlen
  simp only [tailShift, tailScript]
  refine (run_last τ last index claimOf h cs₀ cs₀ weightsOf [] [] hlanes₁ hlanes₂
    (hcount₁.trans (by rw [hγ])) (hcount₂.trans (by rw [hγ])) (by rw [hweight]; exact hWlen)
    (by rw [hweight]; exact hWc) ?_ ?_ ?_ ?_ ?_ rfl).1
  · rw [roundMaskSum_levelLanes hdata hdataLen hγ _ _ hmask,
      roundMaskSum_levelLanes hdata hdataLen hγ _ _ hmask]
  · rw [hweight]
    exact eq_of_getD_fin 0 (length_laneRounds _ _ _) (length_laneRounds _ _ _)
      (congrArg Prod.snd hv)
  · rw [hweight, hFW]
    exact hμ
  · rw [hF₁, hF₂, zipWith_ofFn _ _ hF₁l, zipWith_ofFn _ _ hF₂l]
    exact congrArg List.ofFn hR
  · rw [List.length_zipWith, hF₁, hF₁l]
    simp

private theorem queryCount_roundEvents : ∀ (γ' : List E) (W M : List (List E)),
    queryCount (roundEvents (laneRounds γ' W M) γ') = 0 := by
  intro γ' W M
  simp only [roundEvents]
  generalize laneRounds γ' W M = msgs
  induction γ' generalizing msgs with
  | nil => cases msgs <;> rfl
  | cons g γ' ih => cases msgs <;> simp [queryCount, ih]

private theorem queryCount_map_sample (f : ℕ → E) (l : List ℕ) :
    queryCount (l.map fun i ↦ Ev.sample (f i)) = 0 := by
  induction l <;> simp [queryCount, *]

/-- **The run of a code switch, cut at the query event number `k`** (as in the proof of
`run_codeSwitch`). Two runs of the same lanes with coins `r₁`, `r₂` of one pad, with any coins of
the next levels, that agree before the query event number `k` after the opening of `level`, agree
before it from the start. -/
theorem run_codeSwitch_before (τ : ℕ → E) (level next : Level)
    (more : List Level) (index k : ℕ) (claimOf : E → Model.Claim) (h : List Ev) {p : ℕ}
    (hp : sampleCount h = p) (cs₀ : Commits) (weightsOf : E → List (List E))
    (lanes : List (List E)) (r₁ r₂ : SwitchRandomness) (hpad : r₁.pad = r₂.pad)
    (coins₁ coins₂ : List SwitchRandomness) (g₁ g₂ : List E) {L : ℕ}
    (hlanes : ∀ lane ∈ lanes, lane.length = L) (hcount : lanes.length = 2 ^ level.fold)
    (hW : ∀ lane ∈ roundWeights level weightsOf (τ p), lane.length = L)
    (hWc : (roundWeights level weightsOf (τ p)).length = 2 ^ level.fold)
    (hi : index < cs₀.length)
    (hnext : ∀ (claim : Model.Claim) (h' : List Ev), sampleCount h' = (switchAt τ level p).2 →
      queryCount h' = queryCount h + 1 →
      beforeQueries k (causalRun (onTape τ)
        (Model.Prover.whirLevels (next :: more) coins₁ (Model.Prover.levelLanes next
          ((cellMajor (foldAll (switchAt τ level p).1.γ lanes)).toList ++ r₁.pad).toArray
          r₁.nextRandomness)
          r₁.baseCaseMask fun _ ↦ Model.laneWeights next
            (Model.messageWeight level (cellMajor (foldAll (switchAt τ level p).1.γ
              (roundWeights level weightsOf (τ p)))).toList
              (switchAt τ level p).1.z (switchAt τ level p).1.betas (switchAt τ level p).1.lam
              (switchAt τ level p).1.queries))
        (Model.whirLevels (index + 1) (next :: more) fun _ ↦ claim)
        (cs₀ ++ [switchCommit next r₁
          (cellMajor (foldAll (switchAt τ level p).1.γ lanes)).toList]) h').1 =
      beforeQueries k (causalRun (onTape τ)
        (Model.Prover.whirLevels (next :: more) coins₂ (Model.Prover.levelLanes next
          ((cellMajor (foldAll (switchAt τ level p).1.γ lanes)).toList ++ r₂.pad).toArray
          r₂.nextRandomness)
          r₂.baseCaseMask fun _ ↦ Model.laneWeights next
            (Model.messageWeight level (cellMajor (foldAll (switchAt τ level p).1.γ
              (roundWeights level weightsOf (τ p)))).toList
              (switchAt τ level p).1.z (switchAt τ level p).1.betas (switchAt τ level p).1.lam
              (switchAt τ level p).1.queries))
        (Model.whirLevels (index + 1) (next :: more) fun _ ↦ claim)
        (cs₀ ++ [switchCommit next r₂
          (cellMajor (foldAll (switchAt τ level p).1.γ lanes)).toList]) h').1) :
    beforeQueries k (causalRun (onTape τ)
      (Model.Prover.whirLevels (level :: next :: more) (r₁ :: coins₁) lanes g₁ weightsOf)
      (Model.whirLevels index (level :: next :: more) claimOf) cs₀ h).1 =
    beforeQueries k (causalRun (onTape τ)
      (Model.Prover.whirLevels (level :: next :: more) (r₂ :: coins₂) lanes g₂ weightsOf)
      (Model.whirLevels index (level :: next :: more) claimOf) cs₀ h).1 := by
  subst hp
  obtain ⟨qs, hqs⟩ := onCoins_sampleQueries_count τ level.logDomain level.queries
    (sampleCount h + 1 + level.fold + level.logLaneLen + level.padLen)
  simp only [switchAt, positionsAt_eq τ hqs, switchCommit] at hnext ⊢
  rw [Model.whirLevels]
  simp only [Model.Prover.whirLevels, bind, pure]
  rw [rounds_bind, causalRun_rounds τ level hlanes hcount weightsOf (fun e ↦ (claimOf e).value) _ _
    _ _ hW hWc, causalRun_rounds τ level hlanes hcount weightsOf (fun e ↦ (claimOf e).value) _ _ _
    _ hW hWc]
  simp only [Model.Prover.codeSwitch, LeanPcs.Model.codeSwitch, Script.bind_assoc, bind, pure,
    pcsBind_assoc, PcsProgram.bind, MonadLift.monadLift, MonadLiftT.monadLift, liftM, monadLift]
  rw [causalRun_commitS, causalRun_commitS, causalRun_sampleN, causalRun_sampleN,
    causalRun_sampleN, causalRun_sampleN]
  simp only [sampleCount_append, sampleCount, sampleCount_roundEvents, length_tapeValues,
    sampleCount_tapeEvents, Nat.zero_add, hpad]
  rw [causalRun_sendE, causalRun_sendE, causalRun_grindBits, causalRun_grindBits,
    causalRun_follow' τ _ _ _ _ _ (by simp only [sampleCount_append, sampleCount,
      sampleCount_roundEvents, length_tapeValues, sampleCount_tapeEvents, Nat.zero_add,
      add_zero]) hqs,
    causalRun_follow' τ _ _ _ _ _ (by simp only [sampleCount_append, sampleCount,
      sampleCount_roundEvents, length_tapeValues, sampleCount_tapeEvents, Nat.zero_add,
      add_zero]) hqs, causalRun_sampleE, causalRun_sampleE]
  simp only [sampleCount_append, sampleCount, sampleCount_roundEvents, length_tapeValues,
    sampleCount_tapeEvents, Nat.zero_add, add_zero]
  rw [hpad] at hnext
  cases hq : answerOf cs₀ index qs with
  | none =>
    simp only [Script.queryS, VerifierProgram.queryOpenings, PcsProgram.lift, Script.bind,
      PcsProgram.bind, causalRun, hq, answerOf_append hi]
  | some rows =>
    rw [show PcsProgram.lift (VerifierProgram.queryOpenings index qs) =
        PcsProgram.queryOpenings index qs fun _ leaf ↦ leaf from rfl,
      causalRun_queryS τ (by rw [answerOf_append hi]; exact hq),
      causalRun_queryS τ (by rw [answerOf_append hi]; exact hq)]
    simp only [Script.bind, causalRun_bind_ret]
    exact hnext _ _ (by simp only [sampleCount_append, sampleCount, sampleCount_roundEvents,
      length_tapeValues, sampleCount_tapeEvents, Nat.zero_add, add_zero])
      (by simp [queryCount_append, queryCount, queryCount_roundEvents, tapeEvents,
        queryCount_map_sample])

/-- A shift at depth `j` keeps the coins of the first `j` records of the levels after `0`. -/
private theorem take_levelsCoins_tailShift (y : ℕ → E) (b : ℕ → K) : ∀ (levels : List Level)
    (cs : List SwitchChallenges) (c : LastChallenges) (θ : List E) (j : ℕ)
    (t : TailCoins levels cs c),
    (levelsCoins levels cs c θ (tailShift levels cs c j y b t)).take j =
      (levelsCoins levels cs c θ t).take j
  | _, _, _, _, 0, _ => rfl
  | [_], [], _, _, _ + 1, _ => rfl
  | _ :: next :: more, _ :: cs, c, _, j + 1, (r, t) => by
    simp only [tailShift, levelsCoins, List.take_succ_cons]
    rw [take_levelsCoins_tailShift y b (next :: more) cs c _ j t]
  | [], _, _, _, _ + 1, _ | [_], _ :: _, _, _, _ + 1, _ | _ :: _ :: _, [], _, _, _ + 1, _ => rfl

/-- **The runs of the levels cut before the query event of depth `j`**. From one data of their
first level, the run with the coins shifted at depth `j` and the run with the coins have the same
history before the query event of depth `j`. The commitments may differ at depth `0`. -/
def TailBefore (τ : ℕ → E) (levels : List Level)
    (cs : List SwitchChallenges) (c : LastChallenges) : Prop :=
  ∀ {level : Level}, levels.head? = some level → ∀ (index : ℕ) (claimOf : E → Model.Claim)
    (h : List Ev), tailAt τ levels (sampleCount h) = (cs, c) → ∀ (cs₁ cs₂ : Commits),
    cs₁.length = index + 1 → cs₂.length = index + 1 →
    ∀ (weights data : List (List E)) (weightsOf : E → List (List E)),
    data.length = 2 ^ level.fold →
    (∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) →
    weights.length = 2 ^ level.fold →
    (∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) →
    (∀ ε, roundWeights level weightsOf ε = levelWeights level (scaleLanes ε weights)) →
    ∀ (j : ℕ) (y : ℕ → E) (b : ℕ → K) (t : TailCoins levels cs c),
    (j < cs.length → foldWeight (gammaAt cs c j) y = 0) → (j ≠ 0 → cs₁ = cs₂) →
    beforeQueries (queryCount h + j) (causalRun (onTape τ)
      (tailScript levels cs c data weightsOf (tailShift levels cs c j y b t))
      (Model.whirLevels index levels claimOf) cs₁ h).1 =
    beforeQueries (queryCount h + j) (causalRun (onTape τ)
      (tailScript levels cs c data weightsOf t)
      (Model.whirLevels index levels claimOf) cs₂ h).1

/-- **A code switch into levels shifted at depth `j`, cut before the query event of depth
`j + 1`**, from `TailBefore` of the next levels. -/
private theorem codeSwitch_before (τ : ℕ → E)
    (level next : Level) (more : List Level) (cs : List SwitchChallenges) (c : LastChallenges)
    (hmask' : next.maskLen = 2) (hnextTail : TailBefore τ (next :: more) cs c)
    (index : ℕ) (claimOf : E → Model.Claim) (h : List Ev)
    (htail : tailAt τ (next :: more) (switchAt τ level (sampleCount h)).2 = (cs, c))
    (cs₀ : Commits) (hlen : cs₀.length = index + 1) (weights : List (List E))
    (weightsOf : E → List (List E)) (lanes : List (List E)) {L : ℕ}
    (hlanes : ∀ lane ∈ lanes, lane.length = L) (hcount : lanes.length = 2 ^ level.fold)
    (hW : ∀ lane ∈ roundWeights level weightsOf (τ (sampleCount h)), lane.length = L)
    (hWc : (roundWeights level weightsOf (τ (sampleCount h))).length = 2 ^ level.fold)
    (hweight : roundWeights level weightsOf (τ (sampleCount h)) =
      levelWeights level (scaleLanes (τ (sampleCount h)) weights))
    (θ g : List E) (j : ℕ) {y : ℕ → E} (b : ℕ → K) (t : TailCoins (next :: more) cs c)
    (hy : j < cs.length → foldWeight (gammaAt cs c j) y = 0) :
    beforeQueries (queryCount h + (j + 1)) (causalRun (onTape τ)
      (Model.Prover.whirLevels (level :: next :: more)
        (levelsCoins (next :: more) cs c θ (tailShift (next :: more) cs c j y b t)) lanes g
        weightsOf)
      (Model.whirLevels index (level :: next :: more) claimOf) cs₀ h).1 =
    beforeQueries (queryCount h + (j + 1)) (causalRun (onTape τ)
      (Model.Prover.whirLevels (level :: next :: more) (levelsCoins (next :: more) cs c θ t) lanes g
        weightsOf)
      (Model.whirLevels index (level :: next :: more) claimOf) cs₀ h).1 := by
  have hγ : (switchAt τ level (sampleCount h)).1.γ.length = level.fold := length_tapeValues τ _ _
  have hF : ∀ (lanes : List (List E)), lanes.length = 2 ^ level.fold →
      (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes)).toList =
        (foldAll (switchAt τ level (sampleCount h)).1.γ lanes).getD 0 [] := fun lanes hc ↦
    toList_cellMajor (length_foldAll _ (by rw [hγ]; exact hc))
  have hF₁ := hF _ hcount
  have hFW := hF _ hWc
  have hnextW : ∀ ε, roundWeights next (fun _ ↦ Model.laneWeights next
      (Model.messageWeight level (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ
        (roundWeights level weightsOf (τ (sampleCount h))))).toList
        (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
        (switchAt τ level (sampleCount h)).1.lam (switchAt τ level (sampleCount h)).1.queries))
      ε = levelWeights next (scaleLanes ε (nextWeights level next weights
        (τ (sampleCount h)) (switchAt τ level (sampleCount h)).1.γ
        (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
        (switchAt τ level (sampleCount h)).1.lam (switchAt τ level (sampleCount h)).1.queries)) :=
    fun ε ↦ by
      rw [roundWeights_laneWeights next (Or.inl hmask'), hFW, hweight]
      rfl
  obtain ⟨r₁, coins₁, hco₁, hpad₁, hscript₁, -⟩ := whirLevels_levelsCoins_onTape τ
    htail θ ((foldAll (switchAt τ level (sampleCount h)).1.γ lanes).getD 0 [] ++ θ)
    (fun _ ↦ Model.laneWeights next
      (Model.messageWeight level (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ
        (roundWeights level weightsOf (τ (sampleCount h))))).toList
        (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
        (switchAt τ level (sampleCount h)).1.lam (switchAt τ level (sampleCount h)).1.queries))
    (tailShift (next :: more) cs c j y b t)
  obtain ⟨r₂, coins₂, hco₂, hpad₂, hscript₂, -⟩ := whirLevels_levelsCoins_onTape τ
    htail θ ((foldAll (switchAt τ level (sampleCount h)).1.γ lanes).getD 0 [] ++ θ)
    (fun _ ↦ Model.laneWeights next
      (Model.messageWeight level (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ
        (roundWeights level weightsOf (τ (sampleCount h))))).toList
        (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
        (switchAt τ level (sampleCount h)).1.lam (switchAt τ level (sampleCount h)).1.queries)) t
  have hhead : j ≠ 0 → r₁ = r₂ := fun hj ↦ by
    have e := congrArg (List.take 1) (take_levelsCoins_tailShift y b (next :: more) cs c θ j t)
    rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.one_le_iff_ne_zero.2 hj), hco₁,
      hco₂] at e
    simpa using e
  rw [hco₁, hco₂]
  refine run_codeSwitch_before τ level next more index _ claimOf h rfl cs₀ weightsOf
    lanes r₁ r₂ (hpad₁.trans hpad₂.symm) coins₁ coins₂ g g hlanes hcount hW hWc (by omega)
    fun claim h' hh' hq ↦ ?_
  rw [show queryCount h + (j + 1) = queryCount h' + j by omega, hF₁, hpad₁, hpad₂, hscript₁,
    hscript₂]
  refine hnextTail rfl (index + 1) (fun _ ↦ claim) h' (by rw [hh']; exact htail) _ _
    (by simp [hlen]) (by simp [hlen]) _ _ _ (length_cutLanes _ _) (length_mem_cutLanes _ _)
    (length_cutLanes _ _) (length_mem_cutLanes _ _) hnextW j y b t hy fun hj ↦ ?_
  rw [hhead hj]

/-- **`TailBefore` for levels with two mask cells.** -/
theorem tail_before (τ : ℕ → E) :
    ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges),
    (∀ l ∈ levels, l.maskLen = 2) → TailBefore τ levels cs c
  | [last], [], c, hmasks, level, hhead, index, claimOf, h, htape, cs₁, cs₂, _, _, weights, data,
      weightsOf, hdata, hdataLen, hweights, hweightsLen, hweight, j, y, b, t, _, hcs => by
    cases Option.some.inj hhead
    cases j with
    | zero =>
      rw [Nat.add_zero, beforeQueries_causalRun _ _ _ cs₁ cs₂,
        run_last_shift τ last c (hmasks last List.mem_cons_self) index claimOf h
          htape cs₂ weights data weightsOf hdata hdataLen hweights hweightsLen hweight t y b]
    | succ j =>
      rw [hcs (Nat.succ_ne_zero j)]
      rfl
  | level :: next :: more, ch :: cs, c, hmasks, level', hhead, index, claimOf, h, htape, cs₁, cs₂,
      hlen₁, hlen₂, weights, data, weightsOf, hdata, hdataLen, hweights, hweightsLen, hweight, j,
      y, b, (r, t), hy, hcs => by
    cases Option.some.inj hhead
    have hmask := hmasks level List.mem_cons_self
    cases j with
    | zero =>
      rw [Nat.add_zero, beforeQueries_causalRun _ _ _ cs₁ cs₂,
        run_codeSwitch_shift τ level next more ch cs c hmask index claimOf h htape cs₂
          weights data weightsOf hdata hdataLen hweights hweightsLen hweight (r, t)
          (hy (by simp)) b]
    | succ j =>
      obtain rfl := hcs (Nat.succ_ne_zero j)
      have htape' := htape
      simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape'
      obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape'
      have htail : tailAt τ (next :: more) (switchAt τ level (sampleCount h)).2 = (cs, c) :=
        Prod.ext htail₁ htail₂
      have hγ : (switchAt τ level (sampleCount h)).1.γ.length = level.fold :=
        length_tapeValues τ _ _
      obtain ⟨hcount, hlanes⟩ := levelLanes_lengths hdata hdataLen hγ r.1 r.2.1 hmask
      have hWlen := length_mem_levelWeights (.inl hmask)
        (length_mem_scaleLanes (τ (sampleCount h)) hweightsLen)
      have hWc : (levelWeights level (scaleLanes (τ (sampleCount h)) weights)).length =
          2 ^ level.fold := by
        simp [levelWeights, packLanes, scaleLanes, hweights, maskWeights]
      simp only [tailShift, tailScript]
      exact codeSwitch_before τ level next more cs c
        (hmasks next (List.mem_cons_of_mem _ List.mem_cons_self))
        (tail_before τ (next :: more) cs c
          fun l hl ↦ hmasks l (List.mem_cons_of_mem _ hl))
        index claimOf h htail cs₁ hlen₁ weights weightsOf _ hlanes (hcount.trans (by rw [hγ]))
        (by rw [hweight]; exact hWlen) (by rw [hweight]; exact hWc) (hweight _) _ [] j b t
        fun hj ↦ hy (by simpa using hj)
  | [], _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | [_], _ :: _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | _ :: _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _ => by
    first | simp at h | simp [tailAt] at h

/-- **The run of the opening cut before the query event of the level `j + 1`** (as in the proof of
`run_open`). A shift of the coins of the levels after `0` at depth `j` keeps the history before the
query event number `j + 1`, whatever the opened rows of depth `j`. -/
theorem openRun_before (τ : ℕ → E) {shape : Shape}
    (hvalid : shape.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (claims : List (List E × E))
    {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c))
    (words : Vector K (2 ^ shape.n)) (r : Level0Coins level ch)
    (t : TailCoins (next :: more) cs c) (j : ℕ) {y : ℕ → E}
    (hy : j < cs.length → foldWeight (gammaAt cs c j) y = 0) (b : ℕ → K) :
    beforeQueries (j + 1) (openRun (onTape τ) shape claims words
      ⟨seedLists r.2.1, maskLists r.1⟩ (levelsCoins (next :: more) cs c (List.ofFn r.2.2)
        (tailShift (next :: more) cs c j y b t))).1 =
    beforeQueries (j + 1) (openRun (onTape τ) shape claims words
      ⟨seedLists r.2.1, maskLists r.1⟩
      (levelsCoins (next :: more) cs c (List.ofFn r.2.2) t)).1 := by
  have htape' := htape
  simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape'
  obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape'
  have htail : tailAt τ (next :: more) (switchAt τ level 0).2 = (cs, c) := Prod.ext htail₁ htail₂
  have hγ : (switchAt τ level 0).1.γ.length = level.fold := length_tapeValues τ _ _
  obtain ⟨hcount, hlanesL, hweight0, hWlen, hWc⟩ := openLanes_lengths hvalid hl claims
    words hγ r.1 r.2.1
  obtain ⟨-, -, hmasks⟩ := zkLevels_masks hl
  simp only [openRun, hl, Model.Prover.proveWhir]
  rw [← level0Lanes_eq_levelLanes words (zkLevels_head hvalid hl).2 hγ,
    show j + 1 = queryCount ([] : List Ev) + (j + 1) from (Nat.zero_add _).symm]
  exact codeSwitch_before τ level next more cs c (hmasks next List.mem_cons_self)
    (tail_before τ (next :: more) cs c hmasks) 0 (Model.inputClaim level claims) []
    htail _ List.length_singleton _ _ _ hlanesL hcount (by rw [hweight0]; exact hWlen _)
    (by rw [hweight0]; exact hWc _) (hweight0 _) (List.ofFn r.2.2) [] j b t hy

/-! ## The probability of a hidden leaf -/

/-- The levels after the first have one challenge record each. -/
theorem length_tailAt (τ : ℕ → E) : ∀ (level : Level) (more : List Level) (p : ℕ),
    (tailAt τ (level :: more) p).1.length = more.length
  | _, [], _ => rfl
  | _, next :: more, _ => by simp only [tailAt, List.length_cons, length_tailAt τ next more]

/-- A level after `0` in scope has a domain of at least two points in `K` and longer than a lane. -/
private theorem tailDomain {shape : Shape} (hs : shape.Valid) {level next L : Level}
    {more : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    {j : ℕ}
    (hL : (next :: more)[j]? = some L) :
    1 ≤ L.logDomain ∧ L.logDomain < 64 ∧ L.laneLen < 2 ^ L.logDomain := by
  have hmem : L ∈ Model.zkLevels shape.n shape.logInvRate := by
    rw [hl]
    exact List.mem_cons_of_mem _ (List.mem_of_getElem? hL)
  have hdim := dimension_lt_of_zkLevels hs hmem
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h ↦ ?_, logDomain_lt_of_zkLevels hs hmem, hdim⟩
  rw [h, pow_zero, Nat.lt_one_iff, Level.laneLen] at hdim
  have := Nat.one_le_two_pow (n := L.mainVars)
  omega

/-- Level `0` has no aux cells. -/
private theorem aux_of_zkLevels {n logInvRate : ℕ} {first : Level} {rest : List Level}
    (hl : Model.zkLevels n logInvRate = first :: rest) : first.auxLen = 0 := by
  unfold Model.zkLevels at hl
  split_ifs at hl
  unfold Model.levelsWithQueries ladderShape at hl
  generalize (queryTable.getD (logInvRate - 1) []).getD (n - minVariables) [] = qs at hl
  cases qs with
  | nil => simp [levelsFrom] at hl
  | cons q qs =>
    simp only [levelsFrom] at hl
    obtain ⟨rfl, -⟩ := List.cons.inj hl
    rfl

/-- **The lanes of a leaf of a level after `0` given an event of the coins** ([CFW26] Lemma B.1 at
a level after `0`, on a fixed tape). If the event `A` of the honest coins and the target `W` are
kept by each shift at depth `j` along a seed vector `b` that is `1` at `v`, the lanes of the leaf at
`v` of the level `j + 1` equal `W` and `A` holds with at most `|E|^-(2^l - 1)` times the probability
of `A`, and `|E|^-(2^l)` at the last level, `l` its fold. -/
private theorem prEvent_tailLanes_le_of_shift (τ : ℕ → E) {shape : Shape}
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) {ch : SwitchChallenges}
    {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c)) (words : Vector K (2 ^ shape.n))
    {j : ℕ} {L : Level} (hL : (next :: more)[j]? = some L) (v : ℕ) (b : Fin L.seedLen → K)
    (hb : seedPart L (fun _ : Fin 1 ↦ v) b 0 = 1)
    (A : LaneRandomness K × List SwitchRandomness → Prop)
    (hA : ∀ (y : TailKernel cs c j L.fold)
      (z : Level0Coins level ch × TailCoins (next :: more) cs c),
      A (⟨seedLists z.1.2.1, maskLists z.1.1⟩, levelsCoins (next :: more) cs c (List.ofFn z.1.2.2)
        (tailShift (next :: more) cs c j (extendLanes y.1) (seedExtend b) z.2)) ↔
      A (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
        levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2))
    (W : LaneRandomness K × List SwitchRandomness → Fin (2 ^ L.fold) → E)
    (hW : ∀ (y : TailKernel cs c j L.fold)
      (z : Level0Coins level ch × TailCoins (next :: more) cs c),
      W (⟨seedLists z.1.2.1, maskLists z.1.1⟩, levelsCoins (next :: more) cs c (List.ofFn z.1.2.2)
        (tailShift (next :: more) cs c j (extendLanes y.1) (seedExtend b) z.2)) =
      W (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
        levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2)) :
    Pr{let x ← honestCoins shape}[A x ∧ (fun u : Fin (2 ^ L.fold) ↦
        (tailLeaf shape (level :: next :: more) (ch :: cs, c) words x j L v).getD u 0) =
          W x] ≤
      Pr{let x ← honestCoins shape}[A x] *
        ((Fintype.card E ^ (2 ^ L.fold - if j < more.length then 1 else 0) : ℕ) : ℝ≥0∞)⁻¹ := by
  have htape' := htape
  simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape'
  obtain ⟨⟨hch, htail₁⟩, htail₂⟩ := htape'
  have htail : tailAt τ (next :: more) (switchAt τ level 0).2 = (cs, c) := Prod.ext htail₁ htail₂
  have hcsLen : cs.length = more.length := htail₁ ▸ length_tailAt τ next more _
  have hγ : ch.γ.length = level.fold := hch ▸ length_tapeValues τ _ _
  obtain ⟨-, -, hmasks⟩ := zkLevels_masks hl
  rw [prEvent_honestCoins hl τ htape, prEvent_honestCoins hl τ htape]
  have core := prEvent_tailValues_mul_le τ hmasks htail hL
    (fun r ↦ level0NextData level next (firstData level words)
      ch.γ ch.betas r)
    (fun _ ↦ length_cutLanes _ _) (fun _ ↦ length_mem_cutLanes _ _) (seedExtend b)
    (by rw [seedValue_seedExtend]; exact hb)
    (fun z ↦ A (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
      levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2)) hA
    (fun z ↦ W (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
      levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2)) hW
  rw [hcsLen] at core
  refine le_mul_inv_of_mul_card_pow_le (by split_ifs <;> simp [Nat.one_le_two_pow])
    (le_trans ?_ core)
  gcongr
  refine prEvent_mono_of_support _ _ _ fun z _ h ↦ ⟨h.1, funext fun u ↦ ?_⟩
  have e := congrFun h.2 u
  simp only [tailLeaf, oracleLanes_levelsCoins τ level next more cs c _ htail] at e
  rw [← level0Lanes_eq_levelLanes words (aux_of_zkLevels hl) hγ, getD_map_laneValue] at e
  exact e

/-- Each level after `0` of each size and rate exponent in scope folds at least `4` lane bits. -/
private theorem tailLevels_bounds :
    ∀ n < maxVariables + 1, ∀ logInvRate < 5, minVariables ≤ n → 1 ≤ logInvRate →
    (Model.zkLevels n logInvRate).tail.all (fun l ↦ 4 ≤ l.fold) = true := by
  decide +kernel

/-- Each level after `0` of a size and rate exponent in scope folds at least `4` lane bits, has a
query and leaves `12` words of the first Keccak block of a leaf free. -/
theorem tailLevel_bounds {n logInvRate : ℕ} (hs : Shape.Valid ⟨n, logInvRate⟩) {level next : Level}
    {more : List Level} (hl : Model.zkLevels n logInvRate = level :: next :: more)
    {j : ℕ} {L : Level}
    (hL : (next :: more)[j]? = some L) :
    4 ≤ L.fold ∧ 1 ≤ L.queries ∧ 12 ≤ 3 * (min (2 ^ L.fold) (17 / 3) - 1) := by
  have h := tailLevels_bounds n (Nat.lt_succ_of_le hs.2.1) logInvRate (Nat.lt_succ_of_le hs.2.2.2)
    hs.1 hs.2.2.1
  rw [hl] at h
  simp only [List.tail_cons, List.all_eq_true, decide_eq_true_eq] at h
  have h4 := h L (List.mem_of_getElem? hL)
  have h16 : 16 ≤ 2 ^ L.fold := (Nat.pow_le_pow_right (by norm_num) h4).trans_eq' (by norm_num)
  refine ⟨h4, queries_pos_of_zkLevels hs (by
    rw [hl]; exact List.mem_cons_of_mem _ (List.mem_of_getElem? hL)), ?_⟩
  rw [min_eq_right (by omega)]

/-- **The words of a list at element `u`** are the words of its element `u`, `0` after it. -/
private theorem ofFn_getD_flatMap_toWords : ∀ (l : List E) (u : ℕ),
    List.ofFn (fun k : Fin 3 ↦ (l.flatMap toWords).getD (u * 3 + k) 0) = toWords (l.getD u 0)
  | [], u => by
    rw [List.flatMap_nil, List.getD_nil]
    simp [toWords]
  | a :: l, 0 => by
    rw [List.getD_cons_zero, List.flatMap_cons]
    refine List.ext_getElem (by rw [List.length_ofFn, length_toWords]) fun k h1 h2 ↦ ?_
    simp only [List.getElem_ofFn, zero_mul, zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
    rfl
  | a :: l, u + 1 => by
    rw [List.getD_cons_succ, ← ofFn_getD_flatMap_toWords l u, List.flatMap_cons]
    refine congrArg List.ofFn (funext fun k ↦ ?_)
    have h : (toWords a).length ≤ (u + 1) * 3 + k := by
      rw [length_toWords]
      omega
    rw [List.getD_append_right _ _ _ _ h, length_toWords]
    congr 1
    omega

/-! ## The first block of a leaf of a level after `0` -/

/-- The element `u` of a list whose first `17` words are `w`, for `3 (u + 1) ≤ 17`. -/
def wordsValue (w : Fin 17 → K) (u : ℕ) : E :=
  let word := fun i : ℕ ↦ if h : i < 17 then w ⟨i, h⟩ else 0
  E.ofLimbs (word (u * 3)) (word (u * 3 + 1)) (word (u * 3 + 2))

/-- An element `u` of a list whose first `17` words are `w` is `wordsValue w u`, for
`3 (u + 1) ≤ 17`. -/
theorem getD_of_words_eq {l : List E} {w : Fin 17 → K}
    (h : (fun i : Fin 17 ↦ (l.flatMap toWords).getD i 0) = w) {u : ℕ} (hu : u < 17 / 3) :
    l.getD u 0 = wordsValue w u := by
  have hc : ∀ k : Fin 3, (toWords (l.getD u 0)).getD k 0 =
      if h : u * 3 + k < 17 then w ⟨_, h⟩ else 0 := fun k ↦ by
    have hk : u * 3 + k < 17 := by omega
    rw [← ofFn_getD_flatMap_toWords, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp only [hk, ↓reduceDIte]
    exact congrFun h ⟨_, hk⟩
  exact E.ext_c (hc 0) (hc 1) (hc 2)

/-- **The first block of a leaf of a level after `0` given an event of the coins** ([CFW26] Lemma
B.1 on the elements of the first Keccak block, on a fixed tape). If the event `A` of the honest
coins and the target `W` are kept by each shift at depth `j` along a seed vector `b` that is `1` at
`v`, the elements `u < 17 / 3` of the leaf at `v` of the level `j + 1` equal `W` and `A` holds
with at most `|K|^-12` times the probability of `A`, if they leave `12` words free. -/
theorem prEvent_tailBlock_le_of_shift (τ : ℕ → E) {shape : Shape}
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) {ch : SwitchChallenges}
    {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c)) (words : Vector K (2 ^ shape.n))
    {j : ℕ} {L : Level} (hL : (next :: more)[j]? = some L)
    (h12 : 12 ≤ 3 * (min (2 ^ L.fold) (17 / 3) - 1)) (v : ℕ) (b : Fin L.seedLen → K)
    (hb : seedPart L (fun _ : Fin 1 ↦ v) b 0 = 1)
    (A : LaneRandomness K × List SwitchRandomness → Prop)
    (hA : ∀ (y : TailKernel cs c j L.fold)
      (z : Level0Coins level ch × TailCoins (next :: more) cs c),
      A (⟨seedLists z.1.2.1, maskLists z.1.1⟩, levelsCoins (next :: more) cs c (List.ofFn z.1.2.2)
        (tailShift (next :: more) cs c j (extendLanes y.1) (seedExtend b) z.2)) ↔
      A (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
        levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2))
    (W : LaneRandomness K × List SwitchRandomness → Fin (2 ^ L.fold) → E)
    (hW : ∀ (y : TailKernel cs c j L.fold)
      (z : Level0Coins level ch × TailCoins (next :: more) cs c),
      W (⟨seedLists z.1.2.1, maskLists z.1.1⟩, levelsCoins (next :: more) cs c (List.ofFn z.1.2.2)
        (tailShift (next :: more) cs c j (extendLanes y.1) (seedExtend b) z.2)) =
      W (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
        levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2)) :
    Pr{let x ← honestCoins shape}[A x ∧ ∀ u : Fin (2 ^ L.fold), u.val < 17 / 3 →
        (tailLeaf shape (level :: next :: more) (ch :: cs, c) words x j L v).getD u 0 =
          W x u] ≤
      Pr{let x ← honestCoins shape}[A x] * ((Fintype.card K ^ 12 : ℕ) : ℝ≥0∞)⁻¹ := by
  set m := min (2 ^ L.fold) (17 / 3)
  let W' (rest : Fin (2 ^ L.fold - m) → E) (x : LaneRandomness K × List SwitchRandomness)
      (u : Fin (2 ^ L.fold)) : E :=
    if h : u.val < 17 / 3 then W x u else rest ⟨u - m, by omega⟩
  calc _ ≤ Pr{let x ← honestCoins shape}[∃ rest, A x ∧ (fun u : Fin (2 ^ L.fold) ↦
        (tailLeaf shape (level :: next :: more) (ch :: cs, c) words x j L v).getD u 0) =
          W' rest x] := by
        refine prEvent_mono_of_support _ _ _ fun x _ h ↦
          ⟨fun i ↦ (tailLeaf shape (level :: next :: more) (ch :: cs, c) words x j L
            v).getD (m + i) 0, h.1, funext fun u ↦ ?_⟩
        simp only [W']
        split_ifs with hu
        · exact h.2 u hu
        · congr 1
          omega
    _ ≤ (Fintype.card (Fin (2 ^ L.fold - m) → E) : ℝ≥0∞) *
        (Pr{let x ← honestCoins shape}[A x] *
          ((Fintype.card E ^ (2 ^ L.fold - if j < more.length then 1 else 0) : ℕ) : ℝ≥0∞)⁻¹) :=
        prEvent_exists_le_card_mul _ _ fun rest ↦ prEvent_tailLanes_le_of_shift τ hl
          htape words hL v b hb A hA (W' rest) fun y z ↦ by simp only [W', hW y z]
    _ ≤ _ := by
        have hm : 2 ≤ m := by
          by_contra h
          rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h12
          omega
        have hmF : m ≤ 2 ^ L.fold := min_le_left _ _
        obtain ⟨d, hd, hdm⟩ : ∃ d, (2 ^ L.fold - if j < more.length then 1 else 0) =
            (2 ^ L.fold - m) + d ∧ m - 1 ≤ d := ⟨m - (if j < more.length then 1 else 0),
          by split_ifs <;> omega, by split_ifs <;> omega⟩
        rw [Fintype.card_fun, Fintype.card_fin, hd, pow_add, Nat.cast_mul,
          ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
          mul_left_comm, ← mul_assoc, mul_assoc, ENNReal.mul_inv_cancel_left (by positivity)
            (ENNReal.natCast_ne_top _)]
        gcongr _ * ?_
        refine ENNReal.inv_le_inv.2 (Nat.cast_le.2 ?_)
        rw [card_E_eq_pow, ← pow_mul]
        exact Nat.pow_le_pow_right Fintype.card_pos (h12.trans (Nat.mul_le_mul_left _ (by omega)))

/-- **A shift at depth `j` keeps the opening and the leaves of depth `j` outside `v`**: the prefix
`P` of the run on a tape and the leaves of depth `j` at the positions `us`, if `P` has at most
`j + 1` query events or `b` vanishes at the positions of depth `j`, and `b` vanishes at `us`. -/
private theorem tailShift_keeps {shape : Shape}
    (hvalid : shape.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) (τ : ℕ → E)
    {ch : SwitchChallenges}
    {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c)) (claims : List (List E × E))
    (words : Vector K (2 ^ shape.n)) {P : List Ev} {us : List ℕ} {j : ℕ} {L : Level}
    (hL : (next :: more)[j]? = some L) (b : Fin L.seedLen → K)
    (hbus : ∀ u ∈ us, seedPart L (fun _ : Fin 1 ↦ u) b 0 = 0)
    (hb0 : queryCount P ≤ j + 1 ∨
      ∀ q ∈ positionsOf cs c j, seedPart L (fun _ : Fin 1 ↦ q) b 0 = 0)
    (y : TailKernel cs c j L.fold)
    (z : Level0Coins level ch × TailCoins (next :: more) cs c) :
    (P <+: (openRun (onTape τ) shape claims words ⟨seedLists z.1.2.1, maskLists z.1.1⟩
      (levelsCoins (next :: more) cs c (List.ofFn z.1.2.2)
        (tailShift (next :: more) cs c j (extendLanes y.1) (seedExtend b) z.2))).1 ↔
      P <+: (openRun (onTape τ) shape claims words ⟨seedLists z.1.2.1, maskLists z.1.1⟩
        (levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2)).1) ∧
    ∀ u ∈ us, tailLeaf shape (level :: next :: more) (ch :: cs, c) words
        (⟨seedLists z.1.2.1, maskLists z.1.1⟩, levelsCoins (next :: more) cs c (List.ofFn z.1.2.2)
          (tailShift (next :: more) cs c j (extendLanes y.1) (seedExtend b) z.2)) j L u =
      tailLeaf shape (level :: next :: more) (ch :: cs, c) words
        (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
          levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2) j L u := by
  have htape' := htape
  simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape'
  obtain ⟨⟨-, htail₁⟩, htail₂⟩ := htape'
  have htail : tailAt τ (next :: more) (switchAt τ level 0).2 = (cs, c) := Prod.ext htail₁ htail₂
  obtain ⟨-, -, hmasks⟩ := zkLevels_masks hl
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rcases hb0 with hP | hb0
    · rw [← prefix_beforeQueries_iff hP, ← prefix_beforeQueries_iff hP (openRun _ _ _ _ _ _).1,
        openRun_before τ hvalid hl claims htape words z.1 z.2 j (fun h ↦ y.2 h)]
    · have hview : openViewAt shape words claims level next more ch cs c z.1
          (tailShift (next :: more) cs c j (extendLanes y.1) (seedExtend b) z.2) =
          openViewAt shape words claims level next more ch cs c z.1 z.2 := by
        simp only [openViewAt]
        rw [tailViewAt_tailShift τ _ _ (next :: more) cs c _ j hmasks htail rfl
          (nextWeights level next (firstWeights level claims ch.epsilon) ch.epsilon
            ch.γ ch.z ch.betas ch.lam ch.queries)
          (level0NextData level next (firstData level words)
            ch.γ ch.betas z.1) (length_cutLanes _ _)
          (length_mem_cutLanes _ _) (length_cutLanes _ _)
          (length_mem_cutLanes _ _) (fun h ↦ y.2 h) fun L' hL' q hq' ↦ ?_]
        rw [hL, Option.mem_def, Option.some.injEq] at hL'
        subst hL'
        rw [seedValue_seedExtend]
        exact hb0 q hq'
      rw [openRun_eq hl, openRun_eq hl]
      exact iff_of_eq (congrArg (fun o ↦ P <+: o.1)
        (run_open τ hvalid hl claims htape words words z.1 z.1 _ z.2 hview).1)
  · simp only [tailLeaf, oracleLanes_levelsCoins τ level next more cs c _ htail]
    exact map_laneValue_tailShift τ _ _ _ (next :: more) cs c _ j hmasks htail rfl hL _
      (length_cutLanes _ _) (length_mem_cutLanes _ _)
      (by rw [seedValue_seedExtend]; exact hbus u hu) z.2

/-- **The first block of a leaf of a level after `0` given a prefix and opened leaves, on a fixed
tape** ([CFW26] Lemma B.1 on the words of the first Keccak block). For a prefix `P` that has at
most `j + 1` query events, with leaves `us` of the opened positions of the level `j + 1` other
than `v`, or for a tape that does not open `v` at the level `j + 1`, with no leaves, the honest
coins give the prefix `P`, the words `ws` of the leaves `us` and the words `w` as the first `17`
words of the leaf at `v` of the level `j + 1` with at most `|K|^-12` times the probability of the
prefix and the leaves `us`. -/
theorem prEvent_tailBlock_prefix_rows_onTape_le
    {shape : Shape} (hvalid : shape.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) (τ : ℕ → E)
    (claims : List (List E × E)) (words : Vector K (2 ^ shape.n)) {P : List Ev} {us : List ℕ}
    {j : ℕ} {L : Level} (hL : (next :: more)[j]? = some L) {v : ℕ} (hv : v < 2 ^ L.logDomain)
    (hP : (queryCount P ≤ j + 1 ∧ (∀ u ∈ us, u ∈ positionsOf (tailAt τ (level :: next :: more) 0).1
      (tailAt τ (level :: next :: more) 0).2 (j + 1)) ∧ v ∉ us) ∨
      (us = [] ∧ v ∉ positionsOf (tailAt τ (level :: next :: more) 0).1
        (tailAt τ (level :: next :: more) 0).2 (j + 1)))
    (ws : ℕ → List K) (w : Fin 17 → K) :
    Pr{let x ← honestCoins shape}[P <+: (openRun (onTape τ) shape claims words x.1
        x.2).1 ∧
        (∀ u ∈ us, (tailLeaf shape (level :: next :: more)
          (tailAt τ (level :: next :: more) 0) words x j L u).flatMap toWords = ws u) ∧
        (fun i : Fin 17 ↦ ((tailLeaf shape (level :: next :: more)
          (tailAt τ (level :: next :: more) 0) words x j L v).flatMap toWords).getD i 0) = w] ≤
      Pr{let x ← honestCoins shape}[P <+: (openRun (onTape τ) shape claims words x.1
        x.2).1 ∧ ∀ u ∈ us, (tailLeaf shape (level :: next :: more)
          (tailAt τ (level :: next :: more) 0) words x j L u).flatMap toWords = ws u] *
        ((Fintype.card K ^ 12 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hs := hvalid
  have hpos := positionsOf_tailAt τ (level :: next :: more) 0 (j + 1) hL
  obtain ⟨ch, cs, c, htape⟩ : ∃ ch cs c, tailAt τ (level :: next :: more) 0 = (ch :: cs, c) :=
    ⟨_, _, _, rfl⟩
  rw [htape] at hP hpos ⊢
  obtain ⟨p', hpos⟩ := hpos
  obtain ⟨hdom1, hm, hdim⟩ := tailDomain hs hl hL
  have hq := queriesOk_positionsAt τ L hdom1 (by omega) p'
  rw [← hpos] at hq
  obtain ⟨b, hb1, hbus, hb0⟩ : ∃ b : Fin L.seedLen → K,
      seedPart L (fun _ : Fin 1 ↦ v) b 0 = 1 ∧
      (∀ u ∈ us, seedPart L (fun _ : Fin 1 ↦ u) b 0 = 0) ∧
      (queryCount P ≤ j + 1 ∨
        ∀ q ∈ positionsOf cs c j, seedPart L (fun _ : Fin 1 ↦ q) b 0 = 0) := by
    rcases hP with ⟨hP, husq, hvus⟩ | ⟨rfl, hvp⟩
    · obtain ⟨b, hb1, hb0⟩ := exists_seed_one_zero hm hdim
        (fun u hu ↦ hq.2 u (husq u hu)) hv hvus (by
          have : us.dedup.length ≤ (positionsOf cs c j).length :=
            ((List.nodup_dedup us).subperm fun u hu ↦ husq u (List.mem_dedup.1 hu)).length_le
          have h : (positionsOf cs c j).length = L.queries := hq.1
          rw [Level.seedLen]
          omega)
      exact ⟨b, hb1, hb0, .inl hP⟩
    · obtain ⟨b, hb1, hb0⟩ := exists_seed_one_zero hm hdim
        (queries := positionsOf cs c j) hq.2 hv hvp (by
          have := (List.dedup_sublist (positionsOf cs c j)).length_le
          have h : (positionsOf cs c j).length = L.queries := hq.1
          rw [Level.seedLen]
          omega)
      exact ⟨b, hb1, by simp, .inr hb0⟩
  refine le_trans (prEvent_mono_of_support _ _ _ fun x _ h ↦ ⟨⟨h.1, h.2.1⟩, fun u hu ↦
      getD_of_words_eq h.2.2 hu⟩) (prEvent_tailBlock_le_of_shift τ hl htape words hL
    (tailLevel_bounds hs hl hL).2.2 v b hb1
    (fun x ↦ P <+: (openRun (onTape τ) shape claims words x.1 x.2).1 ∧
      ∀ u ∈ us, (tailLeaf shape (level :: next :: more) (ch :: cs, c) words x j L
        u).flatMap toWords = ws u) (fun y z ↦ ?_) (fun _ u ↦ wordsValue w u) fun _ _ ↦ rfl)
  obtain ⟨hrun, hleaf⟩ := tailShift_keeps hvalid hl τ htape claims words hL b hbus
    hb0 y z
  exact and_congr hrun (forall₂_congr fun u hu ↦ by rw [hleaf u hu])

/-- **Two first blocks of a level after `0` given a prefix, on a fixed tape**. For a prefix `P`
that has at most `j + 1` query events, the honest coins give the prefix `P` and equal first `17`
words of the leaves of the level `j + 1` at `v ≠ v'` with at most `|K|^-12` times the probability
of `P`. -/
theorem prEvent_tailBlock_prefix_pair_onTape_le
    {shape : Shape} (hvalid : shape.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) (τ : ℕ → E)
    (claims : List (List E × E)) (words : Vector K (2 ^ shape.n)) {P : List Ev} {j : ℕ}
    {L : Level} (hL : (next :: more)[j]? = some L) (hP : queryCount P ≤ j + 1) {v v' : ℕ}
    (hv : v < 2 ^ L.logDomain) (hv' : v' < 2 ^ L.logDomain) (hvv : v ≠ v') :
    Pr{let x ← honestCoins shape}[P <+: (openRun (onTape τ) shape claims words x.1
        x.2).1 ∧
        (fun i : Fin 17 ↦ ((tailLeaf shape (level :: next :: more)
          (tailAt τ (level :: next :: more) 0) words x j L v).flatMap toWords).getD i 0) =
          fun i : Fin 17 ↦ ((tailLeaf shape (level :: next :: more)
            (tailAt τ (level :: next :: more) 0) words x j L v').flatMap toWords).getD i 0] ≤
      Pr{let x ← honestCoins shape}[P <+: (openRun (onTape τ) shape claims words x.1
        x.2).1] * ((Fintype.card K ^ 12 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hs := hvalid
  obtain ⟨ch, cs, c, htape⟩ : ∃ ch cs c, tailAt τ (level :: next :: more) 0 = (ch :: cs, c) :=
    ⟨_, _, _, rfl⟩
  rw [htape]
  obtain ⟨-, hm, hdim⟩ := tailDomain hs hl hL
  obtain ⟨-, hq, h12⟩ := tailLevel_bounds hs hl hL
  obtain ⟨b, hb1, hb0⟩ := exists_seed_one_zero hm hdim
    (queries := [v']) (by simpa using hv') hv (by simpa using hvv) (by simp [Level.seedLen]; omega)
  refine le_trans (prEvent_mono_of_support _ _ _ fun x _ e ↦ ⟨e.1, fun u hu ↦
      (getD_of_words_eq e.2 hu).trans (getD_of_words_eq rfl hu).symm⟩)
    (prEvent_tailBlock_le_of_shift τ hl htape words hL h12 v b hb1
      (fun x ↦ P <+: (openRun (onTape τ) shape claims words x.1 x.2).1) (fun y z ↦ ?_)
      (fun x u ↦ (tailLeaf shape (level :: next :: more) (ch :: cs, c) words x j L
        v').getD u 0) fun y z ↦ funext fun u ↦ ?_)
  · exact (tailShift_keeps hvalid hl τ htape claims words (us := []) hL b
      (by simp) (.inl hP) y z).1
  · have htape' := htape
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape'
    obtain ⟨⟨hch, htail₁⟩, htail₂⟩ := htape'
    have htail : tailAt τ (next :: more) (switchAt τ level 0).2 = (cs, c) :=
      Prod.ext htail₁ htail₂
    obtain ⟨-, -, hmasks⟩ := zkLevels_masks hl
    simp only [tailLeaf, oracleLanes_levelsCoins τ level next more cs c _ htail,
      getD_map_laneValue]
    rw [laneValue_tailShift τ _ _ _ (next :: more) cs c _ j hmasks htail rfl hL _
      (length_cutLanes _ _) (length_mem_cutLanes _ _) (fun h ↦ y.2 h) z.2 u, seedValue_seedExtend,
      hb0 v' List.mem_cons_self, map_zero, mul_zero, add_zero]

end

end LeanPcs.Zk
