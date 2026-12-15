/-
  LeanPcs.Complete.Levels

  The honest levels of an opening follow the verifier's program: the rounds, the code switches and
  the base case.
-/

module

public import LeanPcs.Complete.Follows
public import LeanPcs.Zk.Machine.Run
public import LeanPcs.Zk.Hvzk.Tail
import LeanPcs.Sound.Chain
import LeanVM.Protocol.Verifier.EqKernel
public import LeanVM.Protocol.Whir.Complete.Levels

/-!
# The honest levels

The honest program of a level (`Prover.sumcheckRounds`) runs leanVM's product sumcheck on the tables
`cellMajor` of its weights and lanes (`follows_prodSumcheck`). After the rounds the folded weight
is the verifier's `foldedWeight`, the claim is the pairing of the folded weight and lane, and an
opened leaf folds to the value of the folded lane. A code switch or the base case follows. The
checks of the verifier hold for every challenge, the pad weights `β` zero too.

* `dot_cellMajor`, `foldAllA_cellMajor`: the tables of lanes.
* `foldAll_roundWeights`, `laneSum_roundWeights`, `follows_rounds`: the rounds of a level.
* `laneSum_codeSwitch`, `follows_codeSwitch`: a code switch and the claim of the next lanes.
* `dot_extRow_levelWord`, `complete_levelWord`, `follows_base`: the leaves of a later level and
  the base case.
* `LevelOk`, `SwitchLeaves`, `follows_levels`: the levels by induction.
-/

namespace LeanPcs.Complete

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover LeanPcs.Zk Finset

@[expose] public section

/-! ## The tables of lanes -/

/-- Entry `i` of the table of lanes of one length is cell `i / |lanes|` of lane `i % |lanes|`. -/
theorem getD_cellMajor {lanes : List (List E)} {p : ℕ} (h : ∀ lane ∈ lanes, lane.length = p)
    {i : ℕ} (hi : i < p * lanes.length) :
    (cellMajor lanes).toList.getD i 0 =
      (lanes.getD (i % lanes.length) []).getD (i / lanes.length) 0 := by
  have hs := cellMajor_size h
  rw [List.getD_eq_getElem _ _ (by simpa [hs] using hi), Array.getElem_toList,
    cellMajor_getElem]

/-- **The pairing of the tables of lanes** is the claim `Σ_u ⟨W_u, M_u⟩` of the lanes. -/
theorem dot_cellMajor {W M : List (List E)} {p : ℕ} (hW : ∀ lane ∈ W, lane.length = p)
    (hM : ∀ lane ∈ M, lane.length = p) (hc : W.length = M.length) :
    dot (cellMajor W).toList (cellMajor M).toList = laneSum W M := by
  have hlW : (cellMajor W).toList.length = p * W.length := by
    rw [Array.length_toList, cellMajor_size hW]
  have hlM : (cellMajor M).toList.length = p * M.length := by
    rw [Array.length_toList, cellMajor_size hM]
  rw [dot_eq_sum_range (p := p * M.length) (by rw [hlW, hc]) hlM]
  rw [sum_congr rfl fun i hi ↦ by
    rw [getD_cellMajor hW (by rw [hc]; exact mem_range.1 hi), getD_cellMajor hM (mem_range.1 hi),
      hc]]
  rcases Nat.eq_zero_or_pos M.length with h0 | h0
  · simp [laneSum, h0]
  rw [sum_range_mul_divMod (fun v c ↦ (W.getD v []).getD c 0 * (M.getD v []).getD c 0) _ h0,
    sum_comm, laneSum]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [dot_eq_sum_range (p := p) (length_getD_of_forall hW (by rw [hc]; exact mem_range.1 hu))
    (length_getD_of_forall hM (mem_range.1 hu))]

/-- **The folded table of lanes** is the table of the folded lanes. -/
theorem foldAllA_cellMajor : ∀ (γ : List E) {lanes : List (List E)} {p : ℕ},
    (∀ lane ∈ lanes, lane.length = p) → lanes.length = 2 ^ γ.length →
    foldAllA γ (cellMajor lanes) = cellMajor (Zk.foldAll γ lanes)
  | [], _, _, _, _ => rfl
  | r :: γ, lanes, p, h, hc => by
    rw [foldAllA, List.foldl_cons, ← foldAllA,
      foldPairsA_cellMajor r h (h := 2 ^ γ.length) (by rw [hc, List.length_cons, pow_succ]; ring),
      foldAllA_cellMajor γ (foldLanePairs_length r h)
        (by simp [foldLanePairs, hc, pow_succ])]
    rfl

/-- The table of one lane is the lane. -/
theorem cellMajor_eq_toArray {lanes : List (List E)} (h : lanes.length = 1) :
    cellMajor lanes = (lanes.getD 0 []).toArray :=
  Array.ext' (by rw [toList_cellMajor h])

/-! ## The weights of the rounds -/

/-- `⟨ε w + s, l⟩ = ε ⟨w, l⟩ + ⟨s, l⟩`. -/
theorem dot_zipWith_affine (ε : E) {w s l : List E} {p : ℕ} (hw : w.length = p)
    (hs : s.length = p) (hl : l.length = p) :
    dot (List.zipWith (fun a b ↦ ε * a + b) w s) l = ε * dot w l + dot s l := by
  rw [dot_eq_sum_range (p := p) (by simp [hw, hs]) hl, dot_eq_sum_range hw hl,
    dot_eq_sum_range hs hl, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [getD_zipWith _ (by rw [hw]; exact mem_range.1 hc) (by rw [hs]; exact mem_range.1 hc)]
  ring

/-- `dot x` reads only the first `|x|` cells. -/
theorem dot_take_length : ∀ (x m : List E), dot x (m.take x.length) = dot x m
  | [], m => by simp [LeanPcs.dot_eq_sum]
  | a :: x, [] => by simp
  | a :: x, b :: m => by
    have ih := dot_take_length x m
    simp only [LeanPcs.dot_eq_sum, List.length_cons, List.take_succ_cons, List.zipWith_cons_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

/-- The mask weight of a lane, on the mask cells: zero on the main and seed cells and on the aux
cells. -/
theorem dot_maskCells (level : Level) (x l : List E) :
    dot (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ x ++
        List.replicate level.auxLen 0) l =
      dot x ((l.drop (2 ^ level.mainVars + level.seedLen)).take x.length) := by
  rw [dot_append, dot_append, dot_replicate_zero, dot_replicate_zero, dot_take_length]
  simp

/-- **The weights `sl` folded at `γ`** are `sl(γ)`. -/
theorem foldAll_maskWeights (mask : ℕ) : ∀ (γ : List E) (g : E),
    Zk.foldAll γ (maskWeights mask g γ.length) = [maskWeight mask (g + sumE γ)]
  | [], g => by simp [Zk.foldAll, maskWeights, sumE_eq, selectorPoint]
  | r :: γ, g => by
    rw [Zk.foldAll, List.foldl_cons, ← Zk.foldAll, List.length_cons, foldLanePairs_maskWeights,
      foldAll_maskWeights mask γ (g + r)]
    simp only [sumE_eq, List.sum_cons, add_assoc]

/-- Lane `u` of the weights of the rounds is `ε W_u + sl(u)` on the mask cells. -/
theorem getD_roundWeights (level : Level) {weights : List (List E)} (ε : E) {u : ℕ}
    (hu : u < weights.length) :
    (roundWeights level (fun _ ↦ weights) ε).getD u [] =
      List.zipWith (fun w s ↦ ε * w + s) (weights.getD u [])
        (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
          List.replicate level.auxLen 0) := by
  simp [roundWeights, List.getD_eq_getElem?_getD, hu]

/-- **The mask weights folded at `γ`**, cell by cell: `Σ_u eq(γ, u) sl(u) = sl(γ)` on the mask
cells, zero elsewhere. -/
theorem sum_eqKernel_maskCells (level : Level)
    (hmask : ∀ s, (maskWeight level.maskLen s).length = level.maskLen) {γ : List E}
    (hγ : γ.length = level.fold) (c : ℕ) :
    ∑ u ∈ range (2 ^ γ.length), (eqKernel γ).getD u 0 *
        (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
          List.replicate level.auxLen 0).getD c 0 =
      (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ maskWeight level.maskLen (sumE γ) ++
        List.replicate level.auxLen 0).getD c 0 := by
  have hlm : ∀ u, (laneMaskWeight level u).length = level.maskLen := fun u ↦ hmask _
  rcases lt_or_ge c (2 ^ level.mainVars + level.seedLen) with h1 | h1
  · have hz : ∀ u, (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
        laneMaskWeight level u ++ List.replicate level.auxLen 0).getD c 0 = 0 := fun u ↦ by
      rw [List.getD_append _ _ _ _ (by simp [hlm]; omega),
        List.getD_append _ _ _ _ (by simp; omega)]
      simp
    rw [sum_congr rfl fun u _ ↦ by rw [hz u, mul_zero], sum_const_zero,
      List.getD_append _ _ _ _ (by simp [hmask]; omega),
      List.getD_append _ _ _ _ (by simp; omega)]
    simp
  rcases lt_or_ge c (2 ^ level.mainVars + level.seedLen + level.maskLen) with h2 | h2
  · have hj : c - (2 ^ level.mainVars + level.seedLen) < level.maskLen := by omega
    rw [List.getD_append _ _ _ _ (by simp [hmask]; omega),
      List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
    rw [sum_congr rfl fun u _ ↦ by
      rw [List.getD_append _ _ _ _ (by simp [hlm]; omega),
        List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]]
    have hlen : ∀ lane ∈ maskWeights level.maskLen 0 γ.length, lane.length = level.maskLen := by
      simp only [maskWeights, List.mem_map]
      rintro _ ⟨u, -, rfl⟩
      exact hmask _
    have hf := foldAll_getD γ hlen (by simp [maskWeights]) hj
    rw [foldAll_maskWeights, zero_add] at hf
    simp only [List.getD_cons_zero] at hf
    rw [hf]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [maskWeights_getD _ _ (mem_range.1 hu), zero_add, laneMaskWeight, hγ]
  · have hz : ∀ u, (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
        laneMaskWeight level u ++ List.replicate level.auxLen 0).getD c 0 = 0 := fun u ↦ by
      rw [List.getD_append_right _ _ _ _ (by simp [hlm]; omega)]
      simp
    rw [sum_congr rfl fun u _ ↦ by rw [hz u, mul_zero], sum_const_zero,
      List.getD_append_right _ _ _ _ (by simp [hmask]; omega)]
    simp

/-- **The claim of the weights of the rounds**: `Σ_u ⟨ε W_u + sl(u), lane_u⟩ = μ̃ + ε μ`. -/
theorem laneSum_roundWeights (level : Level)
    (hmask : ∀ s, (maskWeight level.maskLen s).length = level.maskLen)
    {weights lanes : List (List E)}
    (hW : ∀ w ∈ weights, w.length = level.laneLen)
    (hL : ∀ lane ∈ lanes, lane.length = level.laneLen) (hc : weights.length = lanes.length)
    (ε : E) :
    laneSum (roundWeights level (fun _ ↦ weights) ε) lanes =
      roundMaskSum level lanes + ε * laneSum weights lanes := by
  have hlen : (roundWeights level (fun _ ↦ weights) ε).length = lanes.length := by
    simp [roundWeights, hc]
  simp only [laneSum, roundMaskSum, mul_sum]
  rw [sumE_eq, sum_zipIdx _ [], ← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  have hwu := length_getD_of_forall hW (by rw [hc]; exact hu)
  have hlu := length_getD_of_forall hL hu
  have hmw : (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
      List.replicate level.auxLen 0).length = level.laneLen := by
    simp only [List.length_append, List.length_replicate, laneMaskWeight, hmask,
      Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
    omega
  rw [getD_roundWeights level ε (hc ▸ hu), dot_zipWith_affine ε hwu hmw hlu, dot_maskCells,
    laneMaskWeight, hmask, add_comm]

/-- **The weight of the rounds folded at `γ`** is the verifier's `foldedWeight` of the claim:
`Σ_u eq(γ, u) (ε W_u + sl(u)) = ε Σ_u eq(γ, u) W_u + sl(γ)`. -/
theorem foldAll_roundWeights (level : Level)
    (hmask : ∀ s, (maskWeight level.maskLen s).length = level.maskLen) {claim : Model.Claim}
    (hW : ∀ w ∈ claim.weights, w.length = level.laneLen)
    (hWc : claim.weights.length = 2 ^ level.fold) (ε : E) {γ : List E}
    (hγ : γ.length = level.fold) :
    (Zk.foldAll γ (roundWeights level (fun _ ↦ claim.weights) ε)).getD 0 [] =
      Model.foldedWeight level claim ε γ := by
  have hmw : ∀ u, (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
      laneMaskWeight level u ++ List.replicate level.auxLen 0).length = level.laneLen := fun u ↦ by
    simp only [List.length_append, List.length_replicate, laneMaskWeight, hmask,
      Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
    omega
  have hRW : ∀ lane ∈ roundWeights level (fun _ ↦ claim.weights) ε,
      lane.length = level.laneLen := by
    simp only [roundWeights, List.mem_map]
    rintro _ ⟨⟨w, u⟩, hw, rfl⟩
    rw [List.length_zipWith, hW w (List.fst_mem_of_mem_zipIdx hw), hmw, min_self]
  have hRWc : (roundWeights level (fun _ ↦ claim.weights) ε).length = 2 ^ γ.length := by
    simp [roundWeights, hWc, hγ]
  have hmasks : (List.replicate (2 ^ level.mainVars + level.seedLen) (0 : E) ++
      maskWeight level.maskLen (sumE γ) ++ List.replicate level.auxLen 0).length =
      level.laneLen := by
    simp only [List.length_append, List.length_replicate, hmask, Level.laneLen,
      Level.seedMaskAuxLen, Level.seedMaskLen]
    omega
  have hcomb := fun {e : ℕ} (he : e < level.laneLen) ↦
    Sound.getD_combine he (eqKernel γ) claim.weights fun v hv ↦ (hW v hv).ge
  have hlen : ((Zk.foldAll γ (roundWeights level (fun _ ↦ claim.weights) ε)).getD 0 []).length =
      level.laneLen :=
    length_getD_of_forall (foldAll_length γ hRW) (by rw [length_foldAll γ hRWc]; exact Nat.one_pos)
  have hlen' : (Model.foldedWeight level claim ε γ).length = level.laneLen := by
    rw [Model.foldedWeight, List.length_zipWith,
      (hcomb (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_right _ _))).1, hmasks, min_self]
  refine List.ext_getElem (by rw [hlen, hlen']) fun c h1 h2 ↦ ?_
  have hc : c < level.laneLen := hlen ▸ h1
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, foldAll_getD γ hRW hRWc hc,
    Model.foldedWeight, getD_zipWith _ (by rw [(hcomb hc).1]; exact hc) (by rw [hmasks]; exact hc),
    (hcomb hc).2, LeanVM.Protocol.Verifier.eqKernel_length, mul_sum,
    ← sum_eqKernel_maskCells level hmask hγ c, ← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' : u < claim.weights.length := by rw [hWc, ← hγ]; exact mem_range.1 hu
  rw [getD_roundWeights level ε hu', getD_zipWith _ (by rw [length_getD_of_forall hW hu']; exact hc)
    (by rw [hmw]; exact hc)]
  ring

/-! ## The rounds of a level -/

/-- **The rounds of a level follow the verifier's** (ZOOK Construction 11.1 steps 1 to 3). The
prover's program sends the mask sum, receives `ε` and runs the rounds on the tables of the weights
`roundWeights` and of the lanes. If the claim of the lanes holds at each `ε`, the rounds end in the
verifier's folded weight `foldedWeight` and the folded lane, and the verifier's claim is their
pairing. -/
theorem follows_rounds {γ' δ : Type} {R : Commits → γ' → δ → Prop} (level : Level)
    (hmask : ∀ s, (maskWeight level.maskLen s).length = level.maskLen) {lanes : List (List E)}
    (hlanes : ∀ lane ∈ lanes, lane.length = level.laneLen)
    (hcount : lanes.length = 2 ^ level.fold) (claimOf : E → Model.Claim)
    (hW : ∀ ε, ∀ w ∈ (claimOf ε).weights, w.length = level.laneLen)
    (hWc : ∀ ε, (claimOf ε).weights.length = 2 ^ level.fold)
    (hclaim : ∀ ε, laneSum (claimOf ε).weights lanes = (claimOf ε).value)
    (F : Array E × Array E → Script γ') (G : Model.Folded → PcsProgram δ) (cs : Commits)
    (hk : ∀ ε γ, γ.length = level.fold →
      PcsFollows R (F ((Model.foldedWeight level (claimOf ε) ε γ).toArray,
          ((Zk.foldAll γ lanes).getD 0 []).toArray))
        (G ⟨γ, dot (Model.foldedWeight level (claimOf ε) ε γ) ((Zk.foldAll γ lanes).getD 0 []),
          Model.foldedWeight level (claimOf ε) ε γ⟩) cs) :
    PcsFollows R ((Prover.sumcheckRounds level lanes fun ε ↦ (claimOf ε).weights).bind F)
      ((LeanPcs.Model.rounds level claimOf).bind G) cs := by
  rw [rounds_bind]
  simp only [Prover.sumcheckRounds, foldRoundsA, Script.bind_eq, Script.bind_assoc, Script.ret_bind]
  refine PcsFollows.bind (fun cs₁ _ m h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ talks_readScalar (Follows.sendE_readE _ cs))
  obtain ⟨rfl, rfl⟩ := h
  refine PcsFollows.bind (fun cs₂ e e' h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ talks_sampleChallenge (Follows.sampleE_sampleE cs₁))
  obtain ⟨rfl, rfl⟩ := h
  have hRW : ∀ lane ∈ roundWeights level (fun _ ↦ (claimOf e).weights) e,
      lane.length = level.laneLen := by
    intro lane hlane
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hlane
    have hu' : u < (claimOf e).weights.length := by simpa [roundWeights] using hu
    rw [← List.getD_eq_getElem _ [], getD_roundWeights level e hu', List.length_zipWith,
      length_getD_of_forall (hW e) hu']
    simp only [List.length_append, List.length_replicate, laneMaskWeight, hmask,
      Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
    omega
  have hRWc : (roundWeights level (fun _ ↦ (claimOf e).weights) e).length = 2 ^ level.fold := by
    simp [roundWeights, hWc]
  have hsW : (cellMajor (roundWeights level (fun _ ↦ (claimOf e).weights) e)).size =
      2 ^ level.fold * level.laneLen := by
    rw [cellMajor_size hRW, hRWc, mul_comm]
  have hsM : (cellMajor lanes).size = 2 ^ level.fold * level.laneLen := by
    rw [cellMajor_size hlanes, hcount, mul_comm]
  have hstart : roundMaskSum level lanes + e * (claimOf e).value =
      dot (cellMajor (roundWeights level (fun _ ↦ (claimOf e).weights) e)).toList
        (cellMajor lanes).toList := by
    rw [dot_cellMajor hRW hlanes (by rw [hRWc, hcount]),
      laneSum_roundWeights level hmask (hW e) hlanes (by rw [hWc, hcount]), hclaim]
  change PcsFollows R ((sumcheckBy prodRound prodFold (List.replicate level.fold none)
      (cellMajor (roundWeights level (fun _ ↦ (claimOf e).weights) e), cellMajor lanes)).bind
        fun a ↦ F a.2) ((PcsProgram.lift (sumcheck
          (roundMaskSum level lanes + e * (claimOf e).value) 3
            (List.replicate level.fold none))).bind fun x ↦
            G ⟨x.1, x.2, Model.foldedWeight level (claimOf e) e x.1⟩) cs₂
  rw [hstart]
  refine PcsFollows.bind (fun cs₃ a b h ↦ ?_) _ _ _ (PcsFollows.lift _ _ _ (talks_sumcheck _ _ _)
    (follows_prodSumcheck cs₂ level.fold level.laneLen _ _ hsW hsM))
  obtain ⟨rfl, -, hl, hab, hb⟩ := h
  rw [hab]
  rw [foldAllA_cellMajor _ hRW (by rw [hRWc, hl]), foldAllA_cellMajor _ hlanes
    (by rw [hcount, hl])] at hb ⊢
  have hfW := length_foldAll b.1 (lanes := roundWeights level (fun _ ↦ (claimOf e).weights) e)
    (by rw [hRWc, hl])
  have hfL := length_foldAll b.1 (lanes := lanes) (by rw [hcount, hl])
  rw [toList_cellMajor hfW, toList_cellMajor hfL,
    foldAll_roundWeights level hmask (hW e) (hWc e) e hl] at hb
  rw [cellMajor_eq_toArray hfW, cellMajor_eq_toArray hfL,
    foldAll_roundWeights level hmask (hW e) (hWc e) e hl]
  obtain ⟨γ, v⟩ := b
  simp only at hb hl
  rw [hb]
  exact hk e γ hl

/-! ## The code switch -/

/-- **The claim of the next lanes** is the pairing of the next message and its weight: the lane
weights `laneWeights` are zero on the seed and mask cells. -/
theorem laneSum_laneWeights_levelLanes (next : Level) {MW M : List E}
    (hW : MW.length = (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold)
    (hM : M.length = (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold) {r : LaneRandomness E}
    (hr : LanesFit next r) :
    laneSum (Model.laneWeights next MW) (Model.Prover.levelLanes next M.toArray r) = dot MW M := by
  rw [← laneSum_cutLanes next hW hM]
  simp only [laneSum, Model.Prover.levelLanes, cutLanes, Model.laneWeights, Level.messageIndex,
    List.length_map, List.length_range]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
    Option.map_some, Option.getD_some, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  rw [List.range_add, List.map_append, List.map_append, List.map_map, List.map_map]
  have hS : ((r.seeds[u]?.getD []) ++ laneMask next.fold u r.sigma).length =
      (List.replicate next.seedMaskLen (0 : E)).length := by
    have h1 := hr.1 u hu
    rw [List.getD_eq_getElem?_getD] at h1
    rw [List.length_append, h1, length_laneMask u hr.2, List.length_replicate,
      Level.seedMaskLen]
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    dot_append_append _ _ (by simp), ← List.append_assoc (r.seeds[u]?.getD []),
    dot_append_append _ _ hS.symm, dot_replicate_zero, zero_add,
    dot_append_append _ _ (by simp)]
  rfl

/-- **The value of the next claim**: the next lanes pair with the weight of the next message
to `⟨w', F⟩ + λ (⟨eq(z, ·), F⟩ + ⟨β, r_ood⟩) + Σ_q λ^(q+2) P_F(x_q)`. -/
theorem laneSum_codeSwitch {level next : Level}
    (hm : level.logDomain < 64) (hdim : level.laneLen ≤ 2 ^ level.logDomain)
    (hmain : level.mainVars = next.fold + next.mainVars)
    (hpad : level.seedMaskAuxLen + level.padLen = 2 ^ next.fold * next.auxLen) {w' F : List E}
    (hw' : w'.length = level.laneLen) (hF : F.length = level.laneLen) {z betas pad : List E}
    (hz : z.length = level.logLaneLen) (hbetas : betas.length = level.padLen)
    (hpadLen : pad.length = level.padLen) (lam : E) (queries : List ℕ) {r : LaneRandomness E}
    (hr : LanesFit next r) :
    laneSum (Model.laneWeights next (Model.messageWeight level w' z betas lam queries))
        (Model.Prover.levelLanes next (F ++ pad).toArray r) =
      dot w' F + lam * (dot (eqKernel z) F + dot betas pad) +
        ∑ q ∈ range queries.length, (powersFrom (lam * lam) lam queries.length).getD q 0 *
          laneValue level F (queries.getD q 0) := by
  have hlen : (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold = level.laneLen + level.padLen := by
    simp only [Level.laneLen, hmain, pow_add] at hpad ⊢
    rw [add_assoc, hpad]
    ring
  rw [laneSum_laneWeights_levelLanes next (by simp [Model.messageWeight, hw', hbetas, hlen])
    (by simp [hF, hpadLen, hlen]) hr, dot_messageWeight hm hdim hw' hF hz]

/-- **The code switch follows the verifier's** (ZOOK Construction 11.1 step 4). After the rounds
gave the folded weight `w'` and the folded lane `F`, the prover's program commits the next lanes,
receives `z` and `β`, sends `y`, grinds, receives the queries and `λ` and opens the queried leaves
of commitment `index`. If each leaf of that commitment is its row and folds by `eq(γ, ·)` to the
value of `F` at its position, the next claim holds on the next lanes. -/
theorem follows_codeSwitch {γ' δ : Type} {R : Commits → γ' → δ → Prop}
    (index : ℕ) {level next : Level} (hm : level.logDomain < 64)
    (hdim : level.laneLen ≤ 2 ^ level.logDomain) (hq : level.queries ≠ 0)
    (hmain : level.mainVars = next.fold + next.mainVars)
    (hpad : level.seedMaskAuxLen + level.padLen = 2 ^ next.fold * next.auxLen) {γ w' F : List E}
    (hw' : w'.length = level.laneLen) (hF : F.length = level.laneLen)
    (r : SwitchRandomness) (hr : r.pad.length = level.padLen)
    (hfit : LanesFit next r.nextRandomness)
    {cs : Commits} {c : ℕ × ℕ × Word} (hc : cs[index]? = some c) (hc1 : c.1 = level.logDomain)
    (hleaf : ∀ q < 2 ^ level.logDomain, c.2.1 ≤ (c.2.2 q).length ∧
      (c.2.2 q).take c.2.1 = c.2.2 q ∧
      dot (eqKernel γ) (Model.leafLanes index (c.2.2 q)) = laneValue level F q)
    (K : List (List E) × List (List E) → Script γ') (G : Model.Claim × List E → PcsProgram δ)
    (hk : ∀ (z betas : List E) (lam : E) (queries : List ℕ), betas.length = level.padLen →
      ∀ claim : Model.Claim,
        claim.weights = Model.laneWeights next (Model.messageWeight level w' z betas lam queries) →
        laneSum claim.weights
            (Model.Prover.levelLanes next (F ++ r.pad).toArray r.nextRandomness) = claim.value →
        PcsFollows R
          (K (Model.Prover.levelLanes next (F ++ r.pad).toArray r.nextRandomness, claim.weights))
          (G (claim, betas)) (cs ++ [switchCommit next r F])) :
    PcsFollows R ((Model.Prover.codeSwitch level next (w'.toArray, F.toArray) r).bind K)
      ((Model.codeSwitch index level next ⟨γ, dot w' F, w'⟩).bind G) cs := by
  simp only [Model.Prover.codeSwitch, LeanPcs.Model.codeSwitch, Script.bind_assoc, Script.ret_bind,
    bind, pure, pcsBind_assoc, PcsProgram.bind, MonadLift.monadLift, MonadLiftT.monadLift, liftM,
    monadLift]
  have hidx : index < cs.length := (List.getElem?_eq_some_iff.1 hc).1
  refine PcsFollows.bind (fun cs₁ _ _ h ↦ ?_) _ _ _ (PcsFollows.commitS_readCommitment _ _ _ cs)
  subst h
  refine PcsFollows.bind (fun cs₂ z z' h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ (talks_sampleChallenges _) (Follows.sampleN_sampleN _ _))
  obtain ⟨rfl, rfl, hz⟩ := h
  refine PcsFollows.bind (fun cs₃ betas b' h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ (talks_sampleChallenges _) (Follows.sampleN_sampleN _ _))
  obtain ⟨rfl, rfl, hb⟩ := h
  refine PcsFollows.bind (fun cs₄ _ y h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ talks_readScalar (Follows.sendE_readE _ _))
  obtain ⟨rfl, rfl⟩ := h
  refine PcsFollows.grind_bind _ (samplesFirst_sampleQueries hq _) ?_
  refine PcsFollows.bind (fun cs₅ qs qs' h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ (talks_sampleQueries _ _) (follows_sampleQueries _ _ _))
  obtain ⟨rfl, rfl, hqs⟩ := h
  refine PcsFollows.bind (fun cs₆ lam lam' h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ talks_sampleChallenge (Follows.sampleE_sampleE _))
  obtain ⟨rfl, rfl⟩ := h
  have hc' : (cs ++ [switchCommit next r F])[index]? = some c := by
    rw [List.getElem?_append_left hidx]; exact hc
  have hans : answerOf (cs ++ [switchCommit next r F]) index qs =
      some (qs.map fun p ↦ c.2.2 (p % 2 ^ c.1)) := by simp [answerOf, hc']
  refine PcsFollows.bind (fun cs₇ rows rows' h ↦ ?_) _ _ _
    (PcsFollows.queryS_queryOpenings (complete := fun _ leaf ↦ leaf) hans fun c' hc'' q hq ↦ ?_)
  · obtain ⟨rfl, rfl, rfl⟩ := h
    refine hk z betas lam qs hb ⟨_, _⟩ rfl ?_
    show laneSum (Model.laneWeights next (Model.messageWeight level w' z betas lam qs))
      (Model.Prover.levelLanes next (F ++ r.pad).toArray r.nextRandomness) = _
    rw [laneSum_codeSwitch hm hdim hmain hpad hw' hF hz hb hr lam qs hfit]
    congr 1
    rw [dot_eq_sum_range (p := qs.length) (Sound.length_powersFrom _ _ _) (by simp)]
    refine sum_congr rfl fun q hq ↦ ?_
    have hq := mem_range.1 hq
    have hlt := hqs _ (List.getElem_mem hq)
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq,
      Option.map_some, Option.getD_some]
    rw [hc1, Nat.mod_eq_of_lt hlt, (hleaf _ hlt).2.2]
  · rw [List.getElem?_append_left hidx, hc] at hc''
    cases hc''
    have hlt := hqs q hq
    exact ⟨hc1 ▸ hlt, (hleaf q hlt).1, (hleaf q hlt).2.1⟩

/-! ## The leaves of a later level -/

/-- **A leaf of a later level folds to the folded lane**: `extRow` of the leaf of `levelWord`
reads the values of the lanes at its position, and `Σ_u eq(γ, u) P_u(x) = P_F(x)`. -/
theorem dot_extRow_levelWord {level : Level}
    (hm : level.logDomain < 64) (hdim : level.laneLen ≤ 2 ^ level.logDomain)
    {lanes : List (List E)} (hlanes : ∀ lane ∈ lanes, lane.length = level.laneLen)
    {γ : List E} (hcount : lanes.length = 2 ^ γ.length) {q : ℕ} (hq : q < 2 ^ level.logDomain) :
    dot (eqKernel γ) (extRow (Model.Prover.levelWord (lanes.map (Model.Prover.encode level)) q)) =
      laneValue level ((Zk.foldAll γ lanes).getD 0 []) q := by
  rw [Zk.extRow_levelWord, laneValue_foldAll level γ hlanes hcount,
    dot_eq_sum_range (p := 2 ^ γ.length) (LeanVM.Protocol.Verifier.eqKernel_length γ)
      (by simp [hcount])]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  rw [← hcount] at hu
  simp only [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hu, Option.map_some, Option.getD_some, Function.comp_apply]
  rw [← List.getD_eq_getElem?_getD, encode_getD hm hdim
    (hlanes _ (List.getElem_mem hu)).le hq]

/-! ## The base case -/

/-- A check that holds, then more. -/
theorem lift_require_bind {α : Type} {c : Prop} [Decidable c] (hc : c)
    (G : Unit → PcsProgram α) : (PcsProgram.lift (VerifierProgram.require c)).bind G = G () := by
  simp [VerifierProgram.require, hc, PcsProgram.lift]

/-- **The completion of the last level**: the row of the lanes completed by
`g(x) = P_answer(x) + γ* F(x)` is the leaf of the lanes and `g`, for `answer = g + γ* F`. -/
theorem complete_levelWord {level : Level}
    (hm : level.logDomain < 64) (hdim : level.laneLen ≤ 2 ^ level.logDomain)
    {lanes : List (List E)} (hlanes : ∀ lane ∈ lanes, lane.length = level.laneLen)
    {γ : List E} (hcount : lanes.length = 2 ^ γ.length) {g : List E}
    (hg : g.length = level.laneLen) (gs : E) {q : ℕ} (hq : q < 2 ^ level.logDomain) :
    let F := (Zk.foldAll γ lanes).getD 0 []
    let answer := List.zipWith (fun s f ↦ s + gs * f) g F
    let row := Model.Prover.levelWord (lanes.map (Model.Prover.encode level)) q
    let x := Model.lanePoly level answer (Model.whatAt level q) +
      gs * dot (eqKernel γ) (extRow row)
    row ++ [x.c0, x.c1, x.c2] =
      Model.Prover.levelWord ((lanes ++ [g]).map (Model.Prover.encode level)) q := by
  intro F answer row x
  have hF : F.length = level.laneLen :=
    length_getD_of_forall (foldAll_length γ hlanes)
      (by rw [length_foldAll γ hcount]; exact Nat.one_pos)
  have hlen : answer.length = level.laneLen := by simp [answer, hg, hF]
  have hp : Model.lanePoly level answer (Model.whatAt level q) =
      (Model.Prover.encode level answer).getD q 0 := by
    simp [Model.Prover.encode, Array.getD_eq_getD_getElem?, hq]
  have hx : x = (Model.Prover.encode level g).getD q 0 := by
    simp only [x, row, hp, encode_getD hm hdim hlen.le hq, encode_getD hm hdim hg.le hq,
      answer, laneValue_zipWith level gs (hg.trans hF.symm) q,
      dot_extRow_levelWord hm hdim hlanes hcount hq]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hx]
  simp [row, Model.Prover.levelWord, List.flatMap_append]

/-- **The base case follows the verifier's** (ZOOK Construction 11.1 step 5). The prover's program
sends `μ* = ⟨w', g⟩`, receives `γ*`, sends `answer = g + γ* F`, grinds, receives the queries, runs
the sumcheck on the main cells and opens the queried leaves of the last commitment, which holds the
lanes and `g`. The verifier's claim `⟨w', answer⟩ = μ* + γ* ⟨w', F⟩` is the sumcheck's, and the
completion `g(x) = P_answer(x) + γ* F(x)` of each opened row is the committed leaf, in
characteristic two. -/
theorem follows_base (index : ℕ) {level : Level}
    (hm : level.logDomain < 64) (hdim : level.laneLen ≤ 2 ^ level.logDomain)
    (hq : level.queries ≠ 0) {γ w' g : List E} {lanes : List (List E)}
    (hlanes : ∀ lane ∈ lanes, lane.length = level.laneLen)
    (hcount : lanes.length = 2 ^ level.fold) (hγ : γ.length = level.fold)
    (hw' : w'.length = level.laneLen) (hg : g.length = level.laneLen) {cs : Commits}
    (hc : cs[index]? = some (level.logDomain, 3 * 2 ^ level.fold,
      Model.Prover.levelWord ((lanes ++ [g]).map (Model.Prover.encode level)))) :
    PcsFollows (fun _ _ _ ↦ True)
      (Prover.baseCase level (w'.toArray, ((Zk.foldAll γ lanes).getD 0 []).toArray) g)
      ((LeanPcs.Model.baseCase index level
        ⟨γ, dot w' ((Zk.foldAll γ lanes).getD 0 []), w'⟩).bind fun _ ↦
          PcsProgram.ret ([] : List (List E)))
      cs := by
  set F := (Zk.foldAll γ lanes).getD 0 [] with hFdef
  have hF : F.length = level.laneLen :=
    length_getD_of_forall (foldAll_length γ hlanes)
      (by rw [length_foldAll γ (by rw [hcount, hγ])]; exact Nat.one_pos)
  simp only [Prover.baseCase, LeanPcs.Model.baseCase, Script.bind_assoc,
    Script.ret_bind, bind, pure, pcsBind_assoc, PcsProgram.bind, MonadLift.monadLift,
    MonadLiftT.monadLift, liftM, monadLift, foldRoundsA]
  refine PcsFollows.bind (fun cs₁ _ m h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ talks_readScalar (Follows.sendE_readE _ cs))
  obtain ⟨hcs, rfl⟩ := h
  rw [hcs]
  refine PcsFollows.bind (fun cs₂ gs gs' h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ talks_sampleChallenge (Follows.sampleE_sampleE cs))
  obtain ⟨hcs, rfl⟩ := h
  rw [hcs]
  have hlen : (List.zipWith (fun s f ↦ s + gs * f) g F).length = level.laneLen := by
    simp [hg, hF]
  have hsend := Follows.sendList_readN cs (List.zipWith (fun s f ↦ s + gs * f) g F)
  rw [hlen] at hsend
  refine PcsFollows.bind (fun cs₃ _ ans h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ (talks_readScalars _) hsend)
  obtain ⟨hcs, rfl⟩ := h
  rw [hcs]
  refine PcsFollows.grind_bind _ (samplesFirst_sampleQueries hq _) ?_
  refine PcsFollows.bind (fun cs₅ qs qs' h ↦ ?_) _ _ _
    (PcsFollows.lift _ _ _ (talks_sampleQueries _ _) (follows_sampleQueries _ _ cs))
  obtain ⟨hcs, rfl, hqs⟩ := h
  rw [hcs]
  have hmainle : 2 ^ level.mainVars ≤ level.laneLen := Nat.le_add_right _ _
  set answer := List.zipWith (fun s f ↦ s + gs * f) g F with hanswer
  have hsW : (w'.toArray.extract 0 (2 ^ level.mainVars)).size = 2 ^ level.mainVars * 1 := by
    simp [hw', hmainle]
  have hsA : (answer.take (2 ^ level.mainVars)).toArray.size = 2 ^ level.mainVars * 1 := by
    simp [hlen, hmainle]
  have hxw : (w'.toArray.extract 0 (2 ^ level.mainVars)).toList = w'.take (2 ^ level.mainVars) := by
    simp
  have hstart : dot w' g + gs * dot w' F +
      dot (w'.drop (2 ^ level.mainVars)) (answer.drop (2 ^ level.mainVars)) =
      dot (w'.toArray.extract 0 (2 ^ level.mainVars)).toList
        (answer.take (2 ^ level.mainVars)).toArray.toList := by
    have h1 : dot w' answer = dot w' g + gs * dot w' F :=
      dot_baseAnswer w' gs (hg.trans hF.symm)
    have h2 : dot w' answer =
        dot (w'.take (2 ^ level.mainVars)) (answer.take (2 ^ level.mainVars)) +
        dot (w'.drop (2 ^ level.mainVars)) (answer.drop (2 ^ level.mainVars)) := by
      conv_lhs => rw [← List.take_append_drop (2 ^ level.mainVars) w',
        ← List.take_append_drop (2 ^ level.mainVars) answer]
      exact dot_append_append _ _ (by simp [hw', hlen, hmainle])
    rw [hxw, List.toList_toArray, ← h1, h2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hstart]
  refine PcsFollows.bind (fun cs₆ a b h ↦ ?_) _ _ _ (PcsFollows.lift _ _ _ (talks_sumcheck _ _ _)
    (follows_prodSumcheck cs level.mainVars 1 _ _ hsW hsA))
  obtain ⟨hcs, -, hbl, -, hb⟩ := h
  rw [hcs]
  rw [lift_require_bind (by
    rw [hb, dot_foldAllA b.1 _ _ (by rw [hsW, hbl, mul_one]) (by rw [hsA, hbl, mul_one]), hxw,
      List.toList_toArray])]
  obtain ⟨c, hc'⟩ : ∃ c, cs[index]? = some c := ⟨_, hc⟩
  have hans : answerOf cs index qs = some (qs.map fun p ↦
      (Model.Prover.levelWord ((lanes ++ [g]).map (Model.Prover.encode level)))
        (p % 2 ^ level.logDomain)) := by
    simp [answerOf, hc]
  have hcount' : lanes.length = 2 ^ γ.length := by rw [hcount, hγ]
  show PcsFollows _ (Script.queryS.bind fun _ ↦ .ret ()) _ cs
  refine PcsFollows.bind (F := fun _ ↦ Script.ret ()) (G := fun _ ↦ PcsProgram.ret [])
    (R := fun _ _ _ ↦ True) (fun _ _ _ _ ↦ trivial) _ _ _
    (PcsFollows.queryS_queryOpenings hans fun c' hc'' q hq' ↦ ?_)
  rw [hc] at hc''
  cases hc''
  have hlt := hqs q hq'
  have hrow := complete_levelWord hm hdim hlanes hcount' hg gs hlt
  have hwlen : (Model.Prover.levelWord (lanes.map (Model.Prover.encode level)) q).length =
      3 * 2 ^ level.fold := by
    simp only [Model.Prover.levelWord, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_map]
    rw [show ((fun _ ↦ 3) ∘ Model.Prover.encode level) = fun _ ↦ 3 from rfl, List.map_const',
      List.sum_replicate, hcount, smul_eq_mul, mul_comm]
  refine ⟨hlt, ?_, ?_⟩
  · dsimp only
    rw [← hrow]; simp [hwlen]
  · dsimp only
    rw [← hrow, List.take_left' hwlen]

/-! ## The levels -/

/-- A leaf of a later level has three words for each code. -/
theorem length_levelWord_map (level : Level) (lanes : List (List E))
    (q : ℕ) :
    (Model.Prover.levelWord (lanes.map (Model.Prover.encode level)) q).length =
      3 * lanes.length := by
  simp only [Model.Prover.levelWord, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_map]
  rw [show ((fun _ ↦ 3) ∘ Model.Prover.encode level) = fun _ ↦ 3 from rfl, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_comm]

/-- The weight of the folded lane has a weight for each cell. -/
theorem length_foldedWeight (level : Level)
    (hmask : ∀ s, (maskWeight level.maskLen s).length = level.maskLen) {claim : Model.Claim}
    (hW : ∀ w ∈ claim.weights, w.length = level.laneLen) (ε : E) (γ : List E) :
    (Model.foldedWeight level claim ε γ).length = level.laneLen := by
  rw [Model.foldedWeight, List.length_zipWith, (Sound.getD_combine (len := level.laneLen) (e := 0)
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_right _ _)) (eqKernel γ) claim.weights
      fun v hv ↦ (hW v hv).ge).1]
  simp only [List.length_append, List.length_replicate, hmask, Level.laneLen,
    Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

/-- The facts of a level that the honest levels read: its domain in `K`, a lane no longer than
the domain, a query, and a mask weight for each mask cell. -/
def LevelOk (level : Level) : Prop :=
  level.logDomain < 64 ∧ level.laneLen ≤ 2 ^ level.logDomain ∧ level.queries ≠ 0 ∧
    ∀ s, (maskWeight level.maskLen s).length = level.maskLen

/-- **The leaves of the commitment of a level with a code switch**: commitment `index` has the
leaves of the level, each its own row, and each folds by `eq(γ, ·)` to the value of the folded
lanes at its position. -/
def SwitchLeaves (index : ℕ) (level : Level)
    (lanes : List (List E)) (cs : Commits) : Prop :=
  ∃ c, cs[index]? = some c ∧ c.1 = level.logDomain ∧ ∀ q < 2 ^ level.logDomain,
    c.2.1 ≤ (c.2.2 q).length ∧
    (c.2.2 q).take c.2.1 = c.2.2 q ∧ ∀ γ : List E, γ.length = level.fold →
        dot (eqKernel γ) (Model.leafLanes index (c.2.2 q)) =
          laneValue level ((Zk.foldAll γ lanes).getD 0 []) q

/-- **The honest levels follow the verifier's** from level `index` on, by induction on the levels.
The lanes of the first satisfy its claim at each `ε`, its commitment holds its leaves, and the
coins fit the levels. -/
theorem follows_levels :
    ∀ (level : Level) (more : List Level) (index : ℕ) (claimOf : E → Model.Claim) (cs : Commits)
      (coins : List SwitchRandomness) (lanes : List (List E)) (g : List E),
    (∀ l ∈ level :: more, LevelOk l) → ShapeChain (level :: more) →
    CoinsFit (level :: more) coins → (∀ lane ∈ lanes, lane.length = level.laneLen) →
    lanes.length = 2 ^ level.fold → (∀ ε, ∀ w ∈ (claimOf ε).weights, w.length = level.laneLen) →
    (∀ ε, (claimOf ε).weights.length = 2 ^ level.fold) →
    (∀ ε, laneSum (claimOf ε).weights lanes = (claimOf ε).value) → cs.length = index + 1 →
    (more = [] → g.length = level.laneLen ∧ cs[index]? = some (level.logDomain,
      3 * 2 ^ level.fold,
      Model.Prover.levelWord ((lanes ++ [g]).map (Model.Prover.encode level)))) →
    (more ≠ [] → SwitchLeaves index level lanes cs) →
    PcsFollows (fun _ _ _ ↦ True)
      (Model.Prover.whirLevels (level :: more) coins lanes g fun ε ↦ (claimOf ε).weights)
      (Model.whirLevels index (level :: more) claimOf) cs
  | level, [], index, claimOf, cs, coins, lanes, g, hok, _, _, hlanes, hcount, hW, hWc, hclaim,
      _, hlast, _ => by
    obtain ⟨hm, hdim, hq, hmask⟩ := hok level List.mem_cons_self
    obtain ⟨hg, hc⟩ := hlast rfl
    rw [Model.whirLevels]
    simp only [Model.Prover.whirLevels, bind, pure]
    refine follows_rounds level hmask hlanes hcount claimOf hW hWc hclaim _ _ cs
      fun ε γ hγ ↦ ?_
    exact follows_base index hm hdim hq hlanes hcount hγ
      (length_foldedWeight level hmask (hW ε) ε γ) hg hc
  | level, next :: more, index, claimOf, cs, [], lanes, g, _, _, hcoins, _, _, _, _, _, _, _, _ =>
    hcoins.elim
  | level, next :: more, index, claimOf, cs, r :: coins, lanes, g, hok, hchain, hcoins, hlanes,
      hcount, hW, hWc, hclaim, hlen, _, hswitch => by
    obtain ⟨hm, hdim, hq, hmask⟩ := hok level List.mem_cons_self
    obtain ⟨hmain, hpad, hchain'⟩ := hchain
    obtain ⟨hr, hfit, hbcmLast, hbcm, hcoins'⟩ := hcoins
    obtain ⟨c, hc, hc1, hleaf⟩ := hswitch (List.cons_ne_nil _ _)
    rw [Model.whirLevels]
    simp only [Model.Prover.whirLevels, bind, pure]
    refine follows_rounds level hmask hlanes hcount claimOf hW hWc hclaim _ _ cs
      fun ε γ hγ ↦ ?_
    have hF : ((Zk.foldAll γ lanes).getD 0 []).length = level.laneLen :=
      length_getD_of_forall (foldAll_length γ hlanes)
        (by rw [length_foldAll γ (by rw [hcount, hγ])]; exact Nat.one_pos)
    refine follows_codeSwitch index hm hdim hq hmain hpad
      (length_foldedWeight level hmask (hW ε) ε γ) hF r hr hfit hc hc1
      (fun q hq' ↦ ⟨(hleaf q hq').1, (hleaf q hq').2.1, (hleaf q hq').2.2 γ hγ⟩) _ _
      fun z betas lam queries hb claim hcw hcv ↦ ?_
    rw [← Script.bind_ret (Model.Prover.whirLevels _ _ _ _ _)]
    refine PcsFollows.bind (R' := fun _ _ _ ↦ True) (R := fun _ _ _ ↦ True) (F := Script.ret)
      (G := fun bs ↦ PcsProgram.ret (betas :: bs)) (fun _ _ _ _ ↦ trivial) _ _ _ ?_
    obtain ⟨hm', hdim', -, -⟩ := hok next (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hnlc, hnlLen⟩ := levelLanes_lengths_of_lanesFit
      ((Zk.foldAll γ lanes).getD 0 [] ++ r.pad) hfit
    have hWl : ∀ w ∈ claim.weights, w.length = next.laneLen := by
      rw [hcw]
      intro w hw
      simp only [Model.laneWeights, List.mem_map, List.mem_range] at hw
      obtain ⟨u, -, rfl⟩ := hw
      simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
        Level.laneLen, Level.seedMaskAuxLen]
      omega
    have hWlc : claim.weights.length = 2 ^ next.fold := by rw [hcw]; simp [Model.laneWeights]
    have hsc : (cs ++ [switchCommit next r ((Zk.foldAll γ lanes).getD 0 [])]).length =
        index + 1 + 1 := by simp [hlen]
    have hget : (cs ++ [switchCommit next r ((Zk.foldAll γ lanes).getD 0 [])])[index + 1]? =
        some (switchCommit next r ((Zk.foldAll γ lanes).getD 0 [])) := by
      rw [List.getElem?_append_right (by omega)]
      simp [hlen]
    refine follows_levels next more (index + 1) (fun _ ↦ claim) _ coins _
      r.baseCaseMask (fun l hl ↦ hok l (List.mem_cons_of_mem _ hl)) hchain' hcoins' hnlLen hnlc
      (fun _ ↦ hWl) (fun _ ↦ hWlc) (fun _ ↦ hcv) hsc (fun hmore ↦ ⟨hbcmLast hmore, ?_⟩)
      fun hmore ↦ ⟨_, hget, rfl, fun q hq' ↦ ?_⟩
    · have hne : r.baseCaseMask ≠ [] := fun h ↦ by
        have h1 := hbcmLast hmore
        have h2 := Nat.two_pow_pos next.mainVars
        rw [h, List.length_nil, Level.laneLen] at h1
        omega
      rw [hget]
      simp [switchCommit, hne]
    · have hw := length_levelWord_map next
        (Model.Prover.levelLanes next ((Zk.foldAll γ lanes).getD 0 [] ++ r.pad).toArray
          r.nextRandomness) q
      rw [hnlc] at hw
      simp only [switchCommit, hbcm hmore, ite_true, List.append_nil, Nat.add_one_ne_zero,
        ite_false, Model.leafLanes]
      refine ⟨hw.ge, List.take_of_length_le hw.le, fun γ' hγ' ↦ ?_⟩
      exact dot_extRow_levelWord hm' hdim' hnlLen (by rw [hnlc, hγ']) hq'

end

end LeanPcs.Complete
