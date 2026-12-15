/-
  LeanPcs.Zk.Record.Levels

  The algebra hypotheses of the bridge at every tree.
-/

module

public import LeanPcs.Zk.Record.Bridge
import LeanPcs.Parameters.Shape

/-!
# The algebra at every tree

* `le_length_tailOracle`: the oracle at depth `j` has at least `2^l` lanes, `l` the fold of its
  level.
* `leafWord_succ`, `seventeen_le_length_tailWords`: the word of tree `j + 1` is the words of a
  leaf of the level `j + 1`, at least `17` of them.
* `leafAlgebraRows`: the algebra with opened leaves at every tree, from
  `prEvent_level0Block_prefix_rows_onTape_le` and `prEvent_tailBlock_prefix_rows_onTape_le`.
* `pairAlgebra`: the pair algebra at tree `j + 1`, from `prEvent_tailBlock_prefix_pair_onTape_le`.
* `birthAlgebra`: the algebra at every tree with the leaves of the earlier trees fixed.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-- The oracle at depth `j` on the challenges of a tape has at least `2 ^ l` lanes, `l` the fold
of its level. -/
private theorem le_length_tailOracle (τ : ℕ → E) :
    ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges) (p : ℕ),
    tailAt τ levels p = (cs, c) → ∀ {level L : Level}, levels.head? = some level →
    ∀ (j : ℕ), levels[j]? = some L → ∀ (data : List (List E)), data.length = 2 ^ level.fold →
    ∀ (t : TailCoins levels cs c), 2 ^ L.fold ≤ (tailOracle levels cs c data t j).length
  | [last], [], c, p, htape, level, L, hhead, 0, hL, data, hdata, t => by
    simp only [tailAt, Prod.mk.injEq, true_and] at htape
    subst htape
    have hγ : (lastAt τ last p).γ.length = last.fold := length_tapeValues τ _ _
    cases Option.some.inj hhead
    cases Option.some.inj hL
    simp [tailOracle, levelLanes, packLanes, hdata, length_maskLanes, hγ]
  | level :: next :: more, ch :: cs, c, p, htape, level', L, hhead, 0, hL, data, hdata, (r, t) => by
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, -⟩, -⟩ := htape
    have hγ : (switchAt τ level p).1.γ.length = level.fold := length_tapeValues τ _ _
    cases Option.some.inj hhead
    cases Option.some.inj hL
    simp [tailOracle, levelLanes, packLanes, hdata, length_maskLanes, hγ]
  | level :: next :: more, ch :: cs, c, p, htape, level', L, hhead, j + 1, hL, data, _, (r, t) => by
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
    cases Option.some.inj hhead
    exact le_length_tailOracle τ (next :: more) cs c _ (Prod.ext htail₁ htail₂) rfl j hL _
      (length_cutLanes _ _) t
  | [_], [], _, _, _, _, _, _, _ + 1, hL, _, _, _ => by simp at hL
  | [], _, _, _, htape, _, _, h, _, _, _, _, _ => by simp at h
  | [_], _ :: _, _, _, htape, _, _, _, _, _, _, _, _
  | _ :: _ :: _, [], _, _, htape, _, _, _, _, _, _, _, _ => by simp [tailAt] at htape

/-- The word of tree `j + 1` is the words of the leaf of the level `j + 1`. -/
theorem leafWord_succ {shape : Shape} {level next : Level} {more : List Level} (τ : ℕ → E)
    (words : Vector K (2 ^ shape.n)) (x : LaneRandomness K × List SwitchRandomness) {j : ℕ}
    {L : Level} (hL : (next :: more)[j]? = some L) (v : ℕ) :
    leafWord shape (level :: next :: more) τ words x (j + 1) v = (tailLeaf shape
      (level :: next :: more) (tailAt τ (level :: next :: more) 0) words x j L v).flatMap
        toWords := by
  simp [leafWord, hL]

/-- **A leaf of a level after `0` has at least `17` words** for honest coins, on every tape. -/
private theorem seventeen_le_length_tailWords {shape : Shape} (hvalid : shape.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) (τ : ℕ → E)
    (words : Vector K (2 ^ shape.n)) {j : ℕ} {L : Level} (hL : (next :: more)[j]? = some L)
    (v : ℕ) {x : LaneRandomness K × List SwitchRandomness} (hx : x ∈ support (honestCoins shape)) :
    17 ≤ ((tailLeaf shape (level :: next :: more) (tailAt τ (level :: next :: more) 0)
      words x j L v).flatMap toWords).length := by
  have htail : tailAt τ (next :: more) (switchAt τ level 0).2 =
      ((tailAt τ (level :: next :: more) 0).1.tail, (tailAt τ (level :: next :: more) 0).2) := by
    simp [tailAt]
  obtain ⟨ch, cs, c, htape⟩ : ∃ ch cs c, tailAt τ (level :: next :: more) 0 = (ch :: cs, c) :=
    ⟨_, _, _, rfl⟩
  rw [htape] at htail
  rw [support_eq_of_evalDistEq (honestCoins_evalDistEq hl τ htape), support_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  have h16 : 16 ≤ 2 ^ L.fold := (Nat.pow_le_pow_right (by norm_num)
    (tailLevel_bounds hvalid hl hL).1).trans_eq' (by norm_num)
  rw [htape]
  simp only [tailLeaf, oracleLanes_levelsCoins τ level next more cs c _ htail,
    List.length_flatMap, length_toWords, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_map]
  refine le_trans ?_ (Nat.mul_le_mul_right 3 (le_length_tailOracle τ (next :: more) cs c _
    htail rfl j hL _ (length_cutLanes _ _) y.2))
  omega

/-- The bound `|K|^-12` of a level after `0` is below `|K|^-6`. -/
private theorem inv_pow_twelve_le :
    ((Fintype.card K ^ 12 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ :=
  ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.pow_le_pow_right Fintype.card_pos (by norm_num)))

/-- **The algebra with opened leaves at tree `0`**, from the bound on the first words of a leaf of
level `0` given opened leaves (`prEvent_level0Block_prefix_rows_onTape_le`), with `6` free words
(`Shape.Valid.six_add_three_le_blockLanes`). -/
theorem leafAlgebraRows_zero : LeafAlgebraRowsAllTapes 0 := by
  intro shape hvalid level next more hl L hL words claims τ g us w v x hv hgv
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hL
  subst hL
  have h1 : shape.lanes = 2 ^ level.fold := by rw [fold_of_zkLevels hl]; rfl
  refine le_trans (prEvent_mono_of_support _ _ _ fun c _ h ↦ ⟨h.1, h.2.1, funext fun u ↦
    getD_of_firstFeed_eq (by
      have := u.isLt
      simp only [blockLanes] at this
      rw [length_level0Word]
      omega) h.2.2⟩)
    (prEvent_level0Block_prefix_rows_onTape_le hvalid hl τ claims words
      (Shape.Valid.six_add_three_le_blockLanes hvalid) hv
      (hgv.imp (fun h ↦ ⟨h.1,
        fun u hu ↦ by simpa [positionsOf, tailAt] using h.2.1 u hu, h.2.2⟩)
        fun h ↦ ⟨h.1, by simpa [positionsOf, tailAt] using h.2⟩) w
      fun u ↦ K.ofLane (x[u.val]'(by have := u.isLt; simp only [blockLanes] at this; omega)))

/-- **The algebra with opened leaves at tree `j + 1`**, from the bound on the first words of a leaf
of a level after `0` given opened leaves (`prEvent_tailBlock_prefix_rows_onTape_le`). A first block
fixes the first `17` words of the leaf. -/
theorem leafAlgebraRows_succ (j : ℕ) :
    LeafAlgebraRowsAllTapes (j + 1) := by
  intro shape hvalid level next more hl L hL words claims τ g us w v x hv hgv
  have hL' : (next :: more)[j]? = some L := by simpa using hL
  simp only [leafWord_succ τ words _ hL']
  refine le_trans (prEvent_mono_of_support _ _ _ fun c hc' h ↦ ⟨h.1, h.2.1, funext fun u ↦
    getD_of_firstFeed_eq (lt_min ((seventeen_le_length_tailWords hvalid hl τ words hL' v
      hc').trans_lt' u.2) u.2) h.2.2⟩)
    ((prEvent_tailBlock_prefix_rows_onTape_le hvalid hl τ claims words hL' hv hgv w
      fun u ↦ K.ofLane (x[u.val]'(by omega))).trans (mul_le_mul' le_rfl inv_pow_twelve_le))

/-- **The algebra with opened leaves at every tree.** -/
theorem leafAlgebraRows : ∀ i, LeafAlgebraRowsAllTapes i
  | 0 => leafAlgebraRows_zero
  | j + 1 => leafAlgebraRows_succ j

/-- **The pair algebra at tree `j + 1`**, from the bound on the first words of two leaves of a
level after `0` given a prefix (`prEvent_tailBlock_prefix_pair_onTape_le`). One first block of two
leaves fixes equal first `17` words. -/
theorem pairAlgebra (j : ℕ) : PairAlgebraAllTapes (j + 1) := by
  intro shape hvalid level next more hl L hL words claims τ g v w hvw hv hw hg
  have hL' : (next :: more)[j]? = some L := by simpa using hL
  refine le_trans (prEvent_mono_of_support _ _ _ fun c hc' h ↦ ?_)
    ((prEvent_tailBlock_prefix_pair_onTape_le hvalid hl τ claims words hL' hg hv
      hw hvw).trans (mul_le_mul' le_rfl inv_pow_twelve_le))
  rw [leafWord_succ τ words _ hL' v, leafWord_succ τ words _ hL' w] at h
  exact ⟨h.1, funext fun u ↦ (getD_of_firstFeed_eq (lt_min ((seventeen_le_length_tailWords hvalid
    hl τ words hL' v hc').trans_lt' u.2) u.2) h.2).trans (getD_of_firstFeed_eq (lt_min
      ((seventeen_le_length_tailWords hvalid hl τ words hL' w hc').trans_lt' u.2) u.2)
        rfl).symm⟩

/-- **The birth algebra at tree `j + 1`**, from the bound on the first words of a leaf of a level
after `0` given an event of the coins (`prEvent_tailBlock_le_of_shift`). The shift at depth `j`
keeps the prefix (`openRun_before`) and the leaves of the earlier trees
(`tailLeaf_tailShift_of_lt`). -/
theorem birthAlgebra_succ (j : ℕ) :
    BirthAlgebraAllTapes (j + 1) := by
  intro shape hvalid level next more hl L hL words claims τ g w v x hv hg
  have hL' : (next :: more)[j]? = some L := by simpa using hL
  have htail : tailAt τ (next :: more) (switchAt τ level 0).2 =
      ((tailAt τ (level :: next :: more) 0).1.tail, (tailAt τ (level :: next :: more) 0).2) := by
    simp [tailAt]
  obtain ⟨ch, cs, c, htape⟩ : ∃ ch cs c, tailAt τ (level :: next :: more) 0 = (ch :: cs, c) :=
    ⟨_, _, _, rfl⟩
  rw [htape] at htail
  dsimp only [List.tail_cons] at htail
  have hLmem : L ∈ Model.zkLevels shape.n shape.logInvRate := by
    rw [hl]
    exact List.mem_cons_of_mem _ (List.mem_of_getElem? hL')
  obtain ⟨b, hb1, -⟩ := exists_seed_one_zero
    (logDomain_lt_of_zkLevels hvalid hLmem)
    (dimension_lt_of_zkLevels hvalid hLmem) (queries := []) (by simp) hv (by simp)
    (by simp [Level.seedLen])
  have hword : ∀ (y : TailKernel cs c j L.fold)
      (z : Level0Coins level ch × TailCoins (next :: more) cs c) (k : ℕ), k < j + 1 → ∀ u,
      leafWord shape (level :: next :: more) τ words (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
        levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) (tailShift (next :: more) cs c j
          (extendLanes y.1) (seedExtend b) z.2)) k u =
      leafWord shape (level :: next :: more) τ words (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
        levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2) k u := by
    rintro y z (_ | k) hk u
    · rfl
    · simp only [leafWord, List.tail_cons, htape]
      split
      · rw [tailLeaf_tailShift_of_lt τ htail _ _ _ _ _ _ (by omega)]
      · rfl
  refine le_trans (prEvent_mono_of_support _ _ _ fun r hr h ↦ ⟨⟨h.1, h.2.1⟩, fun u hu ↦
      getD_of_words_eq (w := fun u ↦ K.ofLane (x[u.val]'(by omega))) (funext fun u ↦ ?_) hu⟩)
    ((prEvent_tailBlock_le_of_shift τ hl htape words hL'
      (tailLevel_bounds hvalid hl hL').2.2 v b hb1
      (fun x ↦ g <+: (openRun (onTape τ) shape claims words x.1 x.2).1 ∧
        ∀ k < j + 1, ∀ Lk : Level, (level :: next :: more)[k]? = some Lk →
          ∀ u < 2 ^ Lk.logDomain, leafWord shape (level :: next :: more) τ words x k u =
            w k u) (fun y z ↦ ?_)
      (fun _ u ↦ wordsValue (fun u ↦ K.ofLane (x[u.val]'(by omega))) u) fun _ _ ↦ rfl).trans
      (mul_le_mul' le_rfl inv_pow_twelve_le))
  · refine and_congr ?_ (forall₂_congr fun k hk ↦ by simp only [hword y z k hk])
    rw [← prefix_beforeQueries_iff hg, ← prefix_beforeQueries_iff hg (openRun _ _ _ _ _ _).1,
      openRun_before τ hvalid hl claims htape words z.1 z.2 j (fun h ↦ y.2 h)]
  · have h2 := h.2.2
    have h17 := seventeen_le_length_tailWords hvalid hl τ words hL' v hr
    rw [leafWord_succ τ words _ hL', htape] at h2
    rw [htape] at h17
    exact getD_of_firstFeed_eq (lt_min (h17.trans_lt' u.2) u.2) h2

/-- **The birth algebra at every tree.** Tree `0` has no earlier tree, so it is
`leafAlgebraRows 0` with no opened leaves. -/
theorem birthAlgebra : ∀ i, BirthAlgebraAllTapes i
  | 0 => by
    intro shape hvalid level next more hl L hL words claims τ g _ v x hv hg
    simpa using leafAlgebraRows 0 shape hvalid level next more hl L hL words claims τ g []
      (fun _ ↦ []) v x hv (.inl ⟨hg, by simp, by simp⟩)
  | j + 1 => birthAlgebra_succ j

end

end LeanPcs.Zk
