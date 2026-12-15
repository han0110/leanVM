/-
  LeanPcs.Zk.Hit.Level0

  The birth estimate and the pair estimate at the tree of level `0`.
-/

module

public import LeanPcs.Zk.Hit.Log
public import LeanPcs.Zk.Hidden.Level0
import LeanPcs.Zk.Games.Exchange
import LeanVM.Facts.Lanes
import LeanPcs.Parameters.Shape

/-!
# The birth and the pair at level `0`

The log before the birth of tree `0` is the log of the first stage of the adversary without
coins. The first blocks of its leaves are functions of the words and of the coins `r` of level `0`,
which the game draws right before `zkCommit`. Given the first stage, `r` is uniform, and a shift
of the seeds of the lanes of the first block moves the first block of a leaf
(`prEvent_blockWords_le`).

* `firstFeed` is the input of the first Keccak call of the hash of a leaf. Its first lanes are the
  first words of the leaf (`getElem_firstFeed`).
* `prEvent_level0Block_le` bounds by `|K|^-6` the first words of a leaf of level `0` at a value
  that a shift keeps.
* `tree0_of_mem_support` and `stage0_of_mem_support` give the log before the birth of tree `0`
  and the first blocks of its leaves on each run.
* `birthEstimate_zero` and `pairEstimate_zero` are the birth and the pair estimates at tree `0`.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanVM.Protocol.Whir LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The first block of a leaf -/

/-- The bytes of words from word `i` on. -/
private theorem drop_flatMap_kBytes : ∀ (a : List K) (i : ℕ),
    (a.flatMap K.toBytes).drop (8 * i) = (a.drop i).flatMap K.toBytes
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | b :: a, i + 1 => by
    rw [List.flatMap_cons, show 8 * (i + 1) = 8 + 8 * i by ring, ← List.drop_drop,
      List.drop_left' (l₁ := K.toBytes b) (i := 8) rfl, drop_flatMap_kBytes a i,
      List.drop_succ_cons]

/-- Lane `i` of the bytes of words is word `i`. -/
private theorem littleEndianLane_flatMap_kBytes (a : List K) {i : ℕ} (hi : i < a.length) :
    littleEndianLane (a.flatMap K.toBytes) i = a[i].lane := by
  rw [littleEndianLane_eq_drop, drop_flatMap_kBytes, List.drop_eq_getElem_cons hi,
    List.flatMap_cons]
  exact littleEndianLane_wordBytes_append _ _

/-- The padded block keeps the bytes before the padding. -/
private theorem getD_padBlock {d : List UInt8} {j : ℕ} (hj : j < d.length) (h135 : j < rate - 1) :
    (padBlock d).getD j 0 = d.getD j 0 := by
  simp [padBlock, List.getD_eq_getElem?_getD, h135.ne', hj.ne',
    List.getElem?_append_left hj]

/-- A lane reads its eight bytes only. -/
private theorem littleEndianLane_congr {bs bs' : List UInt8} {i : ℕ}
    (h : ∀ k < 8, bs.getD (8 * i + k) 0 = bs'.getD (8 * i + k) 0) :
    littleEndianLane bs i = littleEndianLane bs' i := by
  unfold littleEndianLane
  refine List.foldl_ext _ _ _ fun acc k hk ↦ ?_
  rw [h k (List.mem_range.mp hk)]

/-- **The first lanes of `firstFeed`** of the bytes of words are the first words, up to `17`. -/
theorem getElem_firstFeed (a : List K) {i : ℕ} (hi : i < min a.length 17) :
    (firstFeed (a.flatMap K.toBytes))[i]'(by omega) = a[i].lane := by
  have hlen : (a.flatMap K.toBytes).length = 8 * a.length := length_flatMap_toBytes a
  have hi17 : i < 17 := lt_of_lt_of_le hi (min_le_right _ _)
  have hia : i < a.length := lt_of_lt_of_le hi (min_le_left _ _)
  rw [← littleEndianLane_flatMap_kBytes a hia]
  simp only [firstFeed, blockFeed, Vector.getElem_ofFn, hi17, ↓reduceIte]
  have hzero : Keccak.lane (Vector.replicate 25 0) i = 0 := by
    simp [Keccak.lane, show i < 25 by omega]
  rw [hzero, UInt64.zero_xor]
  refine littleEndianLane_congr fun k hk ↦ ?_
  split_ifs with h
  · have hlt : 8 * i + k < (a.flatMap K.toBytes).length := by rw [hlen]; omega
    have h135 : 8 * i + k < rate - 1 := by
      have := Nat.lt_of_div_eq_zero (by decide : 0 < rate) h
      simp only [rate] at this ⊢
      omega
    exact getD_padBlock hlt h135
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [show 8 * i + k < rate by simp only [rate]; omega]

/-! ## The first words of a leaf of level `0` -/

/-- **The first words of a leaf of level `0`** ([CFW26] Lemma B.1 on the lanes of the first Keccak
block, with no view). The first `blockLanes` words of the leaf at `v` are a value `W r` with at
most `|K|^-6`, if each shift of the seeds along a seed vector `b` that is one at `v` keeps
`W r`. -/
theorem prEvent_level0Block_le {shape : Shape}
    (hvalid : shape.Valid) {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) {v : ℕ}
    (hv : v < 2 ^ level.logDomain) (b : Fin level.seedLen → K)
    (hb : seedPart level (fun _ : Fin 1 ↦ v) b 0 = 1)
    (W : LaneRandomness K → Fin (blockLanes shape) → K)
    (hW : ∀ (γ : List E) (σ : Fin (γ.length + 1) → Fin 6 → K)
      (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K) (y : Fin (2 ^ level.fold) → K),
      γ.length = level.fold → W ⟨seedLists (seeds + seedShift y b), maskLists σ⟩ =
        W ⟨seedLists seeds, maskLists σ⟩) :
    Pr{let r ← (Model.Prover.sampleCommitRandomness shape).toProbComp}[
        (fun u : Fin (blockLanes shape) ↦ (level0Word shape level words r v).getD u 0) =
          W r] ≤
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨γ, hγ⟩ : ∃ γ : List E, γ.length = level.fold :=
    ⟨List.replicate _ 0, List.length_replicate⟩
  have hs := hvalid
  have hfree : 6 + 3 ≤ blockLanes shape := Shape.Valid.six_add_three_le_blockLanes hvalid
  have hmask := (zkLevels_masks hl).2.1
  have hsample : Model.Prover.sampleCommitRandomness shape =
      sampleLaneRandomness level uniformWord := by
    unfold Model.Prover.sampleCommitRandomness
    rw [hl]
  rw [hsample, (sampleLaneRandomness_evalDistEq _ uniformWord_evalDistEq level
    hγ.symm hmask).prEvent_eq, prEvent_map]
  let L := fun (z : (Fin (γ.length + 1) → Fin 6 → K) ×
      (Fin (2 ^ level.fold) → Fin level.seedLen → K)) (u : Fin (blockLanes shape)) ↦
    (level0Word shape level words ⟨seedLists z.2, maskLists z.1⟩ v).getD u 0
  have h := prEvent_blockWords_le ($ᵗ _) shape level γ hfree (fun _ ↦ True) L
    (fun z ↦ W ⟨seedLists z.2, maskLists z.1⟩) fun y ↦ ?_
  · simpa only [true_and, prEvent_true_eq_one, one_mul] using h
  let g := fun (z : (Fin (γ.length + 1) → Fin 6 → K) ×
      (Fin (2 ^ level.fold) → Fin level.seedLen → K)) ↦
    (z.1, z.2 + seedShift (firstBlockShift shape level y.1) b)
  have hg : Function.Bijective g := Function.bijective_iff_has_inverse.2
    ⟨fun z ↦ (z.1, z.2 - seedShift (firstBlockShift shape level y.1) b),
      fun z ↦ by simp only [g, add_sub_cancel_right, Prod.mk.eta],
      fun z ↦ by simp only [g, sub_add_cancel, Prod.mk.eta]⟩
  have hL : ∀ z, L (g z) = L z + y.1 := fun z ↦ funext fun u ↦ by
    have hu : u.val < 2 ^ level.fold := by
      have h := u.isLt
      simp only [blockLanes, Shape.lanes, ← (zkLevels_masks hl).1] at h
      omega
    have hy : firstBlockShift shape level y.1 ⟨u, hu⟩ = y.1 u := by
      simp only [firstBlockShift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, u.isLt, ↓reduceDIte]
    have h := level0Word_seedShift hs hl words hγ z.1 z.2
      (firstBlockShift shape level y.1) b hv hu
    rw [hb, mul_one, hy] at h
    exact h
  have hW' : ∀ z, W ⟨seedLists (g z).2, maskLists (g z).1⟩ = W ⟨seedLists z.2, maskLists z.1⟩ :=
    fun z ↦ hW γ z.1 z.2 _ hγ
  conv_lhs => rw [← (SampleableType.map_uniformSample_evalDistEq_of_bijective hg).prEvent_eq,
    prEvent_map]
  simp only [hL, hW', add_left_inj]

/-- A first block of the bytes of words fixes the first words. -/
theorem getD_of_firstFeed_eq {w : List K} {u : ℕ} (hu : u < min w.length 17) {x : KeccakState}
    (h : firstFeed (w.flatMap K.toBytes) = x) : w.getD u 0 = K.ofLane (x[u]'(by omega)) := by
  subst h
  rw [getElem_firstFeed w hu, List.getD_eq_getElem _ _ (by omega)]

/-- A leaf of level `0` has a word of each lane. -/
theorem length_level0Word (shape : Shape) (level : Level) (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) (v : ℕ) :
    (level0Word shape level words r v).length = 2 ^ level.fold :=
  length_firstWord level _ r v

/-- The first block of a leaf of level `0` holds its first `blockLanes` words. -/
private theorem blockLanes_lt {shape : Shape} {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest) (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) (v : ℕ) (u : Fin (blockLanes shape)) :
    u.val < min (level0Word shape level words r v).length 17 := by
  have h2 := u.isLt
  simp only [blockLanes, Shape.lanes, ← (zkLevels_masks hl).1] at h2
  rw [length_level0Word]
  omega

/-- **A first block of a leaf of level `0` is a given state** with at most `|K|^-6`. -/
theorem prEvent_firstFeed_eq_le {shape : Shape}
    (hvalid : shape.Valid) {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) (v : ℕ)
    (x : KeccakState) :
    Pr{let r ← (Model.Prover.sampleCommitRandomness shape).toProbComp}[v < 2 ^ level.logDomain ∧
        firstFeed ((level0Word shape level words r v).flatMap K.toBytes) = x] ≤
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ := by
  by_cases hv : v < 2 ^ level.logDomain
  · have hs := hvalid
    have hmem : level ∈ Model.zkLevels shape.n shape.logInvRate := by
      rw [hl]; exact List.mem_cons_self
    obtain ⟨b, hb1, -⟩ := exists_seed_one_zero
      (logDomain_lt_of_zkLevels hs hmem) (dimension_lt_of_zkLevels hs hmem) (queries := [])
      (by simp) hv (by simp) (by simp [Level.seedLen])
    refine le_trans (prEvent_mono_of_support _ _ _ fun r _ h ↦ funext fun u ↦
      getD_of_firstFeed_eq (blockLanes_lt hl words r v u) h.2)
      (prEvent_level0Block_le hvalid hl words hv b hb1
        (fun _ u ↦ K.ofLane (x[u.val]'(by have := u.isLt; simp only [blockLanes] at this; omega)))
        fun _ _ _ _ _ ↦ rfl)
  · simp [hv]

/-- **Two leaves of level `0` at distinct positions have one first block** with at most
`|K|^-6`. -/
theorem prEvent_firstFeed_pair_le {shape : Shape}
    (hvalid : shape.Valid) {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) {v w : ℕ}
    (hvw : v ≠ w) :
    Pr{let r ← (Model.Prover.sampleCommitRandomness shape).toProbComp}[v < 2 ^ level.logDomain ∧
        w < 2 ^ level.logDomain ∧
        firstFeed ((level0Word shape level words r v).flatMap K.toBytes) =
          firstFeed ((level0Word shape level words r w).flatMap K.toBytes)] ≤
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ := by
  by_cases hv : v < 2 ^ level.logDomain ∧ w < 2 ^ level.logDomain
  · have hs := hvalid
    have hmem : level ∈ Model.zkLevels shape.n shape.logInvRate := by
      rw [hl]; exact List.mem_cons_self
    have hq := queries_pos_of_zkLevels hs hmem
    obtain ⟨b, hb1, hb0⟩ := exists_seed_one_zero
      (logDomain_lt_of_zkLevels hs hmem) (dimension_lt_of_zkLevels hs hmem) (queries := [w])
      (by simpa using hv.2) hv.1 (by simpa using hvw) (by simp [Level.seedLen]; omega)
    refine le_trans (prEvent_mono_of_support _ _ _ fun r _ h ↦ funext fun u ↦
      (getD_of_firstFeed_eq (blockLanes_lt hl words r v u) h.2.2).trans
        (getD_of_firstFeed_eq (blockLanes_lt hl words r w u) rfl).symm)
      (prEvent_level0Block_le hvalid hl words hv.1 b hb1
        (fun r u ↦ (level0Word shape level words r w).getD u 0)
          fun γ σ seeds y hγ ↦ ?_)
    rw [level0Word_seedShift_of_zero hs hl words hγ σ seeds y b hv.2
      (hb0 w List.mem_cons_self)]
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ hv ⟨h.1, h.2.1⟩).trans_le
      zero_le

/-! ## The log up to the first blocks of tree `0` -/

namespace LogsAs

variable {α β : Type}

/-- **The tree of level `0`**. `zkCommit` of a valid shape first makes the tree
calls of the leaves of `level0Word`, leaf by leaf. -/
theorem zkCommit_tree {shape : Shape} (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K)
    {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (hvalid : shape.Valid) :
    LogsAs (zkCommit shape words r) fun _ new ↦
      ∃ (calls : List (List (KeccakState × KeccakState))) (tail : ZkLog),
        new = calls.flatten.map reserveEntry ++ tail ∧ List.Forall₂ (fun v c ↦
          ∃ ys, ys.length =
            ((level0Word shape level words r v).flatMap K.toBytes).length / rate + 1 ∧
            c = leafCalls ((level0Word shape level words r v).flatMap K.toBytes) ys)
        (List.range (2 ^ level.logDomain)) calls := by
  unfold zkCommit
  simp only [hvalid, ↓reduceIte, hl]
  refine ((reservedTree _ _).bind fun _ ↦ all _).mono ?_
  rintro _ _ ⟨_, _, l₂, rfl, ⟨-, -, calls, parents, -, rfl, -, hf⟩, -⟩
  exact ⟨calls, parents ++ l₂, by simp, hf⟩

end LogsAs

/-- **The coins of the prover in the logged game**. The value is a draw of the coins, and the
table and the log without coins stay the same. -/
theorem run_toZkComp_coins {ρ : Type} (c : Rpm.Coins ρ) (s : Table KeccakState × ZkLog) :
    (fun z ↦ (z.1, z.2.1, birthLog z.2.2)) <$> (simulateQ logImpl (toZkComp c.toComp)).run s =
      (fun a ↦ (a, s.1, birthLog s.2)) <$> c.toProbComp := by
  induction c generalizing s with
  | pure a => simp [toZkComp, Rpm.Coins.toComp]
  | query m k ih =>
    have h : toZkComp (Rpm.Coins.toComp (Rpm.Free.query m k)) =
        zkAsk (.coin m) >>= fun i ↦ toZkComp (Rpm.Coins.toComp (k i)) := by
      simp [toZkComp, Rpm.Coins.toComp, zkOfQuery]
    have hcoin : (simulateQ logImpl (zkAsk (.coin m))).run s =
        (fun i ↦ (i, s.1, s.2 ++ [⟨.coin m, i⟩])) <$> $[0..m] := by
      simp [zkAsk, logImpl, idealImpl]
    have hb : ∀ i : Fin (m + 1), birthLog (s.2 ++ [⟨.coin m, i⟩]) = birthLog s.2 := fun i ↦ by
      simp [birthLog]
    rw [h, simulateQ_bind, StateT.run_bind, map_bind, hcoin, bind_map_left,
      Rpm.Coins.toProbComp_query, map_bind]
    simp only [ih, hb]

/-- The log without coins of two logs. -/
theorem birthLog_append (A B : ZkLog) : birthLog (A ++ B) = birthLog A ++ birthLog B :=
  List.filter_append ..

/-- The entries before the first tree call, after entries with no tree call. -/
private theorem beforeReserve_zero_append {A : ZkLog} (hA : treeCalls A = []) (B : ZkLog) :
    beforeReserve 0 (A ++ B) = A ++ beforeReserve 0 B := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    obtain ⟨op, a⟩ := e
    cases op <;> simp_all [beforeReserve, treeCalls]

/-- Entry `v count` of lists of `count` entries is the first entry of list `v`. -/
private theorem getElem?_flatten_mul {γ : Type} {count : ℕ} (hc : 0 < count) :
    ∀ (calls : List (List γ)) (T : List γ), (∀ c ∈ calls, c.length = count) →
      ∀ v < calls.length, (calls.flatten ++ T)[v * count]? = calls[v]?.bind (·[0]?)
  | c :: calls, T, h, 0, _ => by
    have hc' : 0 < c.length := (h c List.mem_cons_self).symm ▸ hc
    simp [List.getElem?_append_left hc']
  | c :: calls, T, h, v + 1, hv => by
    have hlen : c.length = count := h c List.mem_cons_self
    rw [List.flatten_cons, List.append_assoc, List.getElem?_append_right (by rw [hlen]; nlinarith),
      hlen, show (v + 1) * count - count = v * count by rw [Nat.succ_mul, Nat.add_sub_cancel],
      getElem?_flatten_mul hc calls T (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)) v
        (by simpa using hv)]
    rfl

/-- **The log of a run at the birth of tree `0`**, entries with no tree call and then the tree
calls of the leaves of `level0Word`. The log before the birth is those entries without coins, and
the first block of each leaf is the `firstFeed` of its bytes. -/
theorem tree0_log {shape : Shape} {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest) (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) {A tail : ZkLog} (hA : treeCalls A = [])
    {calls : List (List (KeccakState × KeccakState))}
    (hcalls : List.Forall₂ (fun v c ↦ ∃ ys,
      ys.length = ((level0Word shape level words r v).flatMap K.toBytes).length / rate + 1 ∧
        c = leafCalls ((level0Word shape level words r v).flatMap K.toBytes) ys)
      (List.range (2 ^ level.logDomain)) calls) (v : ℕ) :
    beforeTree shape 0 (A ++ (calls.flatten.map reserveEntry ++ tail)) = birthLog A ∧
      firstBlock shape (A ++ (calls.flatten.map reserveEntry ++ tail)) 0 v =
        if v < 2 ^ level.logDomain then
          some (firstFeed ((level0Word shape level words r v).flatMap K.toBytes))
        else none := by
  have hlen : calls.length = 2 ^ level.logDomain := by simpa using hcalls.length_eq.symm
  have hget := (List.forall₂_iff_get.mp hcalls).2
  have hwords : ∀ v, ((level0Word shape level words r v).flatMap K.toBytes).length =
      8 * 2 ^ level.fold := fun v ↦ by
    rw [length_flatMap_toBytes, length_level0Word]
  have hcount : ∀ c ∈ calls, c.length = 8 * 2 ^ level.fold / rate + 1 := fun c hc ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨ys, hys, hc⟩ := hget i (by simpa [hlen] using hi) hi
    simp only [List.get_eq_getElem] at hc
    rw [hc, leafCalls, length_absorbCalls _ _ _ _ (by rw [hys, hwords, hwords]), hwords]
  have hshape : (treeShapes shape)[0]? = some (level.logDomain, 8 * 2 ^ level.fold / rate + 1) := by
    simp [treeShapes, hl, leafWords]
  have hcount0 : 0 < 8 * 2 ^ level.fold / rate + 1 := Nat.succ_pos _
  have hindex : ∀ v, treeCallIndex shape 0 v 0 = v * (8 * 2 ^ level.fold / rate + 1) := fun v ↦ by
    simp [treeCallIndex, List.getD_eq_getElem?_getD, hshape]
  have htree : treeCalls (A ++ (calls.flatten.map reserveEntry ++ tail)) =
      calls.flatten ++ treeCalls tail := by
    rw [treeCalls_append, treeCalls_append, hA, treeCalls_map_reserveEntry, List.nil_append]
  obtain ⟨e, es, hes⟩ : ∃ e es, calls.flatten = e :: es := by
    have h0 : 0 < calls.length := by rw [hlen]; exact Nat.two_pow_pos _
    obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_length_pos h0
    obtain ⟨e, es, he⟩ := List.exists_cons_of_length_pos
      ((hcount c (hcs ▸ List.mem_cons_self)).symm ▸ hcount0)
    exact ⟨e, es ++ cs.flatten, by rw [hcs, List.flatten_cons, he, List.cons_append]⟩
  refine ⟨?_, ?_⟩
  · rw [beforeTree, hindex, zero_mul, birthLog_append, beforeReserve_zero_append
      (by rw [treeCalls_birthLog, hA]), birthLog_append, hes]
    simp [birthLog, beforeReserve, reserveEntry]
  · rw [firstBlock, blockInput, treeCallAt, hshape, htree]
    by_cases hv : v < 2 ^ level.logDomain
    · obtain ⟨ys, hys, hc⟩ := hget v (by simpa using hv) (by rwa [hlen])
      simp only [hv, hcount0, and_self, ↓reduceIte, hindex,
        getElem?_flatten_mul hcount0 calls _ hcount v (by rwa [hlen]),
        List.getElem?_eq_getElem (show v < calls.length by rwa [hlen]), Option.bind_some]
      simp only [List.get_eq_getElem, List.getElem_range] at hc
      rw [hc]
      exact getElem?_zero_leafCalls _
        (List.ne_nil_of_length_pos (by rw [hys]; exact Nat.succ_pos _))
    · simp [hv]

/-- The coins keep the log without coins. -/
private theorem birthLog_of_mem_support_coins {ρ : Type} {c : Rpm.Coins ρ}
    {s : Table KeccakState × ZkLog} {q : ρ × Table KeccakState × ZkLog}
    (hq : q ∈ support ((simulateQ logImpl (toZkComp c.toComp)).run s)) :
    birthLog q.2.2 = birthLog s.2 := by
  have h : (q.1, q.2.1, birthLog q.2.2) ∈ support ((fun a ↦ (a, s.1, birthLog s.2)) <$>
      c.toProbComp) := by
    rw [← run_toZkComp_coins, support_map]
    exact ⟨q, hq, rfl⟩
  simp only [support_map, Set.mem_image, Prod.mk.injEq] at h
  obtain ⟨_, -, -, -, h⟩ := h
  exact h.symm

/-- The coins have their law in the logged game. -/
private theorem prEvent_run_toZkComp_coins {ρ : Type} (c : Rpm.Coins ρ)
    (s : Table KeccakState × ZkLog) (F : ρ → Prop) :
    Pr{let q ← (simulateQ logImpl (toZkComp c.toComp)).run s}[F q.1] =
      Pr{let a ← c.toProbComp}[F a] := by
  have h := congrArg (fun mx ↦ Pr{let q ← mx}[F q.1]) (run_toZkComp_coins c s)
  simpa only [prEvent_map, Function.comp_def] using h

/-- The adversary and the coins make no tree call. -/
theorem treeCalls_of_mem_support {α : Type} {c : Rpm.Comp α} {z : α × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (toZkComp c)).run ([], []))) : treeCalls z.2.2 = [] := by
  obtain ⟨new, hnew, hplain⟩ := LogsAs.toZkComp c [] [] z hz
  rw [hnew, List.nil_append]
  exact hplain.1

/-- **The run from the commitment of level `0`**. After a log with no tree call, the log before
the birth of tree `0` is that log without coins, and the first block of each leaf is the
`firstFeed` of its bytes. -/
theorem tree0_of_mem_support {shape : Shape} {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest) (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) (hvalid : shape.Valid) {β : Type}
    {k : Option (Committed shape × List (List (KeccakState × KeccakState))) → ZkComp β}
    {s : Table KeccakState × ZkLog} (hs : treeCalls s.2 = []) {z : β × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (zkCommit shape words r >>= k)).run s))
    (v : ℕ) :
    beforeTree shape 0 z.2.2 = birthLog s.2 ∧
      firstBlock shape z.2.2 0 v = if v < 2 ^ level.logDomain then
        some (firstFeed ((level0Word shape level words r v).flatMap K.toBytes))
      else none := by
  obtain ⟨_, hnew, _, _, l₂, rfl, ⟨calls, tail, rfl, hf⟩, -⟩ :=
    ((LogsAs.zkCommit_tree words r hl hvalid).bind fun _ ↦ LogsAs.all _) s.1 s.2 z hz
  rw [hnew, List.append_assoc]
  exact tree0_log hl words r hs hf v

/-- **The run from the coins of level `0`**. After a log with no tree call, the log before the
birth of tree `0` is that log without coins. -/
theorem stage0_of_mem_support {shape : Shape} {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest) (words : Vector K (2 ^ shape.n))
    (hvalid : shape.Valid) {β : Type}
    {k : LaneRandomness K → Option (Committed shape × List (List (KeccakState × KeccakState))) →
      ZkComp β}
    {s : Table KeccakState × ZkLog} (hs : treeCalls s.2 = []) {z : β × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl
      (toZkComp (Model.Prover.sampleCommitRandomness shape).toComp >>=
      fun r ↦ zkCommit shape words r >>= k r)).run s)) :
    beforeTree shape 0 z.2.2 = birthLog s.2 := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨q, hq, hz⟩ := hz
  have hb := birthLog_of_mem_support_coins hq
  exact (tree0_of_mem_support hl words q.1 hvalid
    (by rw [← treeCalls_birthLog, hb, treeCalls_birthLog, hs]) hz 0).1.trans hb

/-- **Tree `0` of a shape with no levels has no first block.** -/
theorem firstBlock_zero_eq_none {shape : Shape} (h : Model.zkLevels shape.n shape.logInvRate = [])
    (log : ZkLog) (v : ℕ) : firstBlock shape log 0 v = none := by
  simp [firstBlock, blockInput, treeCallAt, treeShapes, h]

/-! ## The estimates at tree `0` -/

/-- **The birth estimate at tree `0`.** -/
theorem birthEstimate_zero (adversary : ZeroKnowledgeAdversary) :
    BirthEstimate adversary 0 := by
  intro shape v L x
  rcases hlevels : Model.zkLevels shape.n shape.logInvRate with _ | ⟨level, rest⟩
  · simp [firstBlock_zero_eq_none hlevels]
  unfold loggedZkRun loggedIdealRun
  rw [prEvent_map, prEvent_map, sizedZkGame, simulateQ_bind, StateT.run_bind]
  refine le_trans (prEvent_bind_le_prEvent_mul_of_forall_le_of_support
    ((simulateQ logImpl (toZkComp adversary.chooseWords)).run ([], [])) _
    (fun p ↦ p.1.1.1.shape = shape ∧ birthLog p.2.2 = L) _
    (ε := ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹) ?_ ?_) ?_
  rotate_left 2
  refine mul_le_mul_left (prEvent_le_prEvent_bind_of_support _ _ _ _ ?_) _
  all_goals intro p hp he
  all_goals obtain ⟨⟨⟨choice, hvalid⟩, state⟩, t, log1⟩ := p
  all_goals dsimp only at he ⊢
  all_goals have hlog1 : treeCalls log1 = [] := treeCalls_of_mem_support hp
  · obtain ⟨rfl, rfl⟩ := he
    exact prEvent_eq_one_of_forall_mem_support _ _ fun z hz ↦
      ⟨shape_of_mem_support adversary choice state hz,
        stage0_of_mem_support hlevels choice.words hvalid hlog1 hz⟩
  · obtain ⟨rfl, rfl⟩ := he
    unfold sizedTail
    rw [simulateQ_bind, StateT.run_bind]
    refine (prEvent_bind_le_prEvent_of_support _ _ (fun q ↦ v < 2 ^ level.logDomain ∧
      firstFeed ((level0Word choice.shape level choice.words q.1 v).flatMap
        K.toBytes) = x) _
      fun q hq hF ↦ prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE ↦ hF ?_).trans ?_
    · have hb := birthLog_of_mem_support_coins hq
      have h := (tree0_of_mem_support hlevels choice.words q.1 hvalid
        (by rw [← treeCalls_birthLog, hb, treeCalls_birthLog, hlog1]) hz v).2
      rw [hE.2.2] at h
      split_ifs at h with hv
      · exact ⟨hv, (Option.some.inj h).symm⟩
    · exact (prEvent_run_toZkComp_coins _ _ fun r ↦ v < 2 ^ level.logDomain ∧
        firstFeed ((level0Word choice.shape level choice.words r v).flatMap
          K.toBytes) = x).trans_le
        (prEvent_firstFeed_eq_le hvalid hlevels choice.words v x)
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE ↦ he ?_
    have hn : choice.shape = shape :=
      (shape_of_mem_support adversary choice state hz).symm.trans hE.1
    subst hn
    exact ⟨rfl, (stage0_of_mem_support hlevels choice.words hvalid hlog1 hz).symm.trans hE.2.1⟩

/-- **The pair estimate at tree `0`.** -/
theorem pairEstimate_zero (adversary : ZeroKnowledgeAdversary) :
    PairEstimate adversary 0 := by
  intro shape v w hvw
  rcases hlevels : Model.zkLevels shape.n shape.logInvRate with _ | ⟨level, rest⟩
  · simp [firstBlock_zero_eq_none hlevels]
  unfold loggedZkRun loggedIdealRun
  rw [prEvent_map, prEvent_map, sizedZkGame, simulateQ_bind, StateT.run_bind]
  refine le_trans (prEvent_bind_le_prEvent_mul_of_forall_le_of_support
    ((simulateQ logImpl (toZkComp adversary.chooseWords)).run ([], [])) _
    (fun p ↦ p.1.1.1.shape = shape) _
    (ε := ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹) ?_ ?_) ?_
  rotate_left 2
  refine mul_le_mul_left (prEvent_le_prEvent_bind_of_support _ _ _ _ ?_) _
  all_goals intro p hp he
  all_goals obtain ⟨⟨⟨choice, hvalid⟩, state⟩, t, log1⟩ := p
  all_goals dsimp only at he ⊢
  all_goals have hlog1 : treeCalls log1 = [] := treeCalls_of_mem_support hp
  · exact prEvent_eq_one_of_forall_mem_support _ _ fun z hz ↦
      (shape_of_mem_support adversary choice state hz).trans he
  · obtain rfl := he
    unfold sizedTail
    rw [simulateQ_bind, StateT.run_bind]
    refine (prEvent_bind_le_prEvent_of_support _ _ (fun q ↦ v < 2 ^ level.logDomain ∧
      w < 2 ^ level.logDomain ∧
      firstFeed ((level0Word choice.shape level choice.words q.1 v).flatMap
        K.toBytes) =
        firstFeed ((level0Word choice.shape level choice.words q.1 w).flatMap
          K.toBytes)) _
      fun q hq hF ↦ prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE ↦ hF ?_).trans ?_
    · have hb := birthLog_of_mem_support_coins hq
      have hs : treeCalls q.2.2 = [] := by rw [← treeCalls_birthLog, hb, treeCalls_birthLog, hlog1]
      have hv := (tree0_of_mem_support hlevels choice.words q.1 hvalid hs hz v).2
      have hw := (tree0_of_mem_support hlevels choice.words q.1 hvalid hs hz w).2
      obtain ⟨-, hsome, heq⟩ := hE
      rw [hv, hw] at heq
      rw [hv] at hsome
      split_ifs at heq hsome with h₁ h₂
      · exact ⟨h₁, h₂, Option.some.inj heq⟩
      · simp at hsome
    · exact (prEvent_run_toZkComp_coins _ _ fun r ↦ v < 2 ^ level.logDomain ∧
        w < 2 ^ level.logDomain ∧
        firstFeed ((level0Word choice.shape level choice.words r v).flatMap
          K.toBytes) =
          firstFeed ((level0Word choice.shape level choice.words r w).flatMap
            K.toBytes)).trans_le
        (prEvent_firstFeed_pair_le hvalid hlevels choice.words hvw)
  · exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE ↦
      he ((shape_of_mem_support adversary choice state hz).symm.trans hE.1)

end

end LeanPcs.Zk
