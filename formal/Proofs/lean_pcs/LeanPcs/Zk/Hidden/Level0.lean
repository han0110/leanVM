/-
  LeanPcs.Zk.Hidden.Level0

  The leaves of level `0` that the run of the honest opening has not opened: the words of the first
  Keccak block of a leaf, jointly with a prefix of the run on a tape.
-/

module

public import LeanPcs.Zk.Machine.Simulator

/-!
# The hidden leaves of level `0`

[CFW26] Lemma B.1 with the seeds of `Model.Prover.levelLanes` and the fold weights in `E`, jointly
with an event or a prefix of the run. A shift of the seed of each lane `u` by `y_u b`, with `b` a
seed vector that is `1` at the leaf `v` and `Σ_u eq(γ, u) y_u = 0`, keeps the law of the coins, the
round messages, the answer and the folded lane of level `0`. So it keeps the history before the
first opened rows. It keeps the view of the opening, and so the whole run, if `b` also vanishes at
the positions that level `0` opens. It moves word `u` of the leaf at `v` by `y_u`. The first Keccak
block of a leaf holds the words of the `m = min 17 2^k_0` lanes `u < m` (`blockLanes`). The shifts
of these lanes with fold weight zero are at least `|K|^m / |E|`, so the words of the block take a
given value with at most `|K|^-free` times the probability of the event, for `free + 3 ≤ m`.

* `prEvent_and_mul_card_le_of_eq`, `prEvent_and_mul_card_le`: the bound by shifts.
* `queryCount`, `beforeQueries`, `beforeQueries_causalRun`: the history before its query event
  number `k`, which does not read the commitments after the history so far. A query event
  (`Ev.query`) is one batch of opened rows, empty or not.
* `seedShift`, `seedWeight`, `foldAll_seedShift`, `laneRounds_level0Lanes`,
  `openViewAt_seedShift`, `prefix_openRun_seedShift_iff`: a shift of the seeds of
  level `0` with fold weight zero keeps the folded lane, the round messages and the history before
  the openings. If its seed vector also vanishes at the opened positions, it keeps the view of the
  opening and the run.
* `level0Word`, `level0Word_eq`, `level0Word_seedShift`: the leaves of level `0` and their move
  under a shift.
* `firstBlockShift`, `FirstBlockKernel`, `prEvent_blockWords_le`: a shift of the lanes of the
  first Keccak block of a leaf, and the bound `|K|^-free` on its words given an event that each
  shift keeps.
* `prEvent_level0Block_prefix_rows_onTape_le`: the first block of a leaf of level `0` given a
  prefix of the run and other leaves, on a tape.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover OracleComp Finset
open scoped ENNReal

@[expose] public section

/-! ## Bounds by shifts and on a public machine -/

/-- **A bound by shifts of the event**. If for each `z` the event `A` with `L = W + δ z` has the
probability of `A` with `L = W`, with `δ` injective, then `L = W` and `A` hold at most a `1 / |Z|`
share of `A`. -/
theorem prEvent_and_mul_card_le_of_eq {X Y Z : Type} [AddGroup Y] [Fintype Z] (mx : ProbComp X)
    (A : X → Prop) (L W : X → Y) {δ : Z → Y} (hδ : Function.Injective δ)
    (hshift : ∀ z, Pr{let x ← mx}[A x ∧ L x = W x + δ z] = Pr{let x ← mx}[A x ∧ L x = W x]) :
    Pr{let x ← mx}[A x ∧ L x = W x] * (Fintype.card Z : ℝ≥0∞) ≤ Pr{let x ← mx}[A x] := by
  classical
  calc _ = ∑ z : Z, Pr{let x ← mx}[A x ∧ L x = W x + δ z] := by
        rw [Finset.sum_congr rfl fun z _ ↦ hshift z, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_comm]
    _ = ∑' x, ∑ z : Z, if A x ∧ L x = W x + δ z then Pr{let y ← mx}[y = x] else 0 :=
        (Finset.sum_congr rfl fun z _ ↦ prEvent_eq_tsum_ite mx _).trans
          (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' x, if A x then Pr{let y ← mx}[y = x] else 0 := by
        refine tsum_le_tsum fun x ↦ ?_
        by_cases hx : A x
        · simp only [hx, true_and, ↓reduceIte]
          by_cases hz : ∃ z, L x = W x + δ z
          · obtain ⟨z, hz⟩ := hz
            rw [Finset.sum_eq_single z (fun z' _ hz' ↦ by
              simp only [ite_eq_right_iff]
              exact fun h ↦ absurd (hδ (add_left_cancel (h.symm.trans hz))) hz') (by simp)]
            simp [hz]
          · simp only [not_exists] at hz
            simp [hz]
        · simp [hx]
    _ = Pr{let x ← mx}[A x] := (prEvent_eq_tsum_ite mx A).symm

/-- **A bound by shifts**. If each shift `g z` keeps the law of `x`, the event `A` and the target
`W`, and moves `L` by `δ z` with `δ` injective, then `L = W` and `A` hold at most a `1 / |Z|` share
of `A`. -/
theorem prEvent_and_mul_card_le {X Y Z : Type} [AddGroup Y] [Fintype Z] (mx : ProbComp X)
    (A : X → Prop) (L W : X → Y) {δ : Z → Y} (hδ : Function.Injective δ) (g : Z → X → X)
    (hlaw : ∀ z, g z <$> mx =ᵈ mx) (hA : ∀ z x, A (g z x) ↔ A x) (hW : ∀ z x, W (g z x) = W x)
    (hL : ∀ z x, L (g z x) = L x + δ z) :
    Pr{let x ← mx}[A x ∧ L x = W x] * (Fintype.card Z : ℝ≥0∞) ≤ Pr{let x ← mx}[A x] :=
  prEvent_and_mul_card_le_of_eq mx A L W hδ fun z ↦ by
    rw [← (hlaw z).prEvent_eq, prEvent_map]
    simp only [hA, hW, hL, add_left_inj]

/-! ## The history before the query event of a level -/

/-- The number of query events `Ev.query` in a history, each a batch of opened rows, empty or
not. -/
def queryCount : List Ev → ℕ
  | [] => 0
  | Ev.query _ :: h => queryCount h + 1
  | _ :: h => queryCount h

/-- **The history `H` before its query event number `k`**, all of `H` if it has at most `k`. -/
def beforeQueries : ℕ → List Ev → List Ev
  | _, [] => []
  | 0, Ev.query _ :: _ => []
  | k + 1, Ev.query rows :: h => Ev.query rows :: beforeQueries k h
  | k, e :: h => e :: beforeQueries k h

/-- The query events of a joined history are those of each part. -/
theorem queryCount_append (h t : List Ev) :
    queryCount (h ++ t) = queryCount h + queryCount t := by
  induction h with
  | nil => simp [queryCount]
  | cons e h ih => cases e <;> simp [queryCount, ih, Nat.add_right_comm]

private theorem beforeQueries_append {h : List Ev} {k : ℕ} (hk : queryCount h ≤ k) (t : List Ev) :
    beforeQueries k (h ++ t) = h ++ beforeQueries (k - queryCount h) t := by
  induction h generalizing k with
  | nil => simp [queryCount]
  | cons e h ih =>
    cases e with
    | query rows =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [queryCount] at hk; omega⟩
      simp only [queryCount] at hk
      simp only [List.cons_append, beforeQueries, queryCount, ih (by omega : queryCount h ≤ k),
        Nat.add_sub_add_right]
    | _ =>
      cases k <;> simp_all [beforeQueries, queryCount]

private theorem beforeQueries_queryCount (h : List Ev) : beforeQueries (queryCount h) h = h := by
  simpa [beforeQueries] using beforeQueries_append (le_refl (queryCount h)) []

/-- A prefix with at most `k` query events is a prefix of the history before its query event
number `k`. -/
theorem prefix_beforeQueries_iff {P : List Ev} {k : ℕ} (hP : queryCount P ≤ k) (H : List Ev) :
    P <+: beforeQueries k H ↔ P <+: H := by
  induction P generalizing H k with
  | nil => simp
  | cons e P ih =>
    cases H with
    | nil => simp [beforeQueries]
    | cons e' H =>
      cases e' with
      | query rows =>
        cases e with
        | query rows' =>
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [queryCount] at hP; omega⟩
          simp only [queryCount] at hP
          simp only [beforeQueries, List.cons_prefix_cons, ih (by omega : queryCount P ≤ k)]
        | _ => cases k <;> simp [beforeQueries]
      | _ =>
        have hP' : queryCount P ≤ k := le_trans (by cases e <;> simp [queryCount]) hP
        cases k <;> simp only [beforeQueries, List.cons_prefix_cons, ih hP']

/-- **The history before the next query event does not read the commitments.** -/
theorem beforeQueries_causalRun {α β : Type} (chal : List Ev → E) :
    ∀ (S : Script α) (Prog : PcsProgram β) (cs cs' : Commits) (h : List Ev),
    beforeQueries (queryCount h) (causalRun chal S Prog cs h).1 =
      beforeQueries (queryCount h) (causalRun chal S Prog cs' h).1
  | .ret _, Prog, _, _, _ => by cases Prog <;> rfl
  | .send x k, Prog, cs, cs', h => by
    cases Prog <;> simp only [causalRun]
    simpa [queryCount_append, queryCount] using
      beforeQueries_causalRun chal k _ cs cs' (h ++ [Ev.read x])
  | .sample k, Prog, cs, cs', h => by
    cases Prog <;> simp only [causalRun]
    simpa [queryCount_append, queryCount] using
      beforeQueries_causalRun chal _ _ cs cs' (h ++ [Ev.sample (chal h)])
  | .grind k, Prog, cs, cs', h => by
    cases Prog <;> simp only [causalRun]
    exact beforeQueries_causalRun chal k _ cs cs' h
  | .commit _ k, Prog, cs, cs', h => by
    cases Prog <;> simp only [causalRun]
    exact beforeQueries_causalRun chal k _ _ _ h
  | .query k, Prog, cs, cs', h => by
    cases Prog with
    | query i ps f k' =>
      have side : ∀ cs₀ : Commits, beforeQueries (queryCount h)
          (causalRun chal (.query k) (.query i ps f k') cs₀ h).1 = h := fun cs₀ ↦ by
        simp only [causalRun]
        split
        · obtain ⟨t, ht⟩ := prefix_causalRun chal _ _ cs₀ (h ++ [Ev.query ‹_›])
          rw [← ht, List.append_assoc, beforeQueries_append le_rfl]
          simp [beforeQueries]
        · exact beforeQueries_queryCount h
      rw [side, side]
    | _ => rfl

/-! ## The shifts of the seeds of level `0` -/

section Level0

variable {level : Level}

/-- **The shift of the seeds** by `y_u b` on each lane `u`, `b` a seed vector. -/
def seedShift (y : Fin (2 ^ level.fold) → K) (b : Fin level.seedLen → K) :
    Fin (2 ^ level.fold) → Fin level.seedLen → K :=
  fun u e ↦ y u * b e

/-- **The fold weight of a shift**, `Σ_u eq(γ, u) y_u`. The folded seed moves by it. -/
def seedWeight (level : Level) (γ : List E) : (Fin (2 ^ level.fold) → K) →+ E where
  toFun y := ∑ u : Fin (2 ^ level.fold), (eqKernel γ).getD u 0 * ofK (y u)
  map_zero' := by simp [show ofK 0 = 0 from ofKHom.map_zero]
  map_add' y y' := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [Pi.add_apply, show ofK (_ + _) = ofK _ + ofK _ from ofKHom.map_add _ _, mul_add]

/-- The facts of level `0` that the shifts read: `2^k` lanes of `2^μ` main cells, six mask
cells. -/
theorem level0_facts {shape : Shape} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) :
    (firstData level words).length = 2 ^ level.fold ∧
    (∀ l ∈ firstData level words, l.length = 2 ^ level.mainVars) ∧ level.maskLen = 6 := by
  obtain ⟨-, hmask, -⟩ := zkLevels_masks hl
  refine ⟨by simp [firstData], fun l hl ↦ ?_, hmask⟩
  simp only [firstData, List.mem_map, List.mem_range] at hl
  obtain ⟨u, -, rfl⟩ := hl
  simp

/-- **Lane `u` of level `0`** is its main cells, its seed, its mask cells and the rest of its
data. -/
theorem level0Lanes_getD {γ : List E} (hγ : γ.length = level.fold)
    {data : List (List K)} (hdata : data.length = 2 ^ level.fold)
    (σ : Fin (γ.length + 1) → Fin 6 → K) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K)
    {u : ℕ} (hu : u < 2 ^ level.fold) :
    (level0Lanes level data σ seeds).getD u [] =
      (data.getD u []).take (2 ^ level.mainVars) ++ List.ofFn (seeds ⟨u, hu⟩) ++
        (maskLanes γ.length (maskLists σ)).getD u [] ++
          (data.getD u []).drop (2 ^ level.mainVars) := by
  rw [level0Lanes, getD_packLanes level (by simp [hdata, seedLists])
    (by simp [length_maskLanes, hγ, hdata])]
  simp [seedLists, List.getD_eq_getElem?_getD, hu]

/-- The lanes of level `0` are `2^k` lanes of `2^μ + t + 1 + 6` cells. -/
theorem length_mem_level0Lanes {γ : List E} (hγ : γ.length = level.fold)
    {data : List (List K)} (hdata : data.length = 2 ^ level.fold)
    (hdl : ∀ l ∈ data, l.length = 2 ^ level.mainVars) (σ : Fin (γ.length + 1) → Fin 6 → K)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K) :
    (level0Lanes level data σ seeds).length = 2 ^ level.fold ∧
      ∀ l ∈ level0Lanes level data σ seeds,
        l.length = 2 ^ level.mainVars + level.seedLen + 6 := by
  have hlen : (level0Lanes level data σ seeds).length = 2 ^ level.fold := by
    simp [level0Lanes, packLanes, hdata, length_maskLanes, hγ, seedLists]
  refine ⟨hlen, fun l hl ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
  rw [← List.getD_eq_getElem _ [] hu]
  rw [hlen] at hu
  have hd : (data.getD u []).length = 2 ^ level.mainVars := by
    rw [List.getD_eq_getElem _ _ (hdata ▸ hu)]
    exact hdl _ (List.getElem_mem _)
  have hM : ((maskLanes γ.length (maskLists σ)).getD u []).length = 6 := by
    rw [List.getD_eq_getElem _ _ (by rw [length_maskLanes, hγ]; exact hu)]
    exact length_mem_maskLanes σ _ (List.getElem_mem _)
  rw [level0Lanes_getD hγ hdata σ seeds hu]
  simp only [List.length_append, List.length_take, List.length_ofFn, List.length_drop, hM, hd]
  omega

/-- A cell of a lane whose seeds add. -/
theorem getD_append_ofFn_add {R : Type} [AddZeroClass R] {T : ℕ} (pre post : List R)
    (a b : Fin T → R) (c : ℕ) :
    (pre ++ List.ofFn (a + b) ++ post).getD c 0 = (pre ++ List.ofFn a ++ post).getD c 0 +
      (List.replicate pre.length 0 ++ List.ofFn b ++ List.replicate post.length 0).getD c 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_ofFn, List.length_replicate, List.getElem?_ofFn, List.getElem?_replicate]
  split_ifs <;> simp_all

/-- A cell of a scaled seed vector between zeros. -/
theorem getD_replicate_ofFn_mul {R : Type} [MulZeroClass R] {T : ℕ} (m k : ℕ) (a : R)
    (b : Fin T → R) (c : ℕ) :
    (List.replicate m 0 ++ List.ofFn (fun e ↦ a * b e) ++ List.replicate k 0).getD c 0 =
      a * (List.replicate m 0 ++ List.ofFn b ++ List.replicate k 0).getD c 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_ofFn, List.length_replicate, List.getElem?_ofFn, List.getElem?_replicate]
  split_ifs <;> simp_all

/-- A cell of a lane of `K` in `E`. -/
theorem getD_map_ofK : ∀ (l : List K) (c : ℕ), (l.map ofK).getD c 0 = ofK (l.getD c 0)
  | [], _ => by simp [show ofK 0 = 0 from ofKHom.map_zero]
  | _ :: _, 0 => rfl
  | _ :: l, c + 1 => getD_map_ofK l c

/-- **The value of a shifted lane of level `0`** at leaf `p` moves by `y_u` times the seed part
of `b` at `p`. -/
theorem laneValue_seedShift {γ : List E} (hγ : γ.length = level.fold)
    {data : List (List K)} (hdata : data.length = 2 ^ level.fold)
    (hdl : ∀ l ∈ data, l.length = 2 ^ level.mainVars) (σ : Fin (γ.length + 1) → Fin 6 → K)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K) (y : Fin (2 ^ level.fold) → K)
    (b : Fin level.seedLen → K) {u : ℕ} (hu : u < 2 ^ level.fold) (p : ℕ) :
    laneValue level
        ((level0Lanes level data σ (seeds + seedShift y b)).getD u []) p =
      laneValue level ((level0Lanes level data σ seeds).getD u []) p +
        y ⟨u, hu⟩ * seedPart level (fun _ : Fin 1 ↦ p) b 0 := by
  have hmain : ((data.getD u []).take (2 ^ level.mainVars)).length = 2 ^ level.mainVars := by
    rw [List.getD_eq_getElem _ _ (hdata ▸ hu), List.length_take,
      hdl _ (List.getElem_mem _), min_self]
  have hshift : seedPart level (F := K) (fun _ : Fin 1 ↦ p)
      (seedShift y b ⟨u, hu⟩) 0 =
      y ⟨u, hu⟩ * seedPart level (fun _ : Fin 1 ↦ p) b 0 := by
    simp only [seedPart, seedShift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_sum, mul_assoc]
  rw [level0Lanes_getD hγ hdata σ _ hu, level0Lanes_getD hγ hdata σ _ hu,
    laneValue_seeds level _ _ _ hmain, laneValue_seeds level _ _ _ hmain]
  simp only [Pi.add_apply, map_add]
  rw [hshift, add_assoc]

/-- **The folded lane of level `0` is the same after a shift** whose fold weight is zero. -/
theorem foldAll_seedShift {γ : List E} (hγ : γ.length = level.fold)
    {data : List (List K)} (hdata : data.length = 2 ^ level.fold)
    (hdl : ∀ l ∈ data, l.length = 2 ^ level.mainVars) (σ : Fin (γ.length + 1) → Fin 6 → K)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K) (y : Fin (2 ^ level.fold) → K)
    (hy : seedWeight level γ y = 0) (b : Fin level.seedLen → K) :
    (foldAll γ ((level0Lanes level data σ (seeds + seedShift y b)).map
        (·.map ofK))).getD 0 [] =
      (foldAll γ ((level0Lanes level data σ seeds).map (·.map ofK))).getD 0 [] := by
  have hL := fun s ↦ length_mem_level0Lanes hγ hdata hdl σ s
  have hc : ∀ s : Fin (2 ^ level.fold) → Fin level.seedLen → K,
      ((level0Lanes level data σ s).map (·.map ofK)).length = 2 ^ γ.length :=
    fun s ↦ by rw [List.length_map, (hL s).1, hγ]
  have hl : ∀ s : Fin (2 ^ level.fold) → Fin level.seedLen → K,
      ∀ l ∈ (level0Lanes level data σ s).map (·.map ofK),
        l.length = 2 ^ level.mainVars + level.seedLen + 6 := fun s l hl₀ ↦ by
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl₀
    rw [List.length_map, (hL s).2 l' hl']
  have hlen : ∀ s : Fin (2 ^ level.fold) → Fin level.seedLen → K,
      ((foldAll γ ((level0Lanes level data σ s).map (·.map ofK))).getD 0 []).length =
        2 ^ level.mainVars + level.seedLen + 6 := fun s ↦
    length_getD_of_forall (foldAll_length γ (hl s))
      (by rw [length_foldAll γ (hc s)]; exact Nat.one_pos)
  refine List.ext_getElem (by rw [hlen, hlen]) fun c h₁ h₂ ↦ ?_
  rw [← List.getD_eq_getElem _ 0 h₁, ← List.getD_eq_getElem _ 0 h₂,
    foldAll_getD γ (hl _) (hc _) (by rwa [hlen] at h₁),
    foldAll_getD γ (hl _) (hc _) (by rwa [hlen] at h₁), hγ,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hcell : ∀ u : Fin (2 ^ level.fold), (eqKernel γ).getD u 0 *
      (((level0Lanes level data σ (seeds + seedShift y b)).map
        (·.map ofK)).getD u []).getD c 0 =
      (eqKernel γ).getD u 0 * (((level0Lanes level data σ seeds).map
        (·.map ofK)).getD u []).getD c 0 +
      ofK ((List.replicate (2 ^ level.mainVars) 0 ++ List.ofFn b ++
        List.replicate 6 0).getD c 0) * ((eqKernel γ).getD u 0 * ofK (y u)) := by
    intro u
    have hu := u.isLt
    have e : ∀ s : Fin (2 ^ level.fold) → Fin level.seedLen → K,
        (((level0Lanes level data σ s).map (·.map ofK)).getD u []).getD c 0 =
          ofK (((level0Lanes level data σ s).getD u []).getD c 0) :=
      fun s ↦ by rw [← List.map_nil (f := ofK), List.getD_map, getD_map_ofK]
    have hd : (data.getD u []).length = 2 ^ level.mainVars := by
      rw [List.getD_eq_getElem _ _ (by rw [hdata]; exact hu)]
      exact hdl _ (List.getElem_mem _)
    have hM : ((maskLanes γ.length (maskLists σ)).getD u []).length = 6 := by
      rw [List.getD_eq_getElem _ _ (by rw [length_maskLanes, hγ]; exact hu)]
      exact length_mem_maskLanes σ _ (List.getElem_mem _)
    rw [e, e, level0Lanes_getD hγ hdata σ _ hu, level0Lanes_getD hγ hdata σ _ hu,
      List.append_assoc _ _ (List.drop _ _), List.append_assoc _ _ (List.drop _ _), Pi.add_apply,
      getD_append_ofFn_add,
      show seedShift y b ⟨u, hu⟩ = fun e ↦ y ⟨u, hu⟩ * b e from rfl,
      getD_replicate_ofFn_mul, List.length_take, List.length_append, List.length_drop, hM, hd,
      min_self, Nat.sub_self, add_zero,
      show ofK (_ + _) = ofK _ + ofK _ from ofKHom.map_add _ _,
      show ofK (_ * _) = ofK _ * ofK _ from ofKHom.map_mul _ _]
    ring
  rw [sum_congr rfl fun u _ ↦ hcell u, sum_add_distrib, ← mul_sum]
  change _ + _ * seedWeight level γ y = _
  rw [hy, mul_zero, add_zero]

/-- **The round messages of level `0` do not read the seeds**: the seed cells have the weight `0`
(`levelWeights`). -/
theorem laneRounds_level0Lanes {γ : List E} (hγ : γ.length = level.fold)
    {data : List (List K)} (hdata : data.length = 2 ^ level.fold)
    (hdl : ∀ l ∈ data, l.length = 2 ^ level.mainVars) (hmask : level.maskLen = 6)
    (σ : Fin (γ.length + 1) → Fin 6 → K)
    (seeds seeds' : Fin (2 ^ level.fold) → Fin level.seedLen → K)
    {weights : List (List E)} (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ l ∈ weights, l.length = 2 ^ level.mainVars) :
    laneRounds γ (levelWeights level weights)
        ((level0Lanes level data σ seeds').map (·.map ofK)) =
      laneRounds γ (levelWeights level weights)
        ((level0Lanes level data σ seeds).map (·.map ofK)) := by
  let M := (maskLanes γ.length (maskLists σ)).map (·.map ofK)
  let D := data.map (·.map ofK)
  have hMW : ∀ l ∈ maskWeights level.maskLen 0 level.fold, l.length = level.maskLen := fun l hl ↦ by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hl
    simp [maskWeight, hmask, generators]
  have hM : ∀ l ∈ M, l.length = level.maskLen := fun l hl ↦ by
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    rw [List.length_map, length_mem_maskLanes σ l' hl', hmask]
  have hZ : ∀ l ∈ List.replicate (2 ^ level.fold) (List.replicate level.seedLen (0 : E)),
      l.length = level.seedLen := fun l h ↦ by
    rw [List.eq_of_mem_replicate h, List.length_replicate]
  have hzero : ∀ l ∈ List.replicate (2 ^ level.fold) (List.replicate level.seedLen (0 : E)),
      ∀ a ∈ l, a = 0 := fun l h a ha ↦ by
    rw [List.eq_of_mem_replicate h] at ha
    exact List.eq_of_mem_replicate ha
  have hWt : ∀ l ∈ weights.map (·.take (2 ^ level.mainVars)), l.length = 2 ^ level.mainVars := by
    simp only [List.mem_map]
    rintro _ ⟨l, hl, rfl⟩
    simp [hweightsLen l hl]
  have hDt : ∀ l ∈ D.map (·.take (2 ^ level.mainVars)), l.length = 2 ^ level.mainVars := by
    simp only [D, List.mem_map]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    simp [hdl l hl]
  have key : ∀ S : List (List E), S.length = 2 ^ level.fold → (∀ l ∈ S, l.length = level.seedLen) →
      laneRounds γ (levelWeights level weights) (packLanes level D S M) =
        List.zipWith (· + ·) (List.zipWith (· + ·) (List.zipWith (· + ·)
          (laneRounds γ (weights.map (·.take (2 ^ level.mainVars)))
            (D.map (·.take (2 ^ level.mainVars))))
          (List.replicate γ.length 0))
          (laneRounds γ (maskWeights level.maskLen 0 level.fold) M))
          (laneRounds γ (weights.map (·.drop (2 ^ level.mainVars)))
            (D.map (·.drop (2 ^ level.mainVars)))) := by
    intro S hS hSl
    rw [levelWeights, packLanes, packLanes,
      laneRounds_append γ (length_of_mem_zipWith_append (length_of_mem_zipWith_append hWt hZ)
          hMW) (length_of_mem_zipWith_append (length_of_mem_zipWith_append hDt hSl) hM)
        (by simp [hweights, maskWeights]) (by simp [D, M, hS, hdata, length_maskLanes, hγ])
        (by simp [D, M, hS, hdata, hweights, maskWeights, length_maskLanes, hγ]),
      laneRounds_append γ (length_of_mem_zipWith_append hWt hZ)
        (length_of_mem_zipWith_append hDt hSl) (by simp [hweights, maskWeights])
        (by simp [D, M, hS, hdata, length_maskLanes, hγ]) (by simp [D, hS, hdata, hweights]),
      laneRounds_append γ hWt hDt (by simp [hweights]) (by simp [D, hS, hdata])
        (by simp [D, hdata, hweights]), laneRounds_zero γ hzero]
  have hSl : ∀ s : Fin (2 ^ level.fold) → Fin level.seedLen → K,
      ∀ l ∈ (seedLists s).map (·.map ofK), l.length = level.seedLen := by
    intro s l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    rw [seedLists, List.mem_ofFn] at hx
    obtain ⟨u, rfl⟩ := hx
    rw [List.length_map, List.length_ofFn]
  rw [level0Lanes, level0Lanes, packLanes_map, packLanes_map,
    key _ (by simp [seedLists]) (hSl seeds'), key _ (by simp [seedLists]) (hSl seeds)]

/-- **A shift of the seeds keeps the view of the opening but the opened rows of level `0`** if
its fold weight is zero. -/
theorem openViewAt_seedShift_cols {shape : Shape} {next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (words : Vector K (2 ^ shape.n))
    (claims : List (List E × E)) (ch : SwitchChallenges) (cs : List SwitchChallenges)
    (c : LastChallenges) (hγ : ch.γ.length = level.fold) (r : Level0Coins level ch)
    (t : TailCoins (next :: more) cs c) (y : Fin (2 ^ level.fold) → K)
    (hy : seedWeight level ch.γ y = 0)
    (b : Fin level.seedLen → K) :
    ((openViewAt shape words claims level next more ch cs c
        (r.1, r.2.1 + seedShift y b, r.2.2) t).1.1,
      (openViewAt shape words claims level next more ch cs c
        (r.1, r.2.1 + seedShift y b, r.2.2) t).1.2.1,
      (openViewAt shape words claims level next more ch cs c
        (r.1, r.2.1 + seedShift y b, r.2.2) t).2) =
    ((openViewAt shape words claims level next more ch cs c r t).1.1,
      (openViewAt shape words claims level next more ch cs c r t).1.2.1,
      (openViewAt shape words claims level next more ch cs c r t).2) := by
  obtain ⟨hdata, hdl, hmask⟩ := level0_facts hl words
  simp only [openViewAt, level0View, level0NextData]
  rw [foldAll_seedShift hγ hdata hdl _ _ y hy b,
    laneRounds_level0Lanes hγ hdata hdl hmask _ r.2.1 (r.2.1 + seedShift y b)
      (by simp [scaleLanes, firstWeights]) (length_mem_scaleLanes _ (by simp [firstWeights]))]

/-- **A shift of the seeds keeps the view of the opening** if its fold weight is zero and its seed
vector `b` vanishes at the positions of level `0`. -/
theorem openViewAt_seedShift {shape : Shape} {next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (words : Vector K (2 ^ shape.n))
    (claims : List (List E × E)) (ch : SwitchChallenges) (cs : List SwitchChallenges)
    (c : LastChallenges) (hγ : ch.γ.length = level.fold) (r : Level0Coins level ch)
    (t : TailCoins (next :: more) cs c) (y : Fin (2 ^ level.fold) → K)
    (hy : seedWeight level ch.γ y = 0)
    (b : Fin level.seedLen → K)
    (hb : ∀ p ∈ ch.queries, seedPart level (fun _ : Fin 1 ↦ p) b 0 = 0) :
    openViewAt shape words claims level next more ch cs c
        (r.1, r.2.1 + seedShift y b, r.2.2) t =
      openViewAt shape words claims level next more ch cs c r t := by
  obtain ⟨hdata, hdl, -⟩ := level0_facts hl words
  have hcols := openViewAt_seedShift_cols hl words claims ch cs c hγ r t y hy b
  simp only [Prod.mk.injEq] at hcols
  have hrows : (openViewAt shape words claims level next more ch cs c
      (r.1, r.2.1 + seedShift y b, r.2.2) t).1.2.2 =
      (openViewAt shape words claims level next more ch cs c r t).1.2.2 := by
    simp only [openViewAt, level0View]
    funext q u
    rw [laneValue_seedShift hγ hdata hdl _ _ y b u.isLt,
      hb ch.queries[q] (List.getElem_mem q.isLt), mul_zero, add_zero]
  exact Prod.ext (Prod.ext hcols.1 (Prod.ext hcols.2.1 hrows)) hcols.2.2

/-- **A seed vector that is `1` at `v` and `0` at the positions** (the seeds hide `t + 1`
values, `seedPart_surjective`), for at most `t` distinct positions outside
`v`. -/
theorem exists_seed_one_zero (hm : level.logDomain < 64)
    (hdim : level.laneLen < 2 ^ level.logDomain) {queries : List ℕ}
    (hqueries : ∀ p ∈ queries, p < 2 ^ level.logDomain) {v : ℕ} (hv : v < 2 ^ level.logDomain)
    (hvp : v ∉ queries) (hcount : queries.dedup.length + 1 ≤ level.seedLen) :
    ∃ b : Fin level.seedLen → K, seedPart level (fun _ : Fin 1 ↦ v) b 0 = 1 ∧
      ∀ p ∈ queries, seedPart level (fun _ : Fin 1 ↦ p) b 0 = 0 := by
  let x : Fin (queries.dedup.length + 1) → ℕ := Fin.cons v (dedupPoints queries)
  have hx : Function.Injective x := by
    refine Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ ↦ hvp ?_, dedupPoints_injective queries⟩
    rw [← hi]
    exact List.mem_dedup.1 (List.getElem_mem i.isLt)
  have hxq : ∀ q, x q < 2 ^ level.logDomain := fun q ↦
    Fin.cases hv (fun i ↦ hqueries _ (List.mem_dedup.1 (List.getElem_mem i.isLt))) q
  obtain ⟨b, hb⟩ := LeanPcs.seedPart_surjective level K x hm hdim hcount hxq hx (Fin.cons 1 0)
  have hval : ∀ i, seedPart level (fun _ : Fin 1 ↦ x i) b 0 =
      (Fin.cons 1 0 : Fin (queries.dedup.length + 1) → K) i := fun i ↦ congrFun hb i
  refine ⟨b, by simpa [x] using hval 0, fun p hp ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_dedup.2 hp)
  have h := hval (Fin.succ ⟨i, hi⟩)
  simp only [x, Fin.cons_succ] at h
  exact h

/-! ## The leaves of level `0` -/

/-- **The leaves of level `0`** that `Model.Prover.commit` builds from the words and the coins `r`.
-/
def level0Word (shape : Shape) (level : Level) (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) : Word :=
  (level0Commit shape level (Model.Prover.levelLanes level words.toArray r)).2.2

/-- **The leaf of level `0` at `v`** is the values at `v` of the `2^k` lanes. -/
theorem level0Word_eq {shape : Shape} (hs : shape.Valid)
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) {γ : List E} (hγ : γ.length = level.fold)
    (σ : Fin (γ.length + 1) → Fin 6 → K) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K)
    {v : ℕ} (hv : v < 2 ^ level.logDomain) :
    level0Word shape level words ⟨seedLists seeds, maskLists σ⟩ v =
      List.ofFn fun u : Fin (2 ^ level.fold) ↦ laneValue level
        ((level0Lanes level (firstData level words) σ seeds).getD u []) v := by
  obtain ⟨hdata, hdl, hmask⟩ := level0_facts hl words
  have hmem : level ∈ Model.zkLevels shape.n shape.logInvRate := by
    rw [hl]; exact List.mem_cons_self
  have hm := logDomain_lt_of_zkLevels hs hmem
  have hdim := dimension_lt_of_zkLevels hs hmem
  have haux := (zkLevels_head hs hl).2
  obtain ⟨hlen, hL⟩ := length_mem_level0Lanes hγ hdata hdl σ seeds
  have hdimL : 2 ^ level.mainVars + level.seedLen + 6 = level.laneLen := by
    simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen, hmask, haux]
    omega
  rw [level0Word, ← level0Lanes_eq_levelLanes words haux hγ]
  simp only [level0Commit, Model.Prover.firstWord]
  refine List.ext_getElem (by simp [hlen]) fun u h₁ h₂ ↦ ?_
  have hu : u < (level0Lanes level (firstData level words) σ seeds).length := by
    simp at h₂; omega
  simp only [List.getElem_map, List.getElem_ofFn]
  rw [encode_getD hm hdim.le (by simp [hL _ (List.getElem_mem hu), hdimL]) hv,
    ← ofK_laneValue, List.getD_eq_getElem _ _ hu]
  rfl

/-- **Word `u` of the leaf of level `0` at `v`** is the value of lane `u` at `v`. -/
theorem level0Word_getD {shape : Shape} (hs : shape.Valid)
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) {γ : List E} (hγ : γ.length = level.fold)
    (σ : Fin (γ.length + 1) → Fin 6 → K) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K)
    {v : ℕ} (hv : v < 2 ^ level.logDomain) {u : ℕ} (hu : u < 2 ^ level.fold) :
    (level0Word shape level words ⟨seedLists seeds, maskLists σ⟩ v).getD u 0 =
      laneValue level ((level0Lanes level (firstData level words) σ seeds).getD u []) v := by
  rw [level0Word_eq hs hl words hγ σ seeds hv, List.getD_eq_getElem _ _ (by simpa using hu),
    List.getElem_ofFn]

/-- **The leaf of level `0` at `v` after a shift** of the seeds moves by `y_u` times the seed part
of `b` at `v` on each lane `u`. -/
theorem level0Word_seedShift {shape : Shape}
    (hs : shape.Valid) {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) {γ : List E}
    (hγ : γ.length = level.fold) (σ : Fin (γ.length + 1) → Fin 6 → K)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K) (y : Fin (2 ^ level.fold) → K)
    (b : Fin level.seedLen → K) {v : ℕ} (hv : v < 2 ^ level.logDomain) {u : ℕ}
    (hu : u < 2 ^ level.fold) :
    (level0Word shape level words ⟨seedLists (seeds + seedShift y b), maskLists σ⟩
        v).getD u 0 =
      (level0Word shape level words ⟨seedLists seeds, maskLists σ⟩ v).getD u 0 +
        y ⟨u, hu⟩ * seedPart level (fun _ : Fin 1 ↦ v) b 0 := by
  obtain ⟨hdata, hdl, -⟩ := level0_facts hl words
  rw [level0Word_getD hs hl words hγ σ _ hv hu, level0Word_getD hs hl words hγ σ _ hv hu,
    laneValue_seedShift hγ hdata hdl σ seeds y b hu]

/-- **The leaf of level `0` at a zero of the seed vector** is the same after a shift. -/
theorem level0Word_seedShift_of_zero {shape : Shape}
    (hs : shape.Valid) {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) {γ : List E}
    (hγ : γ.length = level.fold) (σ : Fin (γ.length + 1) → Fin 6 → K)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K) (y : Fin (2 ^ level.fold) → K)
    (b : Fin level.seedLen → K) {p : ℕ} (hp : p < 2 ^ level.logDomain)
    (hb : seedPart level (fun _ : Fin 1 ↦ p) b 0 = 0) :
    level0Word shape level words ⟨seedLists (seeds + seedShift y b), maskLists σ⟩ p =
      level0Word shape level words ⟨seedLists seeds, maskLists σ⟩ p := by
  obtain ⟨hdata, hdl, -⟩ := level0_facts hl words
  rw [level0Word_eq hs hl words hγ σ _ hp, level0Word_eq hs hl words hγ σ _ hp]
  congr 1
  funext u
  rw [laneValue_seedShift hγ hdata hdl σ seeds y b u.isLt, hb, mul_zero, add_zero]

/-! ## The first Keccak block of a leaf -/

/-- **The lanes of the first Keccak block** of a leaf of level `0`: the block holds the first `17`
words of the leaf, and word `u` is the value of lane `u`. -/
def blockLanes (shape : Shape) : ℕ := min 17 shape.lanes

/-- **Six free words in the first block for every valid shape**: the first block has
`min 17 2^k_0 ≥ 6 + 3` lanes, since `k_0 = min (n - 12) 6 ≥ 4`. -/
theorem _root_.LeanPcs.Shape.Valid.six_add_three_le_blockLanes
    {shape : Shape} (h : shape.Valid) :
    6 + 3 ≤ blockLanes shape := by
  have hfold : 4 ≤ firstFold shape.n := by
    have := h.1
    simp only [firstFold, minVariables, Whir.initialFold] at this ⊢
    omega
  have h16 : 2 ^ 4 ≤ 2 ^ firstFold shape.n := Nat.pow_le_pow_right (by norm_num) hfold
  simp only [blockLanes, Shape.lanes]
  omega

/-- **A shift of the lanes of the first Keccak block**, `0` on the other lanes. -/
def firstBlockShift (shape : Shape) (level : Level) :
    (Fin (blockLanes shape) → K) →+ (Fin (2 ^ level.fold) → K) where
  toFun y s := if h : s.val < blockLanes shape then y ⟨s, h⟩ else 0
  map_zero' := by funext s; simp
  map_add' y y' := by
    funext s
    by_cases h : s.val < blockLanes shape
    · simp only [Pi.add_apply, h, ↓reduceDIte]
    · simp only [Pi.add_apply, h, ↓reduceDIte, add_zero]

/-- The shifts of the first block with fold weight zero. -/
abbrev FirstBlockKernel (shape : Shape) (level : Level) (γ : List E) : Type :=
  {y : Fin (blockLanes shape) → K //
    seedWeight level γ (firstBlockShift shape level y) = 0}

/-- **The kernel of the fold weight on the first block** has at least `|K|^m / |E|` elements,
`m = blockLanes`. -/
private theorem card_pow_le_card_firstBlockKernel (shape : Shape) (level : Level)
    (γ : List E) :
    Fintype.card K ^ blockLanes shape ≤
      Fintype.card (FirstBlockKernel shape level γ) * Fintype.card E := by
  classical
  have h := card_le_card_ker_mul
    ((seedWeight level γ).comp (firstBlockShift shape level))
  rwa [Fintype.card_fun, Fintype.card_fin, ← Fintype.card_subtype] at h

/-- `|E| = |K|^3`. -/
theorem card_E_eq_pow : Fintype.card E = Fintype.card K ^ 3 := by
  rw [Fintype.card_congr E.equivFn, Fintype.card_fun, Fintype.card_fin]

/-- **The first block of a leaf of level `0` given an event** ([CFW26] Lemma B.1 on the words of
the first Keccak block). If each shift `y` of the block kernel at `γ` keeps the probability of the
event `A` with the words `L` moved by `y`, then `A` and `L = W` hold at most a `|K|^-free` share
of `A`, for `free + 3 ≤ blockLanes`. -/
theorem prEvent_blockWords_le {X : Type} (mx : ProbComp X) (shape : Shape) (level : Level)
    (γ : List E) {free : ℕ} (hfree : free + 3 ≤ blockLanes shape) (A : X → Prop)
    (L W : X → Fin (blockLanes shape) → K)
    (hshift : ∀ y : FirstBlockKernel shape level γ,
      Pr{let x ← mx}[A x ∧ L x = W x + y.1] = Pr{let x ← mx}[A x ∧ L x = W x]) :
    Pr{let x ← mx}[A x ∧ L x = W x] ≤
      Pr{let x ← mx}[A x] * ((Fintype.card K ^ free : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := prEvent_and_mul_card_le_of_eq mx A L W Subtype.val_injective hshift
  have hcard : Fintype.card K ^ free ≤ Fintype.card (FirstBlockKernel shape level γ) := by
    have hc := card_pow_le_card_firstBlockKernel shape level γ
    rw [card_E_eq_pow] at hc
    refine Nat.le_of_mul_le_mul_right (le_trans ?_ hc) (pow_pos Fintype.card_pos 3)
    rw [← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos hfree
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl (ENNReal.natCast_ne_top _))]
  exact le_trans (by gcongr) h

/-! ## The coins of the view -/

/-- **The coins of the view of the opening** at the challenges `ch :: cs` and `c`, as
`honestCoins_evalDistEq` draws them. -/
def viewCoins (level next : Level) (more : List Level)
    (ch : SwitchChallenges) (cs : List SwitchChallenges) (c : LastChallenges) :
    ProbComp (Level0Coins level ch × TailCoins (next :: more) cs c) := do
  let r ← $ᵗ (Level0Coins level ch)
  let t ← tailCoins (next :: more) cs c
  return (r, t)

/-- The coins `x` of the view of the opening with the seeds of level `0` shifted. -/
def shiftCoins {ch : SwitchChallenges} {T : Type}
    (y : Fin (2 ^ level.fold) → K) (b : Fin level.seedLen → K)
    (x : Level0Coins level ch × T) : Level0Coins level ch × T :=
  ((x.1.1, x.1.2.1 + seedShift y b, x.1.2.2), x.2)

/-- **A shift of the seeds keeps the law of the coins of the view.** -/
private theorem map_shiftCoins_viewCoins {next : Level} {more : List Level}
    (ch : SwitchChallenges) (cs : List SwitchChallenges) (c : LastChallenges)
    (y : Fin (2 ^ level.fold) → K) (b : Fin level.seedLen → K) :
    shiftCoins y b <$> viewCoins level next more ch cs c =ᵈ
      viewCoins level next more ch cs c := by
  let gr : Level0Coins level ch → Level0Coins level ch :=
    fun r ↦ (r.1, r.2.1 + seedShift y b, r.2.2)
  have hgr : Function.Bijective gr := Function.bijective_iff_has_inverse.2
    ⟨fun r ↦ (r.1, r.2.1 - seedShift y b, r.2.2), fun r ↦ by simp [gr], fun r ↦ by simp [gr]⟩
  have e1 : shiftCoins y b <$> viewCoins level next more ch cs c =
      (gr <$> ($ᵗ (Level0Coins level ch))) >>= fun r ↦
        (fun t ↦ (r, t)) <$> tailCoins (next :: more) cs c := by
    simp only [viewCoins, map_bind, bind_map_left, bind_pure_comp, Functor.map_map]
    rfl
  have e2 : viewCoins level next more ch cs c = ($ᵗ (Level0Coins level ch)) >>=
      fun r ↦ (fun t ↦ (r, t)) <$> tailCoins (next :: more) cs c := by
    simp only [viewCoins, bind_pure_comp]
  rw [e1, e2]
  exact (SampleableType.map_uniformSample_evalDistEq_of_bijective hgr).bind fun r ↦
    EvalDistEq.refl _

/-- The honest coins on the challenges `ch :: cs`, `c` of a tape are the coins of the view. -/
theorem prEvent_honestCoins {shape : Shape} {next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) {ch : SwitchChallenges}
    {cs : List SwitchChallenges} {c : LastChallenges} (τ : ℕ → E)
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c))
    (P : LaneRandomness K × List SwitchRandomness → Prop) :
    Pr{let x ← honestCoins shape}[P x] = Pr{let z ← viewCoins level next more ch cs c}[
      P (⟨seedLists z.1.2.1, maskLists z.1.1⟩,
        levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2)] := by
  rw [(honestCoins_evalDistEq hl τ htape).prEvent_eq, prEvent_map]
  rfl

/-! ## The run of the opening after a shift -/

/-- **A shift of the seeds keeps the history before the openings**: a query-free prefix of the run
on a tape is a prefix of the run after a shift of the seeds of level `0` with fold weight zero. -/
theorem prefix_openRun_seedShift_iff {shape : Shape}
    (hvalid : shape.Valid) {next : Level} {more : List Level} (τ : ℕ → E)
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) {ch : SwitchChallenges}
    {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c)) (claims : List (List E × E))
    (words : Vector K (2 ^ shape.n)) {P : List Ev} (hP : queryCount P ≤ 0)
    (hγ : ch.γ.length = level.fold) (y : Fin (2 ^ level.fold) → K)
    (hy : seedWeight level ch.γ y = 0)
    (b : Fin level.seedLen → K) (z : Level0Coins level ch × TailCoins (next :: more) cs c) :
    P <+: (openRun (onTape τ) shape claims words
      ⟨seedLists (z.1.2.1 + seedShift y b), maskLists z.1.1⟩
      (levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2)).1 ↔
    P <+: (openRun (onTape τ) shape claims words ⟨seedLists z.1.2.1, maskLists z.1.1⟩
      (levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2)).1 := by
  rw [openRun_eq hl, openRun_eq hl]
  refine (prefix_beforeQueries_iff hP _).symm.trans (Iff.trans (iff_of_eq (congrArg (P <+: ·) ?_))
    (prefix_beforeQueries_iff hP _))
  refine (beforeQueries_causalRun _ _ _ _ [level0Commit shape level
    (Model.Prover.levelLanes level words.toArray ⟨seedLists z.1.2.1, maskLists z.1.1⟩)] []).trans ?_
  exact congrArg (fun h ↦ beforeQueries 0 h.1) (run_open_words τ hvalid hl claims htape
    words words (z.1.1, z.1.2.1 + seedShift y b, z.1.2.2) z.1 z.2 z.2 _ _ rfl
    (openViewAt_seedShift_cols hl words claims ch cs c hγ z.1 z.2 y hy b)).1

/-- **The first block of a leaf of level `0` given a prefix and opened leaves, on a fixed tape**
([CFW26] Lemma B.1 on the words of the first Keccak block). For a prefix `P` that has no opened
rows, with leaves `us` of the opened positions other than `v`, or for a tape that does not open
`v` at level `0`, with no leaves, the honest coins give the prefix `P`, the words `ws` of the
leaves `us` and the words `w` as the first `blockLanes` words of the leaf at `v` with at most
`|K|^-free` times the probability of the prefix and the leaves `us`, for
`free + 3 ≤ blockLanes`. -/
theorem prEvent_level0Block_prefix_rows_onTape_le {shape : Shape}
    (hvalid : shape.Valid) {next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) (τ : ℕ → E)
    (claims : List (List E × E)) (words : Vector K (2 ^ shape.n)) {free : ℕ}
    (hfree : free + 3 ≤ blockLanes shape) {P : List Ev} {us : List ℕ} {v : ℕ}
    (hv : v < 2 ^ level.logDomain)
    (hP : (queryCount P ≤ 0 ∧ (∀ u ∈ us, u ∈ (switchAt τ level 0).1.queries) ∧ v ∉ us) ∨
      (us = [] ∧ v ∉ (switchAt τ level 0).1.queries))
    (ws : ℕ → List K) (w : Fin (blockLanes shape) → K) :
    Pr{let x ← honestCoins shape}[P <+: (openRun (onTape τ) shape claims words x.1
        x.2).1 ∧ (∀ u ∈ us, level0Word shape level words x.1 u = ws u) ∧
        (fun u : Fin (blockLanes shape) ↦ (level0Word shape level words x.1 v).getD u 0) =
          w] ≤
      Pr{let x ← honestCoins shape}[P <+: (openRun (onTape τ) shape claims words x.1
        x.2).1 ∧ ∀ u ∈ us, level0Word shape level words x.1 u = ws u] *
        ((Fintype.card K ^ free : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨ch, cs, c, htape⟩ : ∃ ch cs c, tailAt τ (level :: next :: more) 0 = (ch :: cs, c) :=
    ⟨_, _, _, rfl⟩
  have hch : (switchAt τ level 0).1 = ch := by
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    exact htape.1.1
  have hs := hvalid
  have hmem : level ∈ Model.zkLevels shape.n shape.logInvRate := by
    rw [hl]; exact List.mem_cons_self
  have hm := logDomain_lt_of_zkLevels hs hmem
  have hdim := dimension_lt_of_zkLevels hs hmem
  obtain ⟨hγ, hq, -⟩ := fit_tailAt τ hs hl htape
  have hus : ∀ u ∈ us, u < 2 ^ level.logDomain := by
    rcases hP with ⟨-, hus, -⟩ | ⟨rfl, -⟩
    · exact fun u hu ↦ hq.2 u (hch ▸ hus u hu)
    · simp
  obtain ⟨b, hb1, hbus, hb0⟩ : ∃ b : Fin level.seedLen → K,
      seedPart level (fun _ : Fin 1 ↦ v) b 0 = 1 ∧
      (∀ u ∈ us, seedPart level (fun _ : Fin 1 ↦ u) b 0 = 0) ∧
      (queryCount P ≤ 0 ∨ ∀ p ∈ ch.queries, seedPart level (fun _ : Fin 1 ↦ p) b 0 = 0) := by
    rcases hP with ⟨hP, husq, hvus⟩ | ⟨rfl, hvp⟩
    · obtain ⟨b, hb1, hb0⟩ := exists_seed_one_zero hm hdim hus hv hvus (by
        have := ((List.nodup_dedup us).subperm fun u hu ↦
          hch ▸ husq u (List.mem_dedup.1 hu)).length_le
        have h := hq.1
        rw [Level.seedLen]
        omega)
      exact ⟨b, hb1, hb0, .inl hP⟩
    · obtain ⟨b, hb1, hb0⟩ := exists_seed_one_zero hm hdim hq.2 hv
        (hch ▸ hvp) (by
          have := (List.dedup_sublist ch.queries).length_le
          have h := hq.1
          rw [Level.seedLen]
          omega)
      exact ⟨b, hb1, by simp, .inr hb0⟩
  rw [prEvent_honestCoins hl τ htape, prEvent_honestCoins hl τ htape]
  let A := fun z : Level0Coins level ch × TailCoins (next :: more) cs c ↦
    P <+: (openRun (onTape τ) shape claims words ⟨seedLists z.1.2.1, maskLists z.1.1⟩
      (levelsCoins (next :: more) cs c (List.ofFn z.1.2.2) z.2)).1 ∧
    ∀ u ∈ us, level0Word shape level words ⟨seedLists z.1.2.1, maskLists z.1.1⟩ u = ws u
  let L := fun (z : Level0Coins level ch × TailCoins (next :: more) cs c)
      (u : Fin (blockLanes shape)) ↦
    (level0Word shape level words ⟨seedLists z.1.2.1, maskLists z.1.1⟩ v).getD u 0
  have hA : ∀ (y : FirstBlockKernel shape level ch.γ) z,
      A (shiftCoins (firstBlockShift shape level y.1) b z) ↔ A z := by
    intro y z
    refine and_congr ?_ (forall₂_congr fun u hu ↦ iff_of_eq (congrArg (· = ws u)
      (level0Word_seedShift_of_zero hs hl words hγ z.1.1 z.1.2.1 _ b
        (hus u hu) (hbus u hu))))
    rcases hb0 with hP | hb0
    · exact prefix_openRun_seedShift_iff hvalid τ hl htape claims words hP hγ _
        y.2 b z
    · rw [openRun_eq hl, openRun_eq hl]
      have h := (run_open τ hvalid hl claims htape words words
        (z.1.1, z.1.2.1 + seedShift (firstBlockShift shape level y.1) b, z.1.2.2) z.1 z.2 z.2
        (openViewAt_seedShift hl words claims ch cs c hγ z.1 z.2 _ y.2 b hb0)).1
      exact iff_of_eq (congrArg (fun o ↦ P <+: o.1) h)
  have hL : ∀ (y : FirstBlockKernel shape level ch.γ) z,
      L (shiftCoins (firstBlockShift shape level y.1) b z) = L z + y.1 := by
    intro y z
    funext u
    have hu : u.val < 2 ^ level.fold := by
      have h := u.isLt
      simp only [blockLanes, Shape.lanes, ← (zkLevels_masks hl).1] at h
      omega
    have h := level0Word_seedShift hs hl words hγ z.1.1 z.1.2.1
      (firstBlockShift shape level y.1) b hv hu
    rw [hb1, mul_one] at h
    simp only [L, shiftCoins, Pi.add_apply]
    rw [h]
    simp [firstBlockShift, u.isLt]
  simp only [← and_assoc]
  refine prEvent_blockWords_le _ shape level ch.γ hfree A L (fun _ ↦ w) fun y ↦ ?_
  rw [← (map_shiftCoins_viewCoins ch cs c (firstBlockShift shape level y.1) b).prEvent_eq,
    prEvent_map]
  simp only [hA, hL, add_left_inj]

end Level0

end

end LeanPcs.Zk
