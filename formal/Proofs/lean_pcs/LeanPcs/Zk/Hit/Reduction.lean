/-
  LeanPcs.Zk.Hit.Reduction

  The reduction of the hit probability of the ideal game of `realZkGame` to the estimates on hidden
  leaves.
-/

module

public import LeanPcs.Zk.Hit.Log
import LeanPcs.Zk.Games.Exchange
import LeanVM.Protocol.Compile.Rom.Encoding
import LeanPcs.ToMathlib.List
import LeanPcs.Parameters.Shape

/-!
# The reduction of a hit

* `TreeIndexRule` says that the trees of every run have the shapes of `treeShapes`.
* `BadStep` is a fresh answer at an endpoint of the table, or the answer of a tree call with the
  capacity of an input of the table, of the state it absorbs into or of zero (classes 4c and 5).
  For a game of cost at most `B ≤ 2^1599`, a run has one with probability at most
  `B (B + 2) / 2^512 + B² / 2^1599` (`prEvent_badFrom_loggedZkRun_le`).
* `hit_cover` puts the first hit of a run with no bad answer in a class. The classes of a hit are
  * classes 1 and 2, a forward call at a block of a hidden leaf (`ForwardHit`),
  * class 3, an inverse call at a label of a hidden leaf (`InverseHit`),
  * class 4a, a tree call at a first block equal to an input older than the birth of the tree
    (`BirthHit`),
  * class 4b, a tree call at a first block equal to the first block of another leaf of the tree
    (`PairHit`),
  * classes 4c and 5, a bad answer (`BadStep`).
* `hitProb_realZkGame_le_of_estimates` is the union bound over the classes.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The index rule -/

/-- **The index rule of the trees.** Every log of `loggedZkRun` has segments whose trees have the
shapes of `treeShapes` of its shape. Tree `i` has `2^height` leaves of `count` tree calls each. -/
def TreeIndexRule (adversary : ZeroKnowledgeAdversary) : Prop :=
  ∀ z ∈ support (loggedZkRun adversary), ∃ trees, Segments [] z.2 trees ∧
    List.Forall₂ (fun t s ↦ t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = s.2) trees
      ((treeShapes z.1.2).take trees.length)

/-! ## The bad answers -/

/-- **Two states with one capacity**, lanes `17` to `24`. -/
def SameCapacity (y x : KeccakState) : Prop := ∀ j (hj : j < 25), 17 ≤ j → y[j] = x[j]

/-- **A bad answer** on the table `t`. It is a fresh answer of a call at an endpoint of the table,
or the answer of a tree call at an output of the table or with the capacity of an input of the
table, of its own input or of zero. -/
def BadStep (t : Table KeccakState) : ((op : EdgeOp KeccakState) × op.Answer) → Prop
  | ⟨.call (.forward x), y⟩ => forwardLookup t.live x = none ∧ y ∈ t.all.map Prod.snd
  | ⟨.call (.inverse y), x⟩ => inverseLookup t.live y = none ∧ x ∈ t.all.map Prod.fst
  | ⟨.reserve x, y⟩ => y ∈ t.all.map Prod.snd ∨
      ∃ x' ∈ x :: Vector.replicate 25 0 :: t.all.map Prod.fst, SameCapacity y x'
  | ⟨.coin _, _⟩ | ⟨.install _ _, _⟩ => False

/-- **A bad answer in a log** at an index from `s` on. -/
def BadFrom (s : ℕ) (log : ZkLog) : Prop :=
  ∃ k, s ≤ k ∧ ∃ hk : k < log.length, BadStep (logTable (log.take k)) log[k]

/-- **The cost of a log**, the number of its calls and tree calls. -/
def logCost (log : ZkLog) : ℕ := (log.map fun e ↦ e.1.cost).sum

/-- The bound of one bad answer from a table of fewer than `B` edges. -/
noncomputable def badBound (B : ℕ) : ℝ≥0∞ :=
  ((B + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 + (B : ℝ≥0∞) / 2 ^ 1599

/-! ## The runs of the logged game -/

/-- **One operation of the logged game** appends its entry, with the table of the log. -/
theorem run_logImpl (op : EdgeOp KeccakState) (L : ZkLog) :
    (logImpl op).run (logTable L, L) = (fun a ↦ (a, logTable (L ++ [⟨op, a⟩]), L ++ [⟨op, a⟩])) <$>
      (idealImpl op).run' (logTable L) := by
  simp only [logImpl, StateT.run_mk, run_idealImpl, Functor.map_map, logTable_append_singleton]

/-- **A run of cost at most `Q`** appends entries of cost at most `Q` to the log. -/
theorem logCost_run {α : Type} (g : ZkComp α) (Q : ℕ) (hg : QueryCostAtMost g EdgeOp.cost Q)
    (L : ZkLog) (z : α × Table KeccakState × ZkLog)
    (hz : z ∈ support ((simulateQ logImpl g).run (logTable L, L))) :
    ∃ new, z.2.2 = L ++ new ∧ logCost new ≤ Q := by
  induction g using OracleComp.inductionOn generalizing Q L z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], by simp, by simp [logCost]⟩
  | query_bind op k ih =>
    obtain ⟨hc, hk⟩ := (isQueryBound_query_bind_iff _ _ _ _ _).mp hg
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, run_logImpl, bind_map_left, support_bind, Set.mem_iUnion] at hz
    obtain ⟨a, -, hz⟩ := hz
    obtain ⟨new, hnew, hcost⟩ := ih a (Q - op.cost) (hk a) _ z hz
    refine ⟨⟨op, a⟩ :: new, by simp [hnew], ?_⟩
    simp only [logCost, List.map_cons, List.sum_cons] at hcost ⊢
    omega

/-- **One entry grows the table by at most its cost.** -/
theorem length_tableStep_le (t : Table KeccakState) (e : (op : EdgeOp KeccakState) × op.Answer) :
    (tableStep t e).length ≤ t.length + e.1.cost := by
  obtain ⟨op, a⟩ := e
  rcases op with n | (x | y) | x | ⟨x, y⟩ <;> simp only [tableStep, EdgeOp.cost]
  · omega
  · split <;> simp
  · split <;> simp
  · simp
  · split <;> simp [Table.install]

/-- **A table has at most the cost of its log** as length. -/
theorem length_logTable_le (L : ZkLog) : (logTable L).length ≤ logCost L := by
  induction L using List.reverseRecOn with
  | nil => simp [logTable]
  | append_singleton L e ih =>
    rw [logTable_append_singleton]
    have := length_tableStep_le (logTable L) e
    simp only [logCost, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at ih ⊢
    omega

/-! ## The probability of a bad answer -/

/-- The states are `2^1600`. -/
private theorem card_keccakState (inst : Fintype KeccakState) :
    (@Fintype.card KeccakState inst : ℝ≥0∞) = 2 ^ 1600 := by
  rw [Rom.card_vec 25 _, Nat.cast_pow, Nat.cast_ofNat]

/-- **At least `2^1599` states lie outside a list** of at most `2^1599` states. -/
theorem two_pow_le_card_filter_not_mem (inst : Fintype KeccakState) (l : List KeccakState)
    (dec : DecidablePred fun y ↦ y ∉ l) (hl : (l.length : ℝ≥0∞) ≤ 2 ^ 1599) :
    (2 : ℝ≥0∞) ^ 1599 ≤ (@Finset.filter _ (fun y ↦ y ∉ l) dec (@Finset.univ _ inst)).card := by
  have hfree : @Finset.filter _ (fun y ↦ y ∉ l) dec (@Finset.univ _ inst) = l.toFinsetᶜ := by
    ext; simp
  rw [hfree, Finset.card_compl, ENNReal.natCast_sub, card_keccakState]
  refine ENNReal.le_sub_of_add_le_left (ENNReal.natCast_ne_top _) ?_
  calc _ ≤ (2 : ℝ≥0∞) ^ 1599 + 2 ^ 1599 :=
        add_le_add_left ((Nat.cast_le.mpr (List.toFinset_card_le l)).trans hl) _
    _ = 2 ^ 1600 := by rw [← two_mul, ← pow_succ']

/-- The states in a list `A` that satisfy `p` are at most `|A|`. -/
private theorem card_filter_mem_le (inst : Fintype KeccakState) (A : List KeccakState)
    (p : KeccakState → Prop) (dec : DecidablePred p) (hp : ∀ y, p y → y ∈ A) :
    (@Finset.filter _ p dec (@Finset.univ _ inst)).card ≤ A.length :=
  (Finset.card_le_card fun y hy ↦ List.mem_toFinset.mpr (hp y (Finset.mem_filter.mp hy).2)).trans
    (List.toFinset_card_le A)

/-- **A fresh state outside `l` is in `A`** with probability at most `|A| / 2^1599`, for
`|l| ≤ 2^1599`. -/
theorem prEvent_uniformAvoiding_mem_le (l A : List KeccakState)
    (hl : (l.length : ℝ≥0∞) ≤ 2 ^ 1599) :
    Pr{let y ← uniformAvoiding l}[y ∈ A] ≤ (A.length : ℝ≥0∞) / 2 ^ 1599 := by
  have hex : ∃ y, y ∉ l := by
    by_contra! h
    have hcard := two_pow_le_card_filter_not_mem inferInstance l inferInstance hl
    rw [Finset.filter_false_of_mem fun y _ ↦ not_not.mpr (h y), Finset.card_empty,
      Nat.cast_zero] at hcard
    exact absurd hcard (by simp)
  refine (prEvent_uniformAvoiding hex (· ∈ A)).trans_le ?_
  exact ENNReal.div_le_div (Nat.cast_le.mpr (card_filter_mem_le _ A _ _ fun _ h ↦ h.2))
    (two_pow_le_card_filter_not_mem _ l _ hl)

/-- **A uniform state is in `A`** with probability at most `|A| / 2^1599`. -/
theorem prEvent_uniformSample_mem_le_two_pow (A : List KeccakState) :
    Pr{let y ← $ᵗ KeccakState}[y ∈ A] ≤ (A.length : ℝ≥0∞) / 2 ^ 1599 := by
  rw [SampleableType.prEvent_uniformSample, card_keccakState]
  exact ENNReal.div_le_div (Nat.cast_le.mpr (card_filter_mem_le _ A _ _ fun _ h ↦ h))
    (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- The states with the capacity of `x` are at most `2^1088`. -/
private theorem card_filter_sameCapacity_le (inst : Fintype KeccakState) (x : KeccakState)
    (dec : DecidablePred fun y ↦ SameCapacity y x) :
    ((@Finset.filter _ (fun y ↦ SameCapacity y x) dec (@Finset.univ _ inst)).card : ℝ≥0∞) ≤
      2 ^ 1088 := by
  let f (y : KeccakState) : Vector UInt64 17 := Vector.ofFn fun j ↦ y[j.val]'(by omega)
  have hinj :
      Set.InjOn f (@Finset.filter _ (fun y ↦ SameCapacity y x) dec (@Finset.univ _ inst)) := by
    intro y hy y' hy' h
    have hy := (Finset.mem_filter.mp hy).2
    have hy' := (Finset.mem_filter.mp hy').2
    ext j hj
    by_cases h17 : j < 17
    · simpa [f] using congrArg (·[j]'h17) h
    · rw [hy j hj (by omega), hy' j hj (by omega)]
  rw [← Finset.card_image_of_injOn hinj]
  refine (Nat.cast_le.mpr (Finset.card_le_univ _)).trans_eq ?_
  rw [Rom.card_vec 17 _, Nat.cast_pow, Nat.cast_ofNat]

/-- **A uniform state has a given capacity** with probability at most `2^-512`. -/
theorem prEvent_sameCapacity_le (x : KeccakState) :
    Pr{let y ← $ᵗ KeccakState}[SameCapacity y x] ≤ (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample, card_keccakState]
  calc _ ≤ (2 : ℝ≥0∞) ^ 1088 / 2 ^ 1600 :=
        ENNReal.div_le_div_right (card_filter_sameCapacity_le _ x _) _
    _ = (2 ^ 512 : ℝ≥0∞)⁻¹ := by
        rw [show (1600 : ℕ) = 1088 + 512 from rfl, pow_add, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- **One bad answer** from a table of fewer than `B` edges has probability at most
`badBound B`. -/
theorem prEvent_badStep_le (B : ℕ) (hB : (B : ℝ≥0∞) ≤ 2 ^ 1599) (op : EdgeOp KeccakState)
    (t : Table KeccakState) (ht : t.length < B) :
    Pr{let a ← (idealImpl op).run' t}[BadStep t ⟨op, a⟩] ≤ badBound B := by
  have hall {f : KeccakState × KeccakState → KeccakState} :
      ((t.all.map f).length : ℝ≥0∞) / 2 ^ 1599 ≤ (B : ℝ≥0∞) / 2 ^ 1599 :=
    ENNReal.div_le_div_right (Nat.cast_le.mpr (by simp [Table.all]; omega)) _
  have hlive {f : KeccakState × KeccakState → KeccakState} :
      ((t.live.map f).length : ℝ≥0∞) ≤ 2 ^ 1599 := by
    refine le_trans (Nat.cast_le.mpr ?_) hB
    simp only [Table.live, List.length_map]
    exact ((List.length_filter_le _ _).trans ht.le)
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · simp [BadStep]
  · simp only [idealImpl, StateT.run'_eq, StateT.run_mk]
    cases hl : forwardLookup t.live x with
    | some y => simp [BadStep, hl]
    | none =>
      simp only [Functor.map_map, BadStep, hl, true_and]
      exact ((prEvent_uniformAvoiding_mem_le _ _ hlive).trans hall).trans le_add_self
  · simp only [idealImpl, StateT.run'_eq, StateT.run_mk]
    cases hl : inverseLookup t.live y with
    | some x => simp [BadStep, hl]
    | none =>
      simp only [Functor.map_map, BadStep, hl, true_and]
      exact ((prEvent_uniformAvoiding_mem_le _ _ hlive).trans hall).trans le_add_self
  · simp only [idealImpl, StateT.run'_eq, StateT.run_mk, Functor.map_map, BadStep]
    refine (prEvent_or_le _ _ _).trans (le_of_le_of_eq (add_le_add
      ((prEvent_uniformSample_mem_le_two_pow _).trans hall) ?_) (add_comm _ _))
    classical
    let X := x :: Vector.replicate 25 0 :: t.all.map Prod.fst
    calc _ ≤ Pr{let y ← $ᵗ KeccakState}[∃ x' ∈ X.toFinset, SameCapacity y x'] :=
          prEvent_mono _ _ _ fun y ⟨x', hx', h⟩ ↦ ⟨x', List.mem_toFinset.mpr hx', h⟩
      _ ≤ ∑ x' ∈ X.toFinset, Pr{let y ← $ᵗ KeccakState}[SameCapacity y x'] :=
          prEvent_exists_finset_le _ _ _
      _ ≤ ∑ _x' ∈ X.toFinset, (2 ^ 512 : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum fun x' _ ↦ prEvent_sameCapacity_le x'
      _ ≤ ((B + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          refine mul_le_mul_left (Nat.cast_le.mpr ?_) _
          refine (List.toFinset_card_le X).trans ?_
          simp [X, Table.all]
          omega
  · simp [BadStep]

/-- **One operation** gives a bad answer with probability at most its cost times `badBound B`,
from a table of at most `B` edges less its cost. -/
theorem prEvent_badStep_le_cost (B : ℕ) (hB : (B : ℝ≥0∞) ≤ 2 ^ 1599) (op : EdgeOp KeccakState)
    (t : Table KeccakState) (ht : t.length + op.cost ≤ B) :
    Pr{let a ← (idealImpl op).run' t}[BadStep t ⟨op, a⟩] ≤ op.cost * badBound B := by
  rcases op with n | q | x | ⟨x, y⟩
  · simp [BadStep]
  · simpa [EdgeOp.cost] using prEvent_badStep_le B hB _ t (by simp [EdgeOp.cost] at ht; omega)
  · simpa [EdgeOp.cost] using prEvent_badStep_le B hB _ t (by simp [EdgeOp.cost] at ht; omega)
  · simp [BadStep]

/-- **Bad answers after a log.** A run of cost at most `Q` from a log whose table has at most
`B - Q` edges gives a bad answer after the log with probability at most `Q badBound B`. -/
theorem prEvent_badFrom_le (B : ℕ) (hB : (B : ℝ≥0∞) ≤ 2 ^ 1599) {α : Type} (g : ZkComp α)
    (Q : ℕ) (hg : QueryCostAtMost g EdgeOp.cost Q) (L : ZkLog)
    (hL : (logTable L).length + Q ≤ B) :
    Pr{let z ← (simulateQ logImpl g).run (logTable L, L)}[BadFrom L.length z.2.2] ≤
      Q * badBound B := by
  induction g using OracleComp.inductionOn generalizing Q L with
  | pure a =>
    have : ¬ BadFrom L.length L := fun ⟨k, hk, hk', _⟩ ↦ by omega
    simp [this]
  | query_bind op k ih =>
    obtain ⟨hc, hk⟩ := (isQueryBound_query_bind_iff _ _ _ _ _).mp hg
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, run_logImpl, bind_map_left]
    refine (prEvent_bind_le_prEvent_add_mul_prEvent_not_of_support _ _
      (fun a : op.Answer ↦ BadStep (logTable L) ⟨op, a⟩) _
      (ε := ((Q - op.cost : ℕ) : ℝ≥0∞) * badBound B)
      fun a _ hnot ↦ ?_).trans ?_
    · refine (prEvent_mono_of_support _ _ (fun z ↦ BadFrom (L.length + 1) z.2.2)
        fun z hz h ↦ ?_).trans (le_of_eq_of_le (by rw [List.length_append, List.length_singleton])
          (ih a (Q - op.cost) (hk a) (L ++ [Sigma.mk op a]) ?_))
      · obtain ⟨new, hnew, -⟩ := logCost_run _ _ (hk a) _ z hz
        obtain ⟨j, hj, hjl, hbad⟩ := h
        refine ⟨j, ?_, hjl, hbad⟩
        refine Nat.lt_of_le_of_ne hj fun hjL ↦ hnot ?_
        subst hjL
        simp only [hnew, List.append_assoc, List.singleton_append] at hbad
        simpa using hbad
      · have : (tableStep (logTable L) ⟨op, a⟩).length ≤ (logTable L).length + op.cost :=
          length_tableStep_le (logTable L) ⟨op, a⟩
        rw [logTable_append_singleton]
        omega
    · refine (add_le_add (prEvent_badStep_le_cost B hB op _ (by omega))
        (mul_le_of_le_one_right zero_le (prEvent_le_one _))).trans_eq ?_
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hc]

/-! ## The table of a log -/

/-- **An input of edges with distinct inputs** has the output of its edge. -/
theorem forwardLookup_eq_some {E : PermutationEdges KeccakState} (h : (E.map Prod.fst).Nodup)
    {x y : KeccakState} (he : (x, y) ∈ E) : forwardLookup E x = some y := by
  induction E with
  | nil => simp at he
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hx : a = x
    · subst hx
      rcases List.mem_cons.mp he with he | he
      · simp_all [forwardLookup]
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) he) h.1
    · simp only [forwardLookup, hx, ↓reduceIte]
      exact ih h.2 ((List.mem_cons.mp he).resolve_left fun h' ↦ hx (congrArg Prod.fst h').symm)

/-- **An output of edges with distinct outputs** has the input of its edge. -/
theorem inverseLookup_eq_some {E : PermutationEdges KeccakState} (h : (E.map Prod.snd).Nodup)
    {x y : KeccakState} (he : (x, y) ∈ E) : inverseLookup E y = some x := by
  induction E with
  | nil => simp at he
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hy : b = y
    · subst hy
      rcases List.mem_cons.mp he with he | he
      · simp_all [inverseLookup]
      · exact absurd (List.mem_map_of_mem (f := Prod.snd) he) h.1
    · simp only [inverseLookup, hy, ↓reduceIte]
      exact ih h.2 ((List.mem_cons.mp he).resolve_left fun h' ↦ hy (congrArg Prod.snd h').symm)

/-- **A live edge stays live.** -/
theorem mem_live_tableStep {t : Table KeccakState} (e : (op : EdgeOp KeccakState) × op.Answer)
    {f : KeccakState × KeccakState} (hf : f ∈ t.live) : f ∈ (tableStep t e).live := by
  obtain ⟨op, a⟩ := e
  have hcons : ∀ g, f ∈ Table.live (g :: t) := fun g ↦ by
    simp only [Table.live, List.filter_cons] at hf ⊢
    split <;> simp_all
  rcases op with n | (x | y) | x | ⟨x, y⟩ <;> simp only [tableStep]
  · exact hf
  · split
    · exact hf
    · exact hcons _
  · split
    · exact hf
    · exact hcons _
  · exact hcons _
  · split
    · exact hf
    · simp only [Table.live, Table.install, List.mem_map, List.mem_filter] at hf ⊢
      obtain ⟨g, ⟨hg, hgl⟩, rfl⟩ := hf
      refine ⟨if g.1 = (x, y) then (g.1, true) else g, ⟨⟨g, hg, rfl⟩, ?_⟩, ?_⟩ <;>
        split <;> simp_all

/-- **An installation that is not blocked makes its edge live.** -/
theorem mem_live_install {t : Table KeccakState} {x y : KeccakState}
    {e : (op : EdgeOp KeccakState) × op.Answer} (he : e.1 = .install x y)
    (hxy : (x, y) ∈ t.all) (hb : t.blocked x y = false) : (x, y) ∈ (tableStep t e).live := by
  obtain ⟨op, r⟩ := e
  dsimp only at he
  subst he
  rw [show tableStep t ⟨.install x y, r⟩ = t.install x y by simp [tableStep, hb]]
  simp only [Table.live, Table.install, List.mem_map, List.mem_filter]
  simp only [Table.all, List.mem_map] at hxy
  obtain ⟨g, hg, hgxy⟩ := hxy
  exact ⟨((x, y), true), ⟨⟨g, hg, by simp [hgxy]⟩, rfl⟩, rfl⟩

/-- **An edge that is not live is a tree call** of the log. -/
theorem mem_treeCalls_of_not_live {L : ZkLog} {f : KeccakState × KeccakState}
    (hf : f ∈ (logTable L).all) (hl : f ∉ (logTable L).live) : f ∈ treeCalls L := by
  induction L using List.reverseRecOn with
  | nil => simp [logTable, Table.all] at hf
  | append_singleton L e ih =>
    rw [logTable_append_singleton] at hf hl
    simp only [treeCalls, List.filterMap_append, List.mem_append] at ih ⊢
    obtain ⟨op, a⟩ := e
    rcases op with n | (x | y) | x | ⟨x, y⟩ <;> simp only [tableStep] at hf hl
    · exact .inl (ih hf hl)
    · cases hlk : forwardLookup (logTable L).live x <;> simp only [hlk] at hf hl
      · simp only [Table.all, Table.live, List.map_cons, List.mem_cons, List.filter_cons,
          ↓reduceIte] at hf hl
        refine .inl (ih ?_ fun h ↦ hl (.inr h))
        rcases hf with rfl | hf
        · exact absurd (.inl rfl) hl
        · exact hf
      · exact .inl (ih hf hl)
    · cases hlk : inverseLookup (logTable L).live y <;> simp only [hlk] at hf hl
      · simp only [Table.all, Table.live, List.map_cons, List.mem_cons, List.filter_cons,
          ↓reduceIte] at hf hl
        refine .inl (ih ?_ fun h ↦ hl (.inr h))
        rcases hf with rfl | hf
        · exact absurd (.inl rfl) hl
        · exact hf
      · exact .inl (ih hf hl)
    · simp only [Table.all, Table.live, List.map_cons, List.mem_cons, List.filter_cons,
        Bool.false_eq_true, ↓reduceIte] at hf hl
      rcases hf with rfl | hf
      · exact .inr (by simp)
      · exact .inl (ih hf hl)
    · cases hb : (logTable L).blocked x y <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
        at hf hl
      · rw [Table.all_install] at hf
        refine .inl (ih hf fun h ↦ hl ?_)
        simpa [tableStep, hb] using mem_live_tableStep ⟨.install x y, a⟩ h
      · exact .inl (ih hf hl)

/-- **The tree calls of a log are edges of its table**, oldest first. -/
theorem treeCalls_sublist (L : ZkLog) : (treeCalls L).Sublist (logTable L).all.reverse := by
  induction L using List.reverseRecOn with
  | nil => simp [treeCalls]
  | append_singleton L e ih =>
    rw [logTable_append_singleton]
    simp only [treeCalls, List.filterMap_append] at ih ⊢
    obtain ⟨op, a⟩ := e
    rcases op with n | (x | y) | x | ⟨x, y⟩ <;> simp only [tableStep, List.filterMap_cons,
      List.filterMap_nil, List.append_nil]
    · exact ih
    · split
      · exact ih
      · simpa [Table.all] using ih.trans (List.sublist_append_left _ [(x, a)])
    · split
      · exact ih
      · simpa [Table.all] using ih.trans (List.sublist_append_left _ [(a, y)])
    · simpa [Table.all] using ih.append_right [(x, a)]
    · split
      · exact ih
      · rwa [Table.all_install]

/-- **A step with no hit and no bad answer keeps the edges injective.** -/
theorem injective_tableStep {t : Table KeccakState} (ht : t.Injective)
    (e : (op : EdgeOp KeccakState) × op.Answer) (hhit : hitTest t e.1 = false)
    (hbad : ¬ BadStep t e) : (tableStep t e).Injective := by
  obtain ⟨op, a⟩ := e
  rcases op with n | (x | y) | x | ⟨x, y⟩ <;> simp only [tableStep]
  · exact ht
  · split
    · exact ht
    · rename_i hl
      have hall : forwardLookup t.all x = none := by simpa [hitTest, hl] using hhit
      have hy : a ∉ t.all.map Prod.snd := fun h ↦ hbad ⟨hl, h⟩
      exact ⟨List.nodup_cons.2 ⟨fwdLookup_eq_none_iff.mp hall, ht.1⟩,
        List.nodup_cons.2 ⟨hy, ht.2⟩⟩
  · split
    · exact ht
    · rename_i hl
      have hall : inverseLookup t.all y = none := by simpa [hitTest, hl] using hhit
      have hx : a ∉ t.all.map Prod.fst := fun h ↦ hbad ⟨hl, h⟩
      exact ⟨List.nodup_cons.2 ⟨hx, ht.1⟩,
        List.nodup_cons.2 ⟨invLookup_eq_none_iff.mp hall, ht.2⟩⟩
  · have hall : forwardLookup t.all x = none := by simpa [hitTest] using hhit
    have hy : a ∉ t.all.map Prod.snd := fun h ↦ hbad (.inl h)
    exact ⟨List.nodup_cons.2 ⟨fwdLookup_eq_none_iff.mp hall, ht.1⟩, List.nodup_cons.2 ⟨hy, ht.2⟩⟩
  · split
    · exact ht
    · simpa [Table.Injective, Table.all_install] using ht

/-! ## The positions of the tree calls -/

/-- The offset of tree `i` among trees of the shapes `S`. -/
def shapeOffset (S : List (ℕ × ℕ)) (i : ℕ) : ℕ := ((S.take i).map fun s ↦ 2 ^ s.1 * s.2).sum

/-- The shapes of trees, tree `i` with `2^height` leaves of `count` tree calls each. -/
def Shaped (T : Trees) (S : List (ℕ × ℕ)) : Prop :=
  List.Forall₂ (fun t s ↦ t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = s.2) T (S.take T.length)

/-- Tree `i` of shaped trees has `2^h` leaves of `c` tree calls each, `S[i]? = some (h, c)`. -/
theorem Shaped.getElem {T : Trees} {S : List (ℕ × ℕ)} (hT : Shaped T S) {i : ℕ}
    (hi : i < T.length) : ∃ h c, S[i]? = some (h, c) ∧ T[i].length = 2 ^ h ∧
      ∀ c' ∈ T[i], c'.length = c := by
  have hlen := hT.length_eq
  simp only [List.length_take] at hlen
  have hS : i < S.length := by omega
  obtain ⟨-, hall⟩ := List.forall₂_iff_get.mp hT
  have := hall i hi (by simp; omega)
  simp only [List.get_eq_getElem, List.getElem_take] at this
  exact ⟨S[i].1, S[i].2, by simp [hS], this⟩

/-- **The offset of a tree among shaped trees** is the sum of the tree calls before it. -/
theorem Shaped.offset {T : Trees} {S : List (ℕ × ℕ)} (hT : Shaped T S) :
    ∀ i ≤ T.length, (((T.map List.flatten).take i).map List.length).sum = shapeOffset S i := by
  induction T generalizing S with
  | nil => intro i hi; simp_all [shapeOffset]
  | cons t T ih =>
    intro i hi
    obtain ⟨s, S, rfl⟩ : ∃ s S', S = s :: S' := by
      cases S with
      | nil => simp [Shaped] at hT
      | cons s S' => exact ⟨s, S', rfl⟩
    simp only [Shaped, List.length_cons, List.take_succ_cons, List.forall₂_cons] at hT
    cases i with
    | zero => simp [shapeOffset]
    | succ i =>
      have := ih hT.2 i (by simpa using hi)
      simp only [shapeOffset, List.map_cons, List.take_succ_cons, List.sum_cons] at this ⊢
      rw [this, List.length_flatten]
      congr 1
      have h := List.sum_take_of_forall_length t s.2 t.length hT.1.2
      rw [List.take_of_length_le le_rfl, min_self, hT.1.1] at h
      exact h

/-- **Tree call `b` of leaf `v` of tree `i`** of shaped trees is at its offset among their tree
calls. -/
theorem Shaped.getElem?_flatten {T : Trees} {S : List (ℕ × ℕ)} (hT : Shaped T S) {i v b h c : ℕ}
    (hi : i < T.length) (hS : S[i]? = some (h, c)) (hv : v < 2 ^ h) (hb : b < c) :
    ∃ (hv' : v < T[i].length) (hb' : b < T[i][v].length),
      ((T.map List.flatten).flatten)[shapeOffset S i + v * c + b]? = some T[i][v][b] := by
  obtain ⟨h', c', hS', hlen, hleaf⟩ := hT.getElem hi
  obtain ⟨rfl, rfl⟩ : h' = h ∧ c' = c := by simpa [hS] using hS'.symm
  have hv' : v < T[i].length := hlen ▸ hv
  have hb' : b < T[i][v].length := (hleaf _ (List.getElem_mem _)) ▸ hb
  refine ⟨hv', hb', ?_⟩
  have hinner := List.getElem?_flatten_offset T[i] v b hv' hb'
  rw [List.sum_take_of_forall_length _ c' v hleaf, min_eq_left hv'.le] at hinner
  have houter := List.getElem?_flatten_offset (T.map List.flatten) i (v * c' + b)
    (by simpa using hi) (by simpa using (List.getElem?_eq_some_iff.mp hinner).1)
  rw [hT.offset i hi.le] at houter
  rw [add_assoc, houter]
  simpa using (List.getElem?_eq_some_iff.mp hinner).2

/-- **The owner of a tree call** of shaped trees. Each index is the offset of a tree call `b` of a
leaf `v` of a tree `i`. -/
theorem Shaped.exists_index {T : Trees} {S : List (ℕ × ℕ)} (hT : Shaped T S) {m : ℕ}
    (hm : m < ((T.map List.flatten).flatten).length) :
    ∃ i v b h c, i < T.length ∧ S[i]? = some (h, c) ∧ v < 2 ^ h ∧ b < c ∧
      m = shapeOffset S i + v * c + b := by
  obtain ⟨i, r, hi, hr, rfl⟩ := List.exists_flatten_offset _ m hm
  have hi' : i < T.length := by simpa using hi
  obtain ⟨h, c, hS, hlen, hleaf⟩ := hT.getElem hi'
  have hrl : r < 2 ^ h * c := by
    have := List.sum_take_of_forall_length T[i] c T[i].length hleaf
    rw [List.take_of_length_le le_rfl, min_self, hlen] at this
    simpa [List.length_flatten, this] using hr
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hrl
  refine ⟨i, r / c, r % c, h, c, hi', hS, (Nat.div_lt_iff_lt_mul hc).mpr hrl, Nat.mod_lt _ hc, ?_⟩
  rw [hT.offset i hi'.le, add_assoc, Nat.div_add_mod']

private theorem shapeOffset_succ {S : List (ℕ × ℕ)} {i h c : ℕ} (hS : S[i]? = some (h, c)) :
    shapeOffset S (i + 1) = shapeOffset S i + 2 ^ h * c := by
  simp [shapeOffset, List.take_add_one, hS]

private theorem shapeOffset_mono (S : List (ℕ × ℕ)) {i j : ℕ} (hij : i ≤ j) :
    shapeOffset S i ≤ shapeOffset S j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    refine ih.trans ?_
    simp only [shapeOffset, List.take_add_one, List.map_append, List.sum_append]
    omega

/-- The index of a tree call lies within its tree. -/
private theorem index_lt_shapeOffset_succ {S : List (ℕ × ℕ)} {i v b h c : ℕ}
    (hS : S[i]? = some (h, c)) (hv : v < 2 ^ h) (hb : b < c) :
    shapeOffset S i + v * c + b < shapeOffset S (i + 1) := by
  rw [shapeOffset_succ hS]
  have : (v + 1) * c ≤ 2 ^ h * c := Nat.mul_le_mul_right _ hv
  rw [add_mul, one_mul] at this
  omega

/-- **Distinct tree calls have distinct indices.** -/
theorem index_inj {S : List (ℕ × ℕ)} {i v b h c i' v' b' h' c' : ℕ}
    (hS : S[i]? = some (h, c)) (hv : v < 2 ^ h) (hb : b < c)
    (hS' : S[i']? = some (h', c')) (hv' : v' < 2 ^ h') (hb' : b' < c')
    (heq : shapeOffset S i + v * c + b = shapeOffset S i' + v' * c' + b') :
    i = i' ∧ v = v' ∧ b = b' := by
  have hlt := index_lt_shapeOffset_succ hS hv hb
  have hlt' := index_lt_shapeOffset_succ hS' hv' hb'
  have hii : i = i' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h₁ | h₁
    · have := shapeOffset_mono S (show i + 1 ≤ i' by omega); omega
    · have := shapeOffset_mono S (show i' + 1 ≤ i by omega); omega
  subst hii
  obtain ⟨rfl, rfl⟩ : h = h' ∧ c = c' := by simpa [hS] using hS'
  have hc : 0 < c := by omega
  have hvb : v * c + b = v' * c + b' := by omega
  have hvv : v = v' := by
    have := congrArg (· / c) hvb
    rwa [Nat.mul_comm v, Nat.mul_comm v', Nat.mul_add_div hc, Nat.mul_add_div hc,
      Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb', add_zero, add_zero] at this
  subst hvv
  exact ⟨rfl, rfl, by omega⟩

/-- **A tree call of the trees** read by its owner. -/
theorem treeCallAt_eq {α : Type} {shape : Shape} (calls : List α) {i v b h c : ℕ}
    (hS : (treeShapes shape)[i]? = some (h, c)) (hv : v < 2 ^ h) (hb : b < c) :
    treeCallAt shape calls i v b = calls[shapeOffset (treeShapes shape) i + v * c + b]? := by
  simp [treeCallAt, hS, hv, hb, treeCallIndex, shapeOffset]

/-- **The owner of a tree call that exists** is in the trees. -/
theorem exists_of_treeCallAt {α : Type} {shape : Shape} {calls : List α} {i v b : ℕ} {e : α}
    (he : treeCallAt shape calls i v b = some e) : ∃ h c, (treeShapes shape)[i]? = some (h, c) ∧
      v < 2 ^ h ∧ b < c ∧ calls[shapeOffset (treeShapes shape) i + v * c + b]? = some e := by
  unfold treeCallAt at he
  split at he
  · rename_i h c hS
    split_ifs at he with hvb
    exact ⟨h, c, hS, hvb.1, hvb.2, by simpa [treeCallIndex, shapeOffset, hS] using he⟩
  · simp at he

/-! ## The segments of a log -/

private theorem treeCalls_of_plainEntry {e : (op : EdgeOp KeccakState) × op.Answer}
    (he : PlainEntry e) :
    treeCalls [e] = [] := by
  obtain ⟨op, a⟩ := e
  cases op <;> simp_all [PlainEntry, treeCalls]

private theorem treeCalls_of_installs {l : ZkLog} {c : List (KeccakState × KeccakState)}
    (hl : l.map Sigma.fst = c.map fun e ↦ .install e.1 e.2) : treeCalls l = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun e he ↦ ?_
  have hm : e.1 ∈ _ := hl ▸ List.mem_map_of_mem (f := Sigma.fst) he
  obtain ⟨d, -, hd⟩ := List.mem_map.mp hm
  obtain ⟨op, x⟩ := e
  dsimp only at hd
  subst hd
  rfl

/-- **The tree calls of a tree** lie in a block of the log, after the tree calls of the trees
before it. -/
theorem Segments.split {a b : Trees} {l : ZkLog} (hl : Segments a l b) (Lpre : ZkLog)
    (hpre : treeCalls Lpre = (a.map List.flatten).flatten) {i : ℕ} (hai : a.length ≤ i)
    (hib : i < b.length) : ∃ P Q, l = P ++ b[i].flatten.map reserveEntry ++ Q ∧
      treeCalls (Lpre ++ P) = ((b.take i).map List.flatten).flatten := by
  induction hl generalizing Lpre with
  | nil => omega
  | @plain a b e rest he _ ih =>
    obtain ⟨P, Q, rfl, hP⟩ := ih (Lpre ++ [e]) (by rw [treeCalls_append,
      treeCalls_of_plainEntry he, List.append_nil, hpre]) hai hib
    exact ⟨e :: P, Q, by simp, by simpa using hP⟩
  | @tree a b rest t ht hrest ih =>
    obtain ⟨T, rfl, -⟩ := hrest.treeCalls_eq
    by_cases hia : i = a.length
    · subst hia
      refine ⟨[], rest, by simp, ?_⟩
      simpa [List.take_append_of_le_length] using hpre
    · obtain ⟨P, Q, rfl, hP⟩ := ih (Lpre ++ t.flatten.map reserveEntry)
        (by rw [treeCalls_append, treeCalls_map_reserveEntry, hpre]; simp)
        (by simp; omega) hib
      exact ⟨t.flatten.map reserveEntry ++ P, Q, by simp, by simpa using hP⟩
  | install l₀ _ _ hl₀ _ ih =>
    obtain ⟨P, Q, rfl, hP⟩ := ih (Lpre ++ l₀) (by rw [treeCalls_append,
      treeCalls_of_installs hl₀, List.append_nil, hpre]) hai hib
    exact ⟨l₀ ++ P, Q, by simp, by simpa using hP⟩

/-- **An installation lies in a block of installations of a whole leaf** of a tree committed
before the block. The entries `s` to `s + len` are installations, one of each tree call of the
leaf `c`, and the tree calls before the block are those of the first `j` trees. -/
theorem Segments.installBlock {a b : Trees} {l : ZkLog} (hl : Segments a l b) (Lpre : ZkLog)
    (hpre : treeCalls Lpre = (a.map List.flatten).flatten) {q : ℕ} (hq : q < l.length)
    {x y : KeccakState} (hql : l[q].1 = .install x y) :
    ∃ s len j c, s ≤ q ∧ q < s + len ∧ s + len ≤ l.length ∧
      (∀ r (hr : r < l.length), s ≤ r → r < s + len → ∃ x' y', l[r].1 = .install x' y') ∧
      j ≤ b.length ∧ treeCalls (Lpre ++ l.take s) = ((b.take j).map List.flatten).flatten ∧
      (∃ t ∈ b.take j, c ∈ t) ∧ (x, y) ∈ c ∧
      ∀ e ∈ c, ∃ r, ∃ hr : r < l.length, s ≤ r ∧ r < s + len ∧ l[r].1 = .install e.1 e.2 := by
  induction hl generalizing Lpre q with
  | nil => simp at hq
  | @plain a b e rest he hrest ih =>
    cases q with
    | zero =>
      obtain ⟨op, z⟩ := e
      simp only [List.getElem_cons_zero] at hql
      subst hql
      exact he.elim
    | succ q =>
      obtain ⟨s, len, j, c, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := ih (Lpre ++ [e])
        (by rw [treeCalls_append, treeCalls_of_plainEntry he, List.append_nil, hpre])
        (by simpa using hq) (by simpa using hql)
      refine ⟨s + 1, len, j, c, by omega, by omega, by simp; omega, fun r hr hs hr' ↦ ?_, h₅,
        by simpa using h₆, h₇, h₈, fun e he ↦ ?_⟩
      · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simpa using h₄ r (by simpa using hr) (by omega) (by omega)
      · obtain ⟨r, hr, hs, hr', hre⟩ := h₉ e he
        exact ⟨r + 1, by simpa using hr, by omega, by omega, by simpa using hre⟩
  | @tree a b rest t ht hrest ih =>
    generalize hblk : t.flatten.map reserveEntry = blk at hq hql
    have hlen : blk.length ≤ q := by
      by_contra hlt
      rw [List.getElem_append_left (by omega)] at hql
      subst hblk
      rw [List.getElem_map] at hql
      simp [reserveEntry] at hql
    rw [List.length_append] at hq
    obtain ⟨s, len, j, c, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := ih (Lpre ++ blk)
      (by rw [treeCalls_append, ← hblk, treeCalls_map_reserveEntry, hpre]; simp)
      (q := q - blk.length) (by omega) (by rwa [List.getElem_append_right hlen] at hql)
    refine ⟨blk.length + s, len, j, c, by omega, by omega, by rw [List.length_append]; omega,
      fun r hr hs hr' ↦ ?_, h₅, ?_, h₇, h₈, fun e he ↦ ?_⟩
    · rw [List.getElem_append_right (by omega)]
      exact h₄ _ _ (by omega) (by omega)
    · rw [List.take_append, List.take_of_length_le (by omega),
        show blk.length + s - blk.length = s by omega, ← List.append_assoc]
      exact h₆
    · obtain ⟨r, hr, hs, hr', hre⟩ := h₉ e he
      exact ⟨blk.length + r, by rw [List.length_append]; omega, by omega, by omega, by
        rw [List.getElem_append_right (by omega)]; simpa using hre⟩
  | @install a b rest t c₀ l₀ ht hc hl₀ hrest ih =>
    have hlen₀ : l₀.length = c₀.length := by simpa using congrArg List.length hl₀
    by_cases hq₀ : q < l₀.length
    · obtain ⟨T, rfl, -⟩ := hrest.treeCalls_eq
      have hget : ∀ r (hr : r < l₀.length),
          l₀[r].1 = .install (c₀[r]'(hlen₀ ▸ hr)).1 (c₀[r]'(hlen₀ ▸ hr)).2 := fun r hr ↦ by
        have := congrArg (·[r]?) hl₀
        simpa [hr, hlen₀ ▸ hr] using this
      refine ⟨0, l₀.length, a.length, c₀, by omega, by omega, by simp, fun r hr _ hr' ↦ ?_,
        by simp, by simpa using hpre, ⟨t, by simpa using ht, hc⟩, ?_, fun e he ↦ ?_⟩
      · rw [List.getElem_append_left (by omega)]
        exact ⟨_, _, hget r (by omega)⟩
      · rw [List.getElem_append_left hq₀, hget q hq₀] at hql
        simp only [EdgeOp.install.injEq] at hql
        rw [← hql.1, ← hql.2]
        exact List.getElem_mem _
      · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
        exact ⟨r, by simp; omega, by omega, by omega, by
          rw [List.getElem_append_left (by omega)]; exact hget r (by omega)⟩
    · have hle : l₀.length ≤ q := by omega
      obtain ⟨s, len, j, c, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := ih (Lpre ++ l₀)
          (by rw [treeCalls_append, treeCalls_of_installs hl₀, List.append_nil, hpre])
          (q := q - l₀.length) (by rw [List.length_append] at hq; omega)
          (by rwa [List.getElem_append_right hle] at hql)
      refine ⟨l₀.length + s, len, j, c, by omega, by omega, by rw [List.length_append]; omega,
        fun r hr hs hr' ↦ ?_, h₅, ?_, h₇, h₈, fun e he ↦ ?_⟩
      · rw [List.getElem_append_right (by omega)]
        exact h₄ _ _ (by omega) (by omega)
      · rw [List.take_append, List.take_of_length_le (by omega),
          show l₀.length + s - l₀.length = s by omega, ← List.append_assoc]
        exact h₆
      · obtain ⟨r, hr, hs, hr', hre⟩ := h₉ e he
        exact ⟨l₀.length + r, by rw [List.length_append]; omega, by omega, by omega, by
          rw [List.getElem_append_right (by omega)]; simpa using hre⟩

/-! ## The facts of a log -/

/-- **The capacities of the calls of `absorbWith`.** The first input has the capacity of the
state, each later input the capacity of the answer before it. -/
theorem absorbCalls_capacity : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8) (ys : List KeccakState),
    (∀ (h0 : 0 < (absorbCalls n s d ys).length) j (hj : j < 25), 17 ≤ j →
      ((absorbCalls n s d ys)[0].1)[j] = s[j]) ∧
    ∀ b (hb : b + 1 < (absorbCalls n s d ys).length) j (hj : j < 25), 17 ≤ j →
      ((absorbCalls n s d ys)[b + 1].1)[j] = ((absorbCalls n s d ys)[b].2)[j]
  | _, _, _, [] => by cases ‹ℕ› <;> simp [absorbCalls]
  | 0, s, d, y :: _ => by
    refine ⟨fun _ j hj h17 ↦ ?_, fun b hb ↦ by simp [absorbCalls] at hb⟩
    simpa [absorbCalls] using getElem_blockFeed_of_le s _ hj h17
  | n + 1, s, d, y :: ys => by
    obtain ⟨ih₁, ih₂⟩ := absorbCalls_capacity n y (d.drop rate) ys
    refine ⟨fun _ j hj h17 ↦ ?_, fun b hb j hj h17 ↦ ?_⟩
    · simpa [absorbCalls] using getElem_blockFeed_of_le s _ hj h17
    · cases b with
      | zero => simpa [absorbCalls] using ih₁ (by simpa [absorbCalls] using hb) j hj h17
      | succ b => simpa [absorbCalls] using ih₂ b (by simpa [absorbCalls] using hb) j hj h17

/-- **The capacities of the tree calls of a leaf.** The first input has capacity zero, each later
input the capacity of the answer before it. -/
theorem IsLeafCalls.capacity {c : List (KeccakState × KeccakState)} (hc : IsLeafCalls c) :
    (∀ (h0 : 0 < c.length) j (hj : j < 25), 17 ≤ j →
      (c[0].1)[j] = (Vector.replicate 25 0 : KeccakState)[j]) ∧
    ∀ b (hb : b + 1 < c.length) j (hj : j < 25), 17 ≤ j → (c[b + 1].1)[j] = (c[b].2)[j] := by
  obtain ⟨data, ys, -, rfl⟩ := hc
  obtain ⟨h₁, h₂⟩ := absorbCalls_capacity (data.length / rate) (Vector.replicate 25 0) data ys
  exact ⟨h₁, h₂⟩

/-- **The record up to a public entry** is the record of the visible prefix that ends with it. -/
theorem publicRecord_take_succ {log : ZkLog} {p : ℕ} (hp : p < log.length)
    {pe : PublicEntry} (hpe : publicEntry log[p] = some pe) :
    publicRecord (visiblePrefix log ((publicRecord (log.take p)).length + 1)) =
        publicRecord (log.take (p + 1)) ∧
      publicRecord (log.take (p + 1)) = publicRecord (log.take p) ++ [pe] := by
  have hsplit : publicRecord (log.take (p + 1)) = publicRecord (log.take p) ++ [pe] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, publicRecord,
      List.filterMap_append, ← publicRecord]
    simp [hpe]
  refine ⟨?_, hsplit⟩
  have hfull : publicRecord log =
      publicRecord (log.take (p + 1)) ++ publicRecord (log.drop (p + 1)) := by
    conv_lhs => rw [← List.take_append_drop (p + 1) log]
    exact List.filterMap_append
  rw [publicRecord_visiblePrefix, hfull, List.take_left' (by rw [hsplit]; simp)]

/-- **The tree calls of a prefix** are a prefix of the tree calls. -/
theorem treeCalls_take_prefix (log : ZkLog) (p : ℕ) : treeCalls (log.take p) <+: treeCalls log := by
  rw [← List.take_append_drop p log, treeCalls_append, List.take_append_drop]
  exact List.prefix_append _ _

private theorem treeCalls_take_succ {log : ZkLog} {p : ℕ} (hp : p < log.length) :
    treeCalls (log.take (p + 1)) = treeCalls (log.take p) ++ treeCalls [log[p]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, treeCalls_append]

/-- **A tree call counts in every later prefix.** -/
theorem length_treeCalls_take_lt {log : ZkLog} {p p' : ℕ} (hp : p < log.length) (hpp : p < p')
    {x y : KeccakState} (hlp : log[p] = ⟨.reserve x, y⟩) :
    (treeCalls (log.take p)).length < (treeCalls (log.take p')).length := by
  have h1 := treeCalls_take_succ hp
  rw [hlp] at h1
  have h2 := (treeCalls_take_prefix (log.take p') (p + 1)).length_le
  rw [List.take_take, min_eq_left (by omega), h1, List.length_append] at h2
  have : (treeCalls [⟨.reserve x, y⟩]).length = 1 := rfl
  omega

/-- **The table of a log with tree calls appended.** -/
theorem logTable_append_reserves (L : ZkLog) (es : List (KeccakState × KeccakState)) :
    (logTable (L ++ es.map reserveEntry)).all = es.reverse ++ (logTable L).all := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [List.map_append, ← List.append_assoc, List.map_singleton, logTable_append_singleton]
    simp only [tableStep, reserveEntry, Table.all, List.map_cons] at ih ⊢
    rw [ih]
    simp

/-- **The log before the birth** of a tree whose tree calls come after `P`. -/
theorem beforeReserve_birthLog (P R : ZkLog) (e : KeccakState × KeccakState) :
    beforeReserve (treeCalls P).length (birthLog (P ++ reserveEntry e :: R)) = birthLog P := by
  induction P with
  | nil => simp [birthLog, reserveEntry, beforeReserve, treeCalls]
  | cons e' P ih =>
    obtain ⟨op, a⟩ := e'
    cases op <;> simp_all [birthLog, beforeReserve, treeCalls, List.filter_cons]

/-- **A live edge stays live** in every later prefix. -/
theorem mem_live_take {log : ZkLog} {q p : ℕ} (hqp : q ≤ p) (hp : p ≤ log.length)
    {f : KeccakState × KeccakState} (hf : f ∈ (logTable (log.take q)).live) :
    f ∈ (logTable (log.take p)).live := by
  induction p, hqp using Nat.le_induction with
  | base => exact hf
  | succ p _ ih =>
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      logTable_append_singleton]
    exact mem_live_tableStep _ (ih (by omega))

/-- **The tables up to the first hit** have injective edges when no answer is bad. -/
theorem injective_take {log : ZkLog} {p : ℕ} (hp : p ≤ log.length) (hbad : ¬ BadFrom 0 log)
    (hfirst : ∀ q (hq : q < p), hitTest (logTable (log.take q)) (log[q]'(by omega)).1 = false) :
    ∀ q ≤ p, (logTable (log.take q)).Injective := by
  intro q hq
  induction q with
  | zero => simp [logTable, Table.Injective, Table.all]
  | succ q ih =>
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      logTable_append_singleton]
    exact injective_tableStep (ih (by omega)) _ (hfirst q (by omega))
      fun h ↦ hbad ⟨q, Nat.zero_le _, by omega, h⟩

/-! ## The cover of the first hit -/

private theorem fst_eq_install_of_publicEntry {e : (op : EdgeOp KeccakState) × op.Answer}
    {x y : KeccakState} (h : publicEntry e = some (.install x y)) : e.1 = .install x y := by
  obtain ⟨op, a⟩ := e
  cases op <;> simp_all [publicEntry]

private theorem treeCalls_singleton_of_call {e : (op : EdgeOp KeccakState) × op.Answer}
    {qq : PermutationQuery KeccakState} (he : e.1 = .call qq) : treeCalls [e] = [] := by
  obtain ⟨op, a⟩ := e
  dsimp only at he
  subst he
  rfl

/-- **The tree calls of a prefix up to the first `j` trees** have the offset of tree `j`. -/
theorem Shaped.length_flatten_take {T : Trees} {S : List (ℕ × ℕ)} (hT : Shaped T S) {j : ℕ}
    (hj : j ≤ T.length) : (((T.take j).map List.flatten).flatten).length = shapeOffset S j := by
  rw [← hT.offset j hj, List.length_flatten, List.map_take]

/-- **A leaf with an edge that is not live is hidden** at a call before the first hit. An
installation of a label of the leaf would come in a block of all its tree calls, which would make
the edge live. -/
theorem leafHidden_of_not_live {shape : Shape} {log : ZkLog} {T : Trees} (hseg : Segments [] log T)
    (hT : Shaped T (treeShapes shape)) (htc : treeCalls log = (T.map List.flatten).flatten)
    {p : ℕ} (hp : p < log.length) (hinj : ∀ q ≤ p, (logTable (log.take q)).Injective)
    (hcall : ∃ qq, log[p].1 = .call qq) {i v bb h c : ℕ} (hi : i < T.length)
    (hS : (treeShapes shape)[i]? = some (h, c)) (hv : v < 2 ^ h) (hbb : bb < c)
    (hlive : ∀ (hv' : v < T[i].length) (hb' : bb < T[i][v].length),
      T[i][v][bb] ∉ (logTable (log.take p)).live) :
    LeafHidden shape (publicRecord (log.take (p + 1))) i v := by
  set S := treeShapes shape
  set tc' := treeCalls (log.take p)
  have hpre : tc' <+: (T.map List.flatten).flatten := htc ▸ treeCalls_take_prefix log p
  have hnodup : (tc'.map Prod.snd).Nodup :=
    (((treeCalls_sublist _).map Prod.snd).nodup (by
      rw [List.map_reverse]; exact List.nodup_reverse.mpr (hinj p le_rfl).2))
  have hcalls1 : treeCalls (log.take (p + 1)) = tc' := by
    obtain ⟨qq, hqq⟩ := hcall
    rw [treeCalls_take_succ hp, treeCalls_singleton_of_call hqq, List.append_nil]
  intro b' y' hb' x'' hinst
  rw [recordLabels_publicRecord, hcalls1] at hb'
  obtain ⟨h₂, c₂, hS₂, hv₂, hb₂, hidx₂⟩ := exists_of_treeCallAt hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hS.symm.trans hS₂))
  rw [List.getElem?_map] at hidx₂
  obtain ⟨e₂, he₂, rfl⟩ := Option.map_eq_some_iff.mp hidx₂
  -- the installation entry
  obtain ⟨pe, hpe, hpe'⟩ := List.mem_filterMap.mp hinst
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hpe
  have hq' : q < p + 1 := by simpa using hq.trans_le (List.length_take_le _ _)
  rw [List.getElem_take] at hpe'
  have hqinst : log[q].1 = .install x'' e₂.2 := fst_eq_install_of_publicEntry hpe'
  have hqp : q < p := by
    refine lt_of_le_of_ne (by omega) fun hqp ↦ ?_
    subst hqp
    obtain ⟨qq, hqq⟩ := hcall
    rw [hqq] at hqinst
    cases hqinst
  obtain ⟨s, len, j, c₀, hsq, hqs, hslen, hblock, hj, hpref, ⟨t₀, ht₀, hc₀⟩, hxc₀, hall⟩ :=
    hseg.installBlock [] rfl (by omega) hqinst
  rw [List.nil_append] at hpref
  have hsp : s + len ≤ p := by
    by_contra hlt
    obtain ⟨x', y'', hx'⟩ := hblock p hp (by omega) (by omega)
    obtain ⟨qq, hqq⟩ := hcall
    rw [hqq] at hx'
    cases hx'
  -- the leaf of the block
  obtain ⟨i₀, hi₀, hti₀⟩ := List.getElem_of_mem ht₀
  obtain ⟨v₀, hv₀, hcv₀⟩ := List.getElem_of_mem hc₀
  obtain ⟨b₀, hb₀, hcb₀⟩ := List.getElem_of_mem hxc₀
  rw [List.length_take] at hi₀
  have hi₀T : i₀ < T.length := by omega
  obtain ⟨h₀, c₀', hS₀, hlen₀, hleaf₀⟩ := hT.getElem hi₀T
  have ht₀eq : t₀ = T[i₀] := by rw [← hti₀, List.getElem_take]
  subst ht₀eq hcv₀
  have hv₀' : v₀ < 2 ^ h₀ := hlen₀ ▸ hv₀
  have hb₀' : b₀ < c₀' := (hleaf₀ _ (List.getElem_mem _)) ▸ hb₀
  obtain ⟨_, _, hget₀⟩ := hT.getElem?_flatten hi₀T hS₀ hv₀' hb₀'
  have hidx₀ : shapeOffset S i₀ + v₀ * c₀' + b₀ < tc'.length := by
    have h1 := index_lt_shapeOffset_succ hS₀ hv₀' hb₀'
    have h2 := shapeOffset_mono S (show i₀ + 1 ≤ j by omega)
    have h3 : (treeCalls (log.take s)).length ≤ tc'.length := by
      have := (treeCalls_take_prefix (log.take p) s).length_le
      rwa [List.take_take, min_eq_left (by omega)] at this
    rw [hpref, hT.length_flatten_take hj] at h3
    omega
  have hidx₂' : shapeOffset S i + v * c + b' < tc'.length := (List.getElem?_eq_some_iff.mp he₂).1
  have hpos : shapeOffset S i₀ + v₀ * c₀' + b₀ = shapeOffset S i + v * c + b' := by
    have key : (tc'.map Prod.snd)[shapeOffset S i₀ + v₀ * c₀' + b₀]'(by simpa using hidx₀) =
        (tc'.map Prod.snd)[shapeOffset S i + v * c + b']'(by simpa using hidx₂') := by
      simp only [List.getElem_map]
      rw [(hpre.getElem hidx₀).trans (List.getElem?_eq_some_iff.mp hget₀).2, hcb₀,
        (List.getElem?_eq_some_iff.mp he₂).2]
    exact hnodup.getElem_inj_iff.mp key
  obtain ⟨rfl, rfl, -⟩ := index_inj hS hv hb₂ hS₀ hv₀' hb₀' hpos.symm
  have hcc : c₀' = c := (Prod.mk.inj (Option.some.inj (hS₀.symm.trans hS))).2
  -- the edge of `bb` is installed in the block, hence live
  obtain ⟨_, _, hgetbb⟩ := hT.getElem?_flatten hi hS hv hbb
  have hbbl : bb < T[i][v].length := by rw [hleaf₀ _ (List.getElem_mem _), hcc]; exact hbb
  obtain ⟨r, hr, hsr, hrs, hrinst⟩ := hall _ (List.getElem_mem hbbl)
  have hidxbb : shapeOffset S i + v * c + bb < (treeCalls (log.take r)).length := by
    have h1 := index_lt_shapeOffset_succ hS hv hbb
    have h2 := shapeOffset_mono S (show i + 1 ≤ j by omega)
    have h3 : (treeCalls (log.take s)).length ≤ (treeCalls (log.take r)).length := by
      have := (treeCalls_take_prefix (log.take r) s).length_le
      rwa [List.take_take, min_eq_left (by omega)] at this
    rw [hpref, hT.length_flatten_take hj] at h3
    omega
  have hmem : T[i][v][bb] ∈ (logTable (log.take r)).all := by
    have hpre' : treeCalls (log.take r) <+: (T.map List.flatten).flatten :=
      htc ▸ treeCalls_take_prefix log r
    have := List.getElem_mem hidxbb
    rw [(hpre'.getElem hidxbb).trans (List.getElem?_eq_some_iff.mp hgetbb).2] at this
    exact List.mem_reverse.mp ((treeCalls_sublist _).subset this)
  have hlive' : T[i][v][bb] ∈ (logTable (log.take (r + 1))).live := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
      logTable_append_singleton]
    exact mem_live_install hrinst hmem (Table.blocked_eq_false (hinj r (by omega)) _ _)
  exact hlive hv₀ hbbl (mem_live_take (by omega) hp.le hlive')

private theorem Table.live_sublist_all (t : Table KeccakState) : t.live.Sublist t.all :=
  List.filter_sublist.map _

private theorem logCost_append (l₁ l₂ : ZkLog) : logCost (l₁ ++ l₂) = logCost l₁ + logCost l₂ := by
  simp [logCost]

/-- **A forward call at a block of a hidden leaf** (classes 1 and 2). Entry `k` of the log without
coins is a forward call at the input of call `b` of leaf `v` of tree `i`, and the record up to it
leaves the leaf hidden. -/
def ForwardHit (shape : Shape) (log : ZkLog) (i v b k : ℕ) : Prop :=
  ∃ x a, (publicRecord (visiblePrefix log (k + 1)))[k]? = some (.call (.forward x) a) ∧
    blockInput shape log i v b = some x ∧
      LeafHidden shape (publicRecord (visiblePrefix log (k + 1))) i v

/-- **An inverse call at a label of a hidden leaf** (class 3). -/
def InverseHit (shape : Shape) (log : ZkLog) (i v b k : ℕ) : Prop :=
  ∃ y a, (publicRecord (visiblePrefix log (k + 1)))[k]? = some (.call (.inverse y) a) ∧
    blockOutput shape log i v b = some y ∧
      LeafHidden shape (publicRecord (visiblePrefix log (k + 1))) i v

/-- **A first block at the input of edge `m` of the table before the birth** of the tree
(class 4a). -/
def BirthHit (shape : Shape) (log : ZkLog) (i v m : ℕ) : Prop :=
  ∃ e, (logTable (beforeTree shape i log)).all[m]? = some e ∧ firstBlock shape log i v = some e.1

/-- **Two leaves of a tree with one first block** (class 4b). -/
def PairHit (shape : Shape) (log : ZkLog) (i v w : ℕ) : Prop :=
  v ≠ w ∧ (firstBlock shape log i v).isSome ∧ firstBlock shape log i v = firstBlock shape log i w

/-- **The cover of the first hit.** In a log with the segments of shaped trees and no bad answer,
the first hit is a forward call at a block of a hidden leaf, an inverse call at a label of a hidden
leaf, a tree call at a first block equal to an input older than the birth of its tree, or two
leaves of a tree with one first block. -/
theorem hit_cover {shape : Shape} {log : ZkLog} {T : Trees} (hseg : Segments [] log T)
    (hT : Shaped T (treeShapes shape)) (hhit : HitIn log) (hbad : ¬ BadFrom 0 log) :
    (∃ i v b k, ForwardHit shape log i v b k) ∨ (∃ i v b k, InverseHit shape log i v b k) ∨
      (∃ i v m, m < logCost log ∧ BirthHit shape log i v m) ∨ ∃ i v w, PairHit shape log i v w := by
  classical
  obtain ⟨T', hT', htc, hleaf⟩ := hseg.treeCalls_eq
  rw [List.nil_append] at hT'
  subst hT'
  set S := treeShapes shape with hSdef
  have hex : ∃ p, ∃ hp : p < log.length, hitTest (logTable (log.take p)) log[p].1 = true := hhit
  set p := Nat.find hex with hpdef
  obtain ⟨hp, hpt⟩ : ∃ hp : p < log.length, hitTest (logTable (log.take p)) log[p].1 = true :=
    Nat.find_spec hex
  have hfirst : ∀ q (hq : q < p), hitTest (logTable (log.take q)) (log[q]'(by omega)).1 = false :=
    fun q hq ↦ by
      have := Nat.find_min hex hq
      simp only [not_exists, Bool.not_eq_true] at this
      exact this _
  have hinj := injective_take hp.le hbad hfirst
  have ht := hinj p le_rfl
  have hpre : treeCalls (log.take p) <+: (T.map List.flatten).flatten :=
    htc ▸ treeCalls_take_prefix log p
  have hlivenodup : ((logTable (log.take p)).live.map Prod.fst).Nodup :=
    ((Table.live_sublist_all _).map _).nodup ht.1
  have hlivenodup' : ((logTable (log.take p)).live.map Prod.snd).Nodup :=
    ((Table.live_sublist_all _).map _).nodup ht.2
  -- an edge that is not live is a tree call with an owner
  have howner : ∀ e ∈ (logTable (log.take p)).all, e ∉ (logTable (log.take p)).live →
      ∃ i v bb h c, ∃ hi : i < T.length, S[i]? = some (h, c) ∧ v < 2 ^ h ∧ bb < c ∧
        ∃ (hv' : v < T[i].length) (hb' : bb < T[i][v].length), T[i][v][bb] = e ∧
          treeCallAt shape (treeCalls log) i v bb = some e := by
    intro e he hl
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (mem_treeCalls_of_not_live he hl)
    obtain ⟨i, v, bb, h, c, hi, hS, hv, hbb, hmi⟩ :=
      hT.exists_index (lt_of_lt_of_le hm hpre.length_le)
    obtain ⟨hv', hb', hget⟩ := hT.getElem?_flatten hi hS hv hbb
    have heq : T[i][v][bb] = (treeCalls (log.take p))[m] := by
      rw [hpre.getElem hm]
      simp only [hmi]
      exact ((List.getElem?_eq_some_iff.mp hget).2).symm
    refine ⟨i, v, bb, h, c, hi, hS, hv, hbb, hv', hb', heq, ?_⟩
    rw [treeCallAt_eq _ hS hv hbb, htc, hget, heq]
  have hcallHidden : ∀ qq, log[p].1 = .call qq → ∀ i v bb h c, ∀ hi : i < T.length,
      S[i]? = some (h, c) → v < 2 ^ h → bb < c →
      (∀ (hv' : v < T[i].length) (hb' : bb < T[i][v].length),
        T[i][v][bb] ∉ (logTable (log.take p)).live) →
      LeafHidden shape (publicRecord (log.take (p + 1))) i v :=
    fun qq hqq i v bb h c hi hS hv hbb hl ↦
      leafHidden_of_not_live hseg hT htc hp hinj ⟨qq, hqq⟩ hi hS hv hbb hl
  rcases hlp : log[p] with ⟨op, ans⟩
  rw [hlp] at hpt
  rcases op with n' | (x | y) | x | ⟨x, y⟩
  · simp [hitTest] at hpt
  · -- a forward call
    left
    have hpt' : forwardLookup (logTable (log.take p)).all x ≠
        forwardLookup (logTable (log.take p)).live x := by simpa [hitTest] using hpt
    obtain ⟨y, hy⟩ : ∃ y, forwardLookup (logTable (log.take p)).all x = some y := by
      cases hall : forwardLookup (logTable (log.take p)).all x with
      | some y => exact ⟨y, rfl⟩
      | none =>
        refine absurd ?_ hpt'
        rw [hall, eq_comm, fwdLookup_eq_none_iff]
        exact fun h ↦ fwdLookup_eq_none_iff.mp hall (((Table.live_sublist_all _).map _).subset h)
    have hnl : (x, y) ∉ (logTable (log.take p)).live := fun h ↦
      hpt' (by rw [hy, forwardLookup_eq_some hlivenodup h])
    obtain ⟨i, v, bb, h, c, hi, hS, hv, hbb, hv', hb', heq, hcall⟩ :=
      howner _ (mem_of_fwdLookup_eq_some hy) hnl
    have hhid := hcallHidden (.forward x) (by rw [hlp]) i v bb h c hi hS hv hbb
      fun _ _ ↦ by rw [heq]; exact hnl
    obtain ⟨hR1, hR2⟩ := publicRecord_take_succ hp (pe := .call (.forward x) ans) (by rw [hlp]; rfl)
    refine ⟨i, v, bb, (publicRecord (log.take p)).length, x, ans, ?_, ?_, ?_⟩
    · rw [hR1, hR2]; simp
    · simp [blockInput, hcall]
    · rw [hR1]; exact hhid
  · -- an inverse call
    right; left
    have hpt' : inverseLookup (logTable (log.take p)).all y ≠
        inverseLookup (logTable (log.take p)).live y := by simpa [hitTest] using hpt
    obtain ⟨x, hx⟩ : ∃ x, inverseLookup (logTable (log.take p)).all y = some x := by
      cases hall : inverseLookup (logTable (log.take p)).all y with
      | some x => exact ⟨x, rfl⟩
      | none =>
        refine absurd ?_ hpt'
        rw [hall, eq_comm, invLookup_eq_none_iff]
        exact fun h ↦ invLookup_eq_none_iff.mp hall (((Table.live_sublist_all _).map _).subset h)
    have hnl : (x, y) ∉ (logTable (log.take p)).live := fun h ↦
      hpt' (by rw [hx, inverseLookup_eq_some hlivenodup' h])
    obtain ⟨i, v, bb, h, c, hi, hS, hv, hbb, hv', hb', heq, hcall⟩ :=
      howner _ (mem_of_invLookup_eq_some hx) hnl
    have hhid := hcallHidden (.inverse y) (by rw [hlp]) i v bb h c hi hS hv hbb
      fun _ _ ↦ by rw [heq]; exact hnl
    obtain ⟨hR1, hR2⟩ := publicRecord_take_succ hp (pe := .call (.inverse y) ans) (by rw [hlp]; rfl)
    refine ⟨i, v, bb, (publicRecord (log.take p)).length, y, ans, ?_, ?_, ?_⟩
    · rw [hR1, hR2]; simp
    · simp [blockOutput, hcall]
    · rw [hR1]; exact hhid
  · -- a tree call
    right; right
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (by simpa [hitTest] using hpt)
    have hmem := mem_of_fwdLookup_eq_some hy'
    -- the owner of the tree call
    have hcalls1 : treeCalls (log.take (p + 1)) = treeCalls (log.take p) ++ [(x, ans)] := by
      rw [treeCalls_take_succ hp, hlp]; rfl
    have hpre1 : treeCalls (log.take (p + 1)) <+: (T.map List.flatten).flatten :=
      htc ▸ treeCalls_take_prefix log (p + 1)
    have hm1 : (treeCalls (log.take p)).length < (treeCalls (log.take (p + 1))).length := by
      rw [hcalls1]; simp
    have hm : (treeCalls (log.take p)).length < ((T.map List.flatten).flatten).length :=
      lt_of_lt_of_le hm1 hpre1.length_le
    have hflat_m : ((T.map List.flatten).flatten)[(treeCalls (log.take p)).length] = (x, ans) := by
      rw [← hpre1.getElem hm1]; simp [hcalls1]
    obtain ⟨i, v, bb, h, c, hi, hS, hv, hbb, hmi⟩ := hT.exists_index hm
    obtain ⟨hv', hb', hget⟩ := hT.getElem?_flatten hi hS hv hbb
    have heq : T[i][v][bb] = (x, ans) := by
      rw [← hflat_m]; simp only [hmi]; exact ((List.getElem?_eq_some_iff.mp hget).2).symm
    -- the block of the tree calls of tree `i`
    obtain ⟨P, Q, hlog, hP⟩ := hseg.split [] rfl (Nat.zero_le i) hi
    rw [List.nil_append] at hP
    have hPlen : (treeCalls P).length = shapeOffset S i := by
      rw [hP, hT.length_flatten_take hi.le]
    obtain ⟨h', c', hS', hlen, hleafl⟩ := hT.getElem hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hS.symm.trans hS'))
    have hleafT : ∀ w (hw : w < T[i].length), IsLeafCalls T[i][w] := fun w hw ↦
      hleaf _ (List.getElem_mem hi) _ (List.getElem_mem hw)
    have hpos : ∀ r (hr : r < T[i].flatten.length),
        log[P.length + r]? = some (reserveEntry T[i].flatten[r]) := fun r hr ↦ by
      rw [hlog, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [List.length_map]; exact hr), List.getElem?_map,
        List.getElem?_eq_getElem hr, Option.map_some]
    have htake : ∀ r ≤ T[i].flatten.length,
        log.take (P.length + r) = P ++ (T[i].flatten.take r).map reserveEntry := fun r hr ↦ by
      rw [hlog, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, List.take_append_of_le_length (by rw [List.length_map]; exact hr),
        List.map_take]
    have hcount : ∀ r ≤ T[i].flatten.length,
        (treeCalls (log.take (P.length + r))).length = shapeOffset S i + r := fun r hr ↦ by
      rw [htake r hr, treeCalls_append, treeCalls_map_reserveEntry, List.length_append, hPlen,
        List.length_take, min_eq_left hr]
    obtain ⟨_, hgetv⟩ := List.getElem?_flatten_uniform hleafl hv' hbb
    have hr0 : v * c + bb < T[i].flatten.length := (List.getElem?_eq_some_iff.mp hgetv).1
    -- the tree call is at its place in the block
    have hpp : p = P.length + (v * c + bb) := by
      have hp'' := hpos _ hr0
      obtain ⟨hp', hlp'⟩ := List.getElem?_eq_some_iff.mp hp''
      have hc0 := hcount _ hr0.le
      rcases lt_trichotomy p (P.length + (v * c + bb)) with h₁ | h₁ | h₁
      · have := length_treeCalls_take_lt hp h₁ hlp
        omega
      · exact h₁
      · have := length_treeCalls_take_lt hp' h₁ (hlp'.trans rfl)
        omega
    have hall : (logTable (log.take p)).all =
        (T[i].flatten.take (v * c + bb)).reverse ++ (logTable P).all := by
      rw [hpp, htake _ hr0.le, logTable_append_reserves]
    have hzero := fun w (hw : w < T[i].length) ↦ (hleafT w hw).capacity
    -- a bad answer at the tree call before an input `x`
    have hbadAt : ∀ w (hw : w < T[i].length) b₂ (hb₂ : b₂ + 1 < c) (x' : KeccakState),
        w * c + b₂ < v * c + bb →
        x' ∈ (T[i][w][b₂]'(by rw [hleafl _ (List.getElem_mem hw)]; omega)).1 ::
          Vector.replicate 25 0 :: (logTable (log.take (P.length + (w * c + b₂)))).all.map
            Prod.fst →
        SameCapacity (T[i][w][b₂]'(by rw [hleafl _ (List.getElem_mem hw)]; omega)).2 x' →
        False := fun w hw b₂ hb₂ x' hlt hx' hsame ↦ by
      obtain ⟨hb₂', hg⟩ := List.getElem?_flatten_uniform hleafl hw (show b₂ < c by omega)
      have hrq : w * c + b₂ < T[i].flatten.length := by omega
      have hq := hpos _ hrq
      rw [(List.getElem?_eq_some_iff.mp hg).2] at hq
      obtain ⟨hq', hlq⟩ := List.getElem?_eq_some_iff.mp hq
      refine hbad ⟨P.length + (w * c + b₂), Nat.zero_le _, hq', ?_⟩
      rw [hlq]
      exact .inr ⟨x', hx', hsame⟩
    cases bb with
    | succ b₁ =>
      exfalso
      have hcap := (hzero v hv').2 b₁ (by rw [hleafl _ (List.getElem_mem hv')]; omega)
      have hq := hpos (v * c + b₁) (by omega)
      obtain ⟨hq', hlq⟩ := List.getElem?_eq_some_iff.mp hq
      have hstep : (logTable (log.take p)).all = (T[i].flatten[v * c + b₁]'(by omega)) ::
          (logTable (log.take (P.length + (v * c + b₁)))).all := by
        rw [hpp, show P.length + (v * c + (b₁ + 1)) = P.length + (v * c + b₁) + 1 by omega,
          List.take_add_one, List.getElem?_eq_getElem hq', Option.toList_some,
          logTable_append_singleton, hlq]
        simp [tableStep, reserveEntry, Table.all]
      obtain ⟨_, hgb⟩ := List.getElem?_flatten_uniform hleafl hv' (show b₁ < c by omega)
      have hfb : T[i].flatten[v * c + b₁]'(by omega) = T[i][v][b₁] :=
        (List.getElem?_eq_some_iff.mp hgb).2
      rw [hstep, hfb] at hmem
      refine hbadAt v hv' b₁ hbb x (by omega) ?_ fun j hj h17 ↦ ?_
      · rcases List.mem_cons.mp hmem with h₁ | h₁
        · exact List.mem_cons.mpr (.inl (congrArg Prod.fst h₁))
        · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr
            (.inr (List.mem_map_of_mem (f := Prod.fst) h₁))))
      · rw [← hcap j hj h17]
        simp only [heq]
    | zero =>
      have hget0 : ((T.map List.flatten).flatten)[shapeOffset S i + v * c]? = some (x, ans) := by
        simpa [heq] using hget
      rw [hall] at hmem
      rcases List.mem_append.mp hmem with h₁ | h₁
      · -- an earlier tree call of the tree
        obtain ⟨r', hr', hfr'⟩ := List.getElem_of_mem (List.mem_reverse.mp h₁)
        rw [List.length_take] at hr'
        rw [List.getElem_take] at hfr'
        obtain ⟨w, b', hw, hb', hrw⟩ := List.exists_flatten_offset T[i] r' (by omega)
        rw [List.sum_take_of_forall_length _ c w hleafl, min_eq_left hw.le] at hrw
        have hb'c : b' < c := hleafl _ (List.getElem_mem hw) ▸ hb'
        have hwv : w < v := by
          by_contra hwv
          have : v * c ≤ w * c := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨_, hgw⟩ := List.getElem?_flatten_uniform hleafl hw hb'c
        have hfw : T[i].flatten[r'] = T[i][w][b'] := by
          have := (List.getElem?_eq_some_iff.mp hgw).2
          simp only [← hrw] at this
          exact this
        rw [hfw] at hfr'
        cases b' with
        | succ b₂ =>
          exfalso
          have hcap := (hzero w hw).2 b₂ (by omega)
          refine hbadAt w hw b₂ (by omega) (Vector.replicate 25 0) (by omega) (by simp)
            fun j hj h17 ↦ ?_
          rw [← hcap j hj h17, hfr', ← (hzero v hv').1 (by omega) j hj h17]
          simp only [heq]
        | zero =>
          refine .inr ⟨i, v, w, by omega, ?_, ?_⟩
          · simp [firstBlock, blockInput, treeCallAt_eq _ hS hv (by omega), htc, ← hSdef, hget0]
          · obtain ⟨_, _, hgetw⟩ := hT.getElem?_flatten hi hS (show w < 2 ^ h by omega)
              (show 0 < c by omega)
            rw [add_zero] at hgetw
            simp only [firstBlock, blockInput, treeCallAt_eq _ hS hv (by omega),
              treeCallAt_eq _ hS (show w < 2 ^ h by omega) (show 0 < c by omega), htc, ← hSdef,
              add_zero, hget0, hgetw, Option.map_some, hfr']
      · -- an input older than the birth of the tree
        obtain ⟨m', hm', hfm'⟩ := List.getElem_of_mem h₁
        have hbirth : beforeTree shape i log = birthLog P := by
          obtain ⟨e₀, fl, hfl⟩ := List.exists_cons_of_ne_nil
            (List.ne_nil_of_length_pos (show 0 < T[i].flatten.length by omega))
          rw [beforeTree, show treeCallIndex shape i 0 0 = (treeCalls P).length by
            simp [treeCallIndex, hPlen, shapeOffset, hSdef], hlog, hfl, List.map_cons,
            List.append_assoc, List.cons_append, beforeReserve_birthLog]
        refine .inl ⟨i, v, m', ?_, (x, y'), ?_, ?_⟩
        · have h1 := length_logTable_le P
          have h2 : logCost P ≤ logCost log := by
            rw [hlog, List.append_assoc, logCost_append]; omega
          simp only [Table.all, List.length_map] at hm'
          omega
        · rw [hbirth, logTable_birthLog, List.getElem?_eq_getElem hm', hfm']
        · simp [firstBlock, blockInput, treeCallAt_eq _ hS hv (by omega), htc, ← hSdef, hget0]
  · simp [hitTest] at hpt

/-! ## The union bounds -/

/-- **A bound on each fiber** bounds the event. -/
theorem prEvent_le_of_fiber {α β : Type} (mx : ProbComp α) (f : α → β) (E C : α → Prop)
    (c : ℝ≥0∞) (h : ∀ b, Pr{let z ← mx}[E z ∧ f z = b] ≤ c * Pr{let z ← mx}[C z ∧ f z = b]) :
    Pr{let z ← mx}[E z] ≤ c * Pr{let z ← mx}[C z] := by
  rw [prEvent_eq_tsum_fiber mx f E, prEvent_eq_tsum_fiber mx f C, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun b ↦ by simpa only [and_comm] using h b

/-- **The union bound over the indices.** -/
theorem prEvent_exists_nat_le {α : Type} (mx : ProbComp α) (P : ℕ → α → Prop) :
    Pr{let z ← mx}[∃ k, P k z] ≤ ∑' k, Pr{let z ← mx}[P k z] := by
  let : MeasurableSpace α := ⊤
  simp only [prEvent_eq_evalDist_of_discrete]
  refine (MeasureTheory.measure_mono fun z hz ↦ ?_).trans
    (MeasureTheory.measure_iUnion_le fun k ↦ {z | P k z})
  obtain ⟨k, hk⟩ := hz
  exact Set.mem_iUnion.mpr ⟨k, hk⟩

open Classical in
/-- **Events at at most `B` indices of each outcome** sum to at most `B` times the probability. -/
theorem tsum_prEvent_and_le {α : Type} (mx : ProbComp α) (Q : α → Prop) (E : ℕ → α → Prop)
    (B : ℕ) (h : ∀ z ∈ support mx, Q z → ∑' k, (if E k z then 1 else 0 : ℝ≥0∞) ≤ B) :
    ∑' k, Pr{let z ← mx}[Q z ∧ E k z] ≤ B * Pr{let z ← mx}[Q z] := by
  classical
  simp_rw [prEvent_eq_tsum_ite mx (fun z ↦ Q z ∧ E _ z)]
  rw [prEvent_eq_tsum_ite mx Q, tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z ↦ ?_
  by_cases hz : z ∈ support mx
  · by_cases hQ : Q z
    · simp only [hQ, true_and, ↓reduceIte]
      calc _ = Pr{let y ← mx}[y = z] * ∑' k, (if E k z then 1 else 0 : ℝ≥0∞) := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun k ↦ by split_ifs <;> simp
        _ ≤ Pr{let y ← mx}[y = z] * B := by gcongr; exact h z hz hQ
        _ = B * Pr{let y ← mx}[y = z] := mul_comm _ _
    · simp [hQ]
  · simp [prEvent_eq_zero_of_not_mem_support mx hz]

/-- A call of a record. -/
def PublicEntry.isCall : PublicEntry → Bool
  | .call _ _ => true
  | _ => false

/-- The calls of a record. -/
def recordCalls (h : List PublicEntry) : ℕ := h.countP PublicEntry.isCall

open Classical in
/-- **The indices of the calls of a record** are as many as its calls. -/
theorem tsum_call_le (h : List PublicEntry) :
    ∑' k : ℕ, (if ∃ q a, h[k]? = some (PublicEntry.call q a) then 1 else 0 : ℝ≥0∞) ≤
      recordCalls h := by
  rw [tsum_eq_sum (s := Finset.range h.length) fun k hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk; simp [List.getElem?_eq_none hk]]
  induction h with
  | nil => simp
  | cons e h ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
    refine (add_le_add ih le_rfl).trans ?_
    cases e <;> simp [recordCalls, List.countP_cons, PublicEntry.isCall]

/-- **A log has at most its cost as calls.** -/
theorem recordCalls_publicRecord_le (log : ZkLog) :
    recordCalls (publicRecord log) ≤ logCost log := by
  induction log with
  | nil => simp [recordCalls, publicRecord]
  | cons e log ih =>
    obtain ⟨op, a⟩ := e
    simp only [recordCalls, publicRecord, logCost, List.filterMap_cons, List.map_cons,
      List.sum_cons] at ih ⊢
    generalize (log.map fun e ↦ e.1.cost).sum = s at ih ⊢
    cases op <;> simp [publicEntry, EdgeOp.cost, List.countP_cons, PublicEntry.isCall] <;> omega

/-- **Entry `k` of the log without coins is a call.** -/
def CallAt (k : ℕ) (log : ZkLog) : Prop :=
  ∃ q a, (publicRecord (visiblePrefix log (k + 1)))[k]? = some (.call q a)

/-- **The calls of a run of cost at most `B`.** The indices of its calls sum to at most `B` times
the probability of each event on the outcome. -/
theorem tsum_prEvent_callAt_le {α : Type} (mx : ProbComp (α × ZkLog)) (Q : α × ZkLog → Prop)
    (B : ℕ) (hB : ∀ z ∈ support mx, logCost z.2 ≤ B) :
    ∑' k, Pr{let z ← mx}[Q z ∧ CallAt k z.2] ≤ B * Pr{let z ← mx}[Q z] := by
  classical
  refine tsum_prEvent_and_le mx Q (fun k z ↦ CallAt k z.2) B fun z hz _ ↦ ?_
  have : ∀ k, CallAt k z.2 ↔ ∃ q a, (publicRecord z.2)[k]? = some (.call q a) := fun k ↦ by
    rw [CallAt, publicRecord_visiblePrefix, List.getElem?_take_of_succ]
  refine le_of_eq_of_le (tsum_congr fun k ↦ if_congr (this k) rfl rfl)
    ((tsum_call_le _).trans (Nat.cast_le.mpr ((recordCalls_publicRecord_le _).trans (hB z hz))))

/-! ## The owners of the tree calls -/

/-- **The owners `(i, v, b)` of the tree calls** of a run of shape `shape`. -/
def owners (shape : Shape) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (treeShapes shape).length).biUnion fun i ↦
    (Finset.range (2 ^ ((treeShapes shape).getD i (0, 0)).1) ×ˢ
      Finset.range ((treeShapes shape).getD i (0, 0)).2).image fun vb ↦ (i, vb.1, vb.2)

private theorem mem_owners {shape : Shape} {i v b h c : ℕ}
    (hS : (treeShapes shape)[i]? = some (h, c)) (hv : v < 2 ^ h) (hb : b < c) :
    (i, v, b) ∈ owners shape := by
  have hi : i < (treeShapes shape).length := (List.getElem?_eq_some_iff.mp hS).1
  have hgd : (treeShapes shape).getD i (0, 0) = (h, c) := by simp [hS]
  simp only [owners, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_product]
  exact ⟨i, hi, (v, b), ⟨by rw [hgd]; exact hv, by rw [hgd]; exact hb⟩, rfl⟩

/-- The owner of a tree call that exists. -/
private theorem mem_owners_of_treeCallAt {α : Type} {shape : Shape} {calls : List α}
    {i v b : ℕ} {e : α} (he : treeCallAt shape calls i v b = some e) :
    (i, v, b) ∈ owners shape := by
  obtain ⟨h, c, hS, hv, hb, -⟩ := exists_of_treeCallAt he
  exact mem_owners hS hv hb

/-- Out of scope there is no level. -/
private theorem zkLevels_eq_nil {n logInvRate : ℕ} (h : ¬ Shape.Valid ⟨n, logInvRate⟩) :
    Model.zkLevels n logInvRate = [] := by
  unfold Model.zkLevels
  split_ifs with h1
  · have hq : (queryTable.getD (logInvRate - 1) []).getD (n - minVariables) [] = [] := by
      have hlen : queryTable.length = 4 := by decide +kernel
      have hrow : ∀ row ∈ queryTable, row.length = 17 := by decide +kernel
      rcases Nat.lt_or_ge (logInvRate - 1) queryTable.length with hρ | hρ
      · have hn : 32 < n := by simp only [Shape.Valid, minVariables, maxVariables] at h h1; omega
        rw [List.getD_eq_getElem _ _ hρ, List.getD_eq_default _ _ (by
          rw [hrow _ (List.getElem_mem hρ)]; simp only [minVariables]; omega)]
      · rw [List.getD_eq_default _ _ hρ, List.getD_nil]
    rw [hq]
    unfold Model.levelsWithQueries
    generalize ladderShape n logInvRate = fs
    cases fs <;> rfl
  · rfl

/-- **The tree calls of every run are at most `2^34`.** -/
theorem shapeOffset_treeShapes_le (shape : Shape) :
    shapeOffset (treeShapes shape) (treeShapes shape).length ≤ 2 ^ 34 := by
  by_cases hs : shape.Valid
  · have all : ∀ n < maxVariables + 1, ∀ logInvRate < 5,
        shapeOffset (treeShapes ⟨n, logInvRate⟩) (treeShapes ⟨n, logInvRate⟩).length ≤ 2 ^ 34 := by
      decide +kernel
    exact all shape.n (Nat.lt_succ_of_le hs.2.1) shape.logInvRate (Nat.lt_succ_of_le hs.2.2.2)
  · simp [treeShapes, zkLevels_eq_nil hs, shapeOffset]

/-- **The owners of the tree calls of a run are at most `2^34`.** -/
theorem card_owners_le (shape : Shape) : (owners shape).card ≤ 2 ^ 34 := by
  refine le_trans ?_ (shapeOffset_treeShapes_le shape)
  set S := treeShapes shape
  have hmem : ∀ o ∈ owners shape, ∃ h c, S[o.1]? = some (h, c) ∧ o.2.1 < 2 ^ h ∧ o.2.2 < c := by
    intro o ho
    simp only [owners, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_product] at ho
    obtain ⟨i, hi, vb, ⟨hv, hb⟩, rfl⟩ := ho
    refine ⟨(S.getD i (0, 0)).1, (S.getD i (0, 0)).2, ?_, hv, hb⟩
    rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  have hcard := Finset.card_le_card_of_injOn (s := owners shape)
    (t := Finset.range (shapeOffset S S.length))
    (fun o ↦ shapeOffset S o.1 + o.2.1 * (S.getD o.1 (0, 0)).2 + o.2.2) (fun o ho ↦ ?_)
    (fun o ho o' ho' heq ↦ ?_)
  · simpa using hcard
  · obtain ⟨h, c, hS, hv, hb⟩ := hmem o ho
    have hi : o.1 < S.length := (List.getElem?_eq_some_iff.mp hS).1
    have h1 := index_lt_shapeOffset_succ hS hv hb
    have h2 := shapeOffset_mono S (show o.1 + 1 ≤ S.length by omega)
    simp only [Finset.coe_range, Set.mem_Iio, hS, Option.getD_some, List.getD_eq_getElem?_getD]
    omega
  · obtain ⟨h, c, hS, hv, hb⟩ := hmem o ho
    obtain ⟨h', c', hS', hv', hb'⟩ := hmem o' ho'
    simp only [List.getD_eq_getElem?_getD, hS, hS', Option.getD_some] at heq
    obtain ⟨h₁, h₂, h₃⟩ := index_inj hS hv hb hS' hv' hb' heq
    exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-! ## The bounds of the classes -/

private theorem PublicEntry.digestLabel_eq_call {e : PublicEntry} {q : PermutationQuery KeccakState}
    {a : KeccakState} : e.digestLabel = .call q a ↔ e = .call q a := by
  cases e <;> simp [PublicEntry.digestLabel]

/-- **The call of a digest record** is the call of the record. -/
theorem getElem?_digestRecord_eq_call {L : ZkLog} {k : ℕ} {q : PermutationQuery KeccakState}
    {a : KeccakState} :
    (digestRecord L)[k]? = some (.call q a) ↔ (publicRecord L)[k]? = some (.call q a) := by
  rw [digestRecord, List.getElem?_map]
  constructor
  · intro h
    obtain ⟨e, he, hd⟩ := Option.map_eq_some_iff.mp h
    rw [he, PublicEntry.digestLabel_eq_call.mp hd]
  · intro h
    rw [h]
    rfl

section

variable {adversary : ZeroKnowledgeAdversary}

/-- **Classes 1 and 2**, a forward call at block `b` of a hidden leaf at entry `k`. -/
theorem prEvent_forwardHit_le (hrec : ∀ i, RecordEstimate adversary i)
    (hcap : CapacityEstimate adversary) (shape : Shape) (i v b k : ℕ) :
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ ForwardHit shape z.2 i v b k] ≤
      (((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ + (2 ^ 512 : ℝ≥0∞)⁻¹) *
        Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ CallAt k z.2] := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine (prEvent_le_of_fiber (loggedZkRun adversary)
      (fun z ↦ publicRecord (visiblePrefix z.2 (k + 1))) _ (fun z ↦ z.1.2 = shape ∧ CallAt k z.2) _
      fun h ↦ ?_).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    by_cases hh : ∃ x a, h[k]? = some (.call (.forward x) a) ∧ LeafHidden shape h i v
    · obtain ⟨x, a, hx, hhid⟩ := hh
      calc _ ≤ Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧
            publicRecord (visiblePrefix z.2 (k + 1)) = h ∧ firstBlock shape z.2 i v = some x] :=
            prEvent_mono _ _ _ fun z ⟨⟨hn, x', a', hx', hfb, _⟩, hR⟩ ↦ by
              refine ⟨hn, hR, ?_⟩
              rw [hR, hx] at hx'
              cases hx'
              exact hfb
        _ ≤ _ := hrec i shape (k + 1) v h x hhid
        _ ≤ _ := by
            rw [mul_comm]
            gcongr
            exact prEvent_mono _ _ _ fun z ⟨hn, hR⟩ ↦ ⟨⟨hn, _, a, by rw [hR]; exact hx⟩, hR⟩
    · refine (prEvent_mono _ _ (fun _ ↦ False) fun z ⟨⟨_, x', a', hx', _, hhid⟩, hR⟩ ↦
        hh ⟨x', a', hR ▸ hx', hR ▸ hhid⟩).trans (by simp)
  · refine (prEvent_le_of_fiber (loggedZkRun adversary)
      (fun z ↦ digestRecord (visiblePrefix z.2 (k + 1))) _ (fun z ↦ z.1.2 = shape ∧ CallAt k z.2) _
      fun h ↦ ?_).trans (mul_le_mul_of_nonneg_right le_add_self zero_le)
    by_cases hh : ∃ x a, h[k]? = some (.call (.forward x) a)
    · obtain ⟨x, a, hx⟩ := hh
      calc _ ≤ Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧
            digestRecord (visiblePrefix z.2 (k + 1)) = h ∧
            LeafHidden shape (publicRecord (visiblePrefix z.2 (k + 1))) i v ∧
            blockInput shape z.2 i v b = some x] :=
            prEvent_mono _ _ _ fun z ⟨⟨hn, x', a', hx', hfb, hhid⟩, hR⟩ ↦ by
              refine ⟨hn, hR, hhid, ?_⟩
              rw [← getElem?_digestRecord_eq_call, hR, hx] at hx'
              cases hx'
              exact hfb
        _ ≤ _ := hcap shape (k + 1) i v b h x hb
        _ ≤ _ := by
            rw [div_eq_mul_inv, mul_comm]
            gcongr
            exact prEvent_mono _ _ _ fun z ⟨hn, hR⟩ ↦
              ⟨⟨hn, _, a, getElem?_digestRecord_eq_call.mp (by rw [hR]; exact hx)⟩, hR⟩
    · refine (prEvent_mono _ _ (fun _ ↦ False) fun z ⟨⟨_, x', a', hx', _, _⟩, hR⟩ ↦
        hh ⟨x', a', hR ▸ getElem?_digestRecord_eq_call.mpr hx'⟩).trans (by simp)

/-- **Class 3**, an inverse call at label `b` of a hidden leaf at entry `k`. -/
theorem prEvent_inverseHit_le (hinv : InverseEstimate adversary) (shape : Shape) (i v b k : ℕ) :
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ InverseHit shape z.2 i v b k] ≤
      (2 ^ 1344 : ℝ≥0∞)⁻¹ * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ CallAt k z.2] := by
  refine prEvent_le_of_fiber (loggedZkRun adversary)
    (fun z ↦ digestRecord (visiblePrefix z.2 (k + 1))) _ (fun z ↦ z.1.2 = shape ∧ CallAt k z.2) _
    fun h ↦ ?_
  by_cases hh : ∃ y a, h[k]? = some (.call (.inverse y) a)
  · obtain ⟨y, a, hy⟩ := hh
    calc _ ≤ Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧
          digestRecord (visiblePrefix z.2 (k + 1)) = h ∧
          LeafHidden shape (publicRecord (visiblePrefix z.2 (k + 1))) i v ∧
          blockOutput shape z.2 i v b = some y] :=
          prEvent_mono _ _ _ fun z ⟨⟨hn, y', a', hy', hfb, hhid⟩, hR⟩ ↦ by
            refine ⟨hn, hR, hhid, ?_⟩
            rw [← getElem?_digestRecord_eq_call, hR, hy] at hy'
            cases hy'
            exact hfb
      _ ≤ _ := hinv shape (k + 1) i v b h y
      _ ≤ _ := by
          rw [div_eq_mul_inv, mul_comm]
          gcongr
          exact prEvent_mono _ _ _ fun z ⟨hn, hR⟩ ↦
            ⟨⟨hn, _, a, getElem?_digestRecord_eq_call.mp (by rw [hR]; exact hy)⟩, hR⟩
  · refine (prEvent_mono _ _ (fun _ ↦ False) fun z ⟨⟨_, y', a', hy', _, _⟩, hR⟩ ↦
      hh ⟨y', a', hR ▸ getElem?_digestRecord_eq_call.mpr hy'⟩).trans (by simp)

/-- **Class 4a**, a first block at the input of edge `m` of the table before the birth. -/
theorem prEvent_birthHit_le (hbirth : ∀ i, BirthEstimate adversary i) (shape : Shape) (i v m : ℕ) :
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ BirthHit shape z.2 i v m] ≤
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape] := by
  refine prEvent_le_of_fiber (loggedZkRun adversary) (fun z ↦ beforeTree shape i z.2) _
    (fun z ↦ z.1.2 = shape) _ fun L ↦ ?_
  by_cases hL : ∃ e, (logTable L).all[m]? = some e
  · obtain ⟨e, he⟩ := hL
    calc _ ≤ Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ beforeTree shape i z.2 = L ∧
          firstBlock shape z.2 i v = some e.1] :=
          prEvent_mono _ _ _ fun z ⟨⟨hn, e', he', hfb⟩, hb⟩ ↦ by
            refine ⟨hn, hb, ?_⟩
            rw [hb, he] at he'
            cases he'
            exact hfb
      _ ≤ _ := hbirth i shape v L e.1
      _ = _ := mul_comm _ _
  · refine (prEvent_mono _ _ (fun _ ↦ False) fun z ⟨⟨_, e', he', _⟩, hb⟩ ↦
      hL ⟨e', hb ▸ he'⟩).trans (by simp)

/-- **Class 4b**, two leaves of a tree with one first block. -/
theorem prEvent_pairHit_le (hpair : ∀ i, PairEstimate adversary i) (shape : Shape) (i v w : ℕ) :
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ PairHit shape z.2 i v w] ≤
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape] := by
  by_cases hvw : v = w
  · exact (prEvent_mono _ _ (fun _ ↦ False) fun z ⟨_, hne, _⟩ ↦ hne hvw).trans (by simp)
  · rw [mul_comm]
    exact (prEvent_mono _ _ _ fun z ⟨hn, _, hs, he⟩ ↦ ⟨hn, hs, he⟩).trans (hpair i shape v w hvw)

end

/-! ## The reduction -/

section

variable {adversary : ZeroKnowledgeAdversary}

/-- **A log of the logged real game** costs at most its bound. -/
theorem logCost_le_of_mem_support {B : ℕ}
    (hcost : QueryCostAtMost (realZkGame adversary) EdgeOp.cost B)
    {z : (Bool × Shape) × ZkLog}
    (hz : z ∈ support (loggedZkRun adversary)) : logCost z.2 ≤ B := by
  have hz' : (z.1.1, z.2) ∈ support (loggedIdealRun (realZkGame adversary)) := by
    rw [← map_loggedZkRun, support_map]
    exact ⟨z, hz, rfl⟩
  rw [loggedIdealRun, support_map] at hz'
  obtain ⟨w, hw, hwz⟩ := hz'
  obtain ⟨new, hnew, hc⟩ := logCost_run _ B hcost [] w hw
  rw [show z.2 = w.2.2 from (congrArg Prod.snd hwz).symm, hnew, List.nil_append]
  exact hc

/-- **The bad answers of the logged ideal game of `realZkGame`** (classes 4c and 5): for a game of
cost at most `B ≤ 2^1599`, a run has one with probability at most `B badBound B`. -/
theorem prEvent_badFrom_loggedZkRun_le {B : ℕ} (hB : (B : ℝ≥0∞) ≤ 2 ^ 1599)
    (hcost : QueryCostAtMost (realZkGame adversary) EdgeOp.cost B) :
    Pr{let z ← loggedZkRun adversary}[BadFrom 0 z.2] ≤ B * badBound B := by
  have h := congrArg (fun mx ↦ Pr{let z ← mx}[BadFrom 0 z.2]) (map_loggedZkRun adversary)
  simp only [prEvent_map] at h
  rw [show Pr{let z ← loggedZkRun adversary}[BadFrom 0 z.2] =
    Pr{let z ← loggedIdealRun (realZkGame adversary)}[BadFrom 0 z.2] from h, loggedIdealRun,
    prEvent_map]
  exact prEvent_badFrom_le B hB _ B hcost [] (by simp [logTable])

/-- **A bound at each shape** times its probability bounds the event. -/
theorem prEvent_le_of_size (E : (Bool × Shape) × ZkLog → Prop) (c : ℝ≥0∞)
    (h : ∀ shape, Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ E z] ≤
      c * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape]) :
    Pr{let z ← loggedZkRun adversary}[E z] ≤ c := by
  refine (prEvent_le_of_fiber _ (fun z ↦ z.1.2) E (fun _ ↦ True) c fun shape ↦ ?_).trans
    (mul_le_of_le_one_right zero_le (prEvent_le_one _))
  refine (prEvent_mono _ _ _ fun z ⟨hE, hn⟩ ↦ ⟨hn, hE⟩).trans ((h shape).trans ?_)
  exact mul_le_mul_of_nonneg_left (prEvent_mono _ _ _ fun z hn ↦ ⟨trivial, hn⟩) zero_le

/-- A bound on each owner of a run, summed over the owners. -/
private theorem sum_owners_le {shape : Shape} {B : ℕ} (hB : 2 ^ 34 ≤ B) {f : ℕ × ℕ × ℕ → ℝ≥0∞}
    {x : ℝ≥0∞} (h : ∀ o ∈ owners shape, f o ≤ x) : ∑ o ∈ owners shape, f o ≤ B * x := by
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_owners_le shape).trans hB)) zero_le

/-- **The reduction of a hit to the estimates.** If `realZkGame` costs at most `B ≥ 2^34` calls and
tree calls and its trees have the shapes of `treeShapes` (`TreeIndexRule`), the record, birth and
pair estimates at each tree and the capacity and inverse estimates bound the probability of a hit
in the ideal game of `realZkGame` by `hitBound B`. -/
theorem hitProb_realZkGame_le_of_estimates (adversary : ZeroKnowledgeAdversary) (B : ℕ)
    (hB : 2 ^ 34 ≤ B) (hcost : QueryCostAtMost (realZkGame adversary) EdgeOp.cost B)
    (hrec : ∀ i, RecordEstimate adversary i) (hbirth : ∀ i, BirthEstimate adversary i)
    (hpair : ∀ i, PairEstimate adversary i) (hcap : CapacityEstimate adversary)
    (hinv : InverseEstimate adversary) (hrule : TreeIndexRule adversary) :
    hitProb (realZkGame adversary) ≤ hitBound B := by
  set ε : ℝ≥0∞ := ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹
  have hB1 : (1 : ℝ≥0∞) ≤ B := Nat.one_le_cast.mpr (le_trans (by norm_num) hB)
  by_cases hB' : (B : ℝ≥0∞) ≤ 2 ^ 1599
  swap
  · refine (prEvent_le_one _).trans (le_trans ?_ le_add_self)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), one_mul, Nat.cast_pow]
    exact (not_le.mp hB').le.trans (le_self_pow₀ hB1 two_ne_zero)
  have hsupp := fun z hz ↦ logCost_le_of_mem_support hcost (adversary := adversary) (z := z) hz
  rw [hitProb_eq, ← map_loggedZkRun, prEvent_map]
  let C12 := fun z : (Bool × Shape) × ZkLog ↦
    ∃ o ∈ owners z.1.2, ∃ k, ForwardHit z.1.2 z.2 o.1 o.2.1 o.2.2 k
  let C3 := fun z : (Bool × Shape) × ZkLog ↦
    ∃ o ∈ owners z.1.2, ∃ k, InverseHit z.1.2 z.2 o.1 o.2.1 o.2.2 k
  let C4a := fun z : (Bool × Shape) × ZkLog ↦
    ∃ o ∈ owners z.1.2, ∃ m ∈ Finset.range B, BirthHit z.1.2 z.2 o.1 o.2.1 m
  let C4b := fun z : (Bool × Shape) × ZkLog ↦
    ∃ o ∈ owners z.1.2 ×ˢ owners z.1.2, PairHit z.1.2 z.2 o.1.1 o.1.2.1 o.2.2.1
  have hcover : ∀ z ∈ support (loggedZkRun adversary), HitIn z.2 →
      BadFrom 0 z.2 ∨ C12 z ∨ C3 z ∨ C4a z ∨ C4b z := by
    intro z hz hhit
    by_cases hbad : BadFrom 0 z.2
    · exact .inl hbad
    right
    obtain ⟨T, hseg, hshape⟩ := hrule z hz
    rcases hit_cover hseg hshape hhit hbad with ⟨i, v, b, k, hf⟩ | ⟨i, v, b, k, hf⟩ |
      ⟨i, v, m, hm, hb⟩ | ⟨i, v, w, hp⟩
    · obtain ⟨x, a, -, hx, -⟩ := id hf
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hx
      exact .inl ⟨(i, v, b), mem_owners_of_treeCallAt he, k, hf⟩
    · obtain ⟨y, a, -, hy, -⟩ := id hf
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hy
      exact .inr (.inl ⟨(i, v, b), mem_owners_of_treeCallAt he, k, hf⟩)
    · obtain ⟨e, -, hfb⟩ := id hb
      obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp hfb
      exact .inr (.inr (.inl ⟨(i, v, 0), mem_owners_of_treeCallAt he',
        m, Finset.mem_range.mpr (lt_of_lt_of_le hm (hsupp z hz)), hb⟩))
    · obtain ⟨-, hs, heq⟩ := id hp
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp (heq ▸ hx)
      exact .inr (.inr (.inr ⟨((i, v, 0), (i, w, 0)),
        Finset.mem_product.mpr ⟨mem_owners_of_treeCallAt he, mem_owners_of_treeCallAt he'⟩, hp⟩))
  have hcall : ∀ shape, ∑' k, Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ CallAt k z.2] ≤
      B * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape] :=
    fun shape ↦ tsum_prEvent_callAt_le _ (fun z ↦ z.1.2 = shape) B hsupp
  have h12 : Pr{let z ← loggedZkRun adversary}[C12 z] ≤ B * ((ε + (2 ^ 512)⁻¹) * B) := by
    refine prEvent_le_of_size _ _ fun shape ↦ ?_
    calc _ ≤ Pr{let z ← loggedZkRun adversary}[∃ o ∈ owners shape, ∃ k,
          z.1.2 = shape ∧ ForwardHit shape z.2 o.1 o.2.1 o.2.2 k] :=
          prEvent_mono _ _ _ fun z ⟨hn, o, ho, k, hk⟩ ↦ ⟨o, hn ▸ ho, k, hn, hn ▸ hk⟩
      _ ≤ ∑ o ∈ owners shape,
            (ε + (2 ^ 512)⁻¹) * (B * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape]) :=
          (prEvent_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun o _ ↦
            (prEvent_exists_nat_le _ _).trans ((tsum_le_tsum fun k ↦
              prEvent_forwardHit_le hrec hcap shape _ _ _ k).trans (by
                rw [ENNReal.tsum_mul_left]
                exact mul_le_mul_of_nonneg_left (hcall shape) zero_le)))
      _ ≤ _ := sum_owners_le hB fun _ _ ↦ le_rfl
      _ = _ := by ring
  have h3 : Pr{let z ← loggedZkRun adversary}[C3 z] ≤ B * ((2 ^ 1344)⁻¹ * B) := by
    refine prEvent_le_of_size _ _ fun shape ↦ ?_
    calc _ ≤ Pr{let z ← loggedZkRun adversary}[∃ o ∈ owners shape, ∃ k,
          z.1.2 = shape ∧ InverseHit shape z.2 o.1 o.2.1 o.2.2 k] :=
          prEvent_mono _ _ _ fun z ⟨hn, o, ho, k, hk⟩ ↦ ⟨o, hn ▸ ho, k, hn, hn ▸ hk⟩
      _ ≤ ∑ o ∈ owners shape,
            (2 ^ 1344)⁻¹ * (B * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape]) :=
          (prEvent_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun o _ ↦
            (prEvent_exists_nat_le _ _).trans ((tsum_le_tsum fun k ↦
              prEvent_inverseHit_le hinv shape _ _ _ k).trans (by
                rw [ENNReal.tsum_mul_left]
                exact mul_le_mul_of_nonneg_left (hcall shape) zero_le)))
      _ ≤ _ := sum_owners_le hB fun _ _ ↦ le_rfl
      _ = _ := by ring
  have h4a : Pr{let z ← loggedZkRun adversary}[C4a z] ≤ B * (B * ε) := by
    refine prEvent_le_of_size _ _ fun shape ↦ ?_
    calc _ ≤ Pr{let z ← loggedZkRun adversary}[∃ o ∈ owners shape, ∃ m ∈ Finset.range B,
          z.1.2 = shape ∧ BirthHit shape z.2 o.1 o.2.1 m] :=
          prEvent_mono _ _ _ fun z ⟨hn, o, ho, m, hm, hk⟩ ↦ ⟨o, hn ▸ ho, m, hm, hn, hn ▸ hk⟩
      _ ≤ ∑ o ∈ owners shape, (B * (ε * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape])) :=
          (prEvent_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun o _ ↦
            (prEvent_exists_finset_le _ _ _).trans (by
              refine (Finset.sum_le_card_nsmul _ _ _ fun m _ ↦
                prEvent_birthHit_le hbirth shape _ _ m).trans ?_
              rw [Finset.card_range, nsmul_eq_mul]))
      _ ≤ _ := sum_owners_le hB fun _ _ ↦ le_rfl
      _ = _ := by ring
  have h4b : Pr{let z ← loggedZkRun adversary}[C4b z] ≤ B * (B * ε) := by
    refine prEvent_le_of_size _ _ fun shape ↦ ?_
    calc _ ≤ Pr{let z ← loggedZkRun adversary}[∃ o ∈ owners shape ×ˢ owners shape,
          z.1.2 = shape ∧ PairHit shape z.2 o.1.1 o.1.2.1 o.2.2.1] :=
          prEvent_mono _ _ _ fun z ⟨hn, o, ho, hk⟩ ↦ ⟨o, hn ▸ ho, hn, hn ▸ hk⟩
      _ ≤ ∑ o ∈ owners shape ×ˢ owners shape,
            ε * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape] :=
          (prEvent_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun o _ ↦
            prEvent_pairHit_le hpair shape _ _ _)
      _ ≤ B * (B * (ε * Pr{let z ← loggedZkRun adversary}[z.1.2 = shape])) := by
          rw [Finset.sum_product]
          exact sum_owners_le hB fun _ _ ↦ sum_owners_le hB fun _ _ ↦ le_rfl
      _ = _ := by ring
  calc _ ≤ Pr{let z ← loggedZkRun adversary}[BadFrom 0 z.2 ∨ C12 z ∨ C3 z ∨ C4a z ∨ C4b z] :=
        prEvent_mono_of_support _ _ _ hcover
    _ ≤ B * badBound B + (B * ((ε + (2 ^ 512)⁻¹) * B) + (B * ((2 ^ 1344)⁻¹ * B) +
          (B * (B * ε) + B * (B * ε)))) := by
        refine (prEvent_or_le _ _ _).trans (add_le_add
          (prEvent_badFrom_loggedZkRun_le hB' hcost) ?_)
        refine (prEvent_or_le _ _ _).trans (add_le_add h12 ?_)
        refine (prEvent_or_le _ _ _).trans (add_le_add h3 ?_)
        exact (prEvent_or_le _ _ _).trans (add_le_add h4a h4b)
    _ ≤ hitBound B := by
        have hnat : B * (B + 2) + B * B ≤ 3 * B ^ 2 := by nlinarith
        have hcast : ((B : ℝ≥0∞) * (B + 2) + B * B) ≤ 3 * B ^ 2 := by exact_mod_cast hnat
        calc _ = ((B : ℝ≥0∞) * (B + 2) + B * B) * (2 ^ 512)⁻¹ + 3 * B ^ 2 * ε +
              B ^ 2 * (2 ^ 1344)⁻¹ + B ^ 2 * (2 ^ 1599)⁻¹ := by
              simp only [badBound, div_eq_mul_inv]
              push_cast
              ring
          _ ≤ 3 * B ^ 2 * (2 ^ 512)⁻¹ + 3 * B ^ 2 * ε + B ^ 2 * (2 ^ 1344)⁻¹ +
              B ^ 2 * (2 ^ 1599)⁻¹ := by gcongr
          _ = hitBound B := by
              simp only [hitBound, div_eq_mul_inv, ε]
              push_cast
              ring

end

end

end LeanPcs.Zk
