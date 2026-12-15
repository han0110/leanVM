/-
  LeanPcs.Zk.Games.IdealHop

  The real game in the ideal model of tree calls and the hybrid on the words in the programmable
  game.
-/

module

public import LeanPcs.Zk.Games.Exchange
import LeanPcs.Zk.Hidden.Level0
import LeanVM.Protocol.Compile.Rom.Encoding

/-!
# The ideal hop

The ideal game of `realZkGame` and the programmable game of `wordsExperiment` have one law of the
adversary's bit (`idealGame_realZkGame_eq`).

The ideal table is the pair of the live edges and the reserved edges (`resImpl`). `Agree` relates
the table to the pair: the live edges are the same, the edges of the table are the live and the
reserved edges, and the live edges are injective. So the two give the same lookups, and an
installation of a reserved edge is a programming. A tree call draws a uniform state and reserves
its edge, once for each call, also when two calls have the same input. So the outputs of the calls
of a leaf hash before the last are drawn in front (`pendTree`), and the reserved edges of a query
are the programmings of its opened leaves.

* `resImpl`, `idealGame_evalDistEq_res`: the ideal game on the live and reserved edges.
* `Seq`, `NoOpening`: programs that sample at consecutive indices.
* `zkRunFrom_evalDistEq`, `zkRunFrom_top`: the run of the real game from the tree of the
  commitment is the run of the labels.
* `Sim`, `sim_realZkGame`: the real game runs in step with `coinsExperiment`, the hybrid on the
  words with the honest coins.
* `wordsExperiment_evalDistEq`: the commitment answer and the pad of the simulator have the law of
  the honest coins (`commitAnswer_evalDistEq`).
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section

/-- A programming of `(x, y)` on the edges `E`, as `progImpl` makes it. -/
private def programEdges (x y : KeccakState) (E : PermutationEdges KeccakState) :
    PermutationEdges KeccakState :=
  if E.any (fun e ↦ decide (e.1 = x ∨ e.2 = y)) then E else (x, y) :: E

/-- **The ideal game's oracles on the live edges and the reserved edges.** A call is the lazily
sampled permutation on the live edges, a tree call a uniform state recorded as reserved, and an
installation of a reserved edge a programming. -/
private noncomputable def resImpl : QueryImpl (edgeSpec KeccakState)
    (StateT (PermutationEdges KeccakState × PermutationEdges KeccakState) ProbComp)
  | .coin n => liftM ($[0..n])
  | .call q => StateT.mk fun s ↦ (fun z ↦ (z.1, z.2, s.2)) <$> (lazyRandomPermutation q).run s.1
  | .reserve x => StateT.mk fun s ↦ (fun y ↦ (y, s.1, (x, y) :: s.2)) <$> ($ᵗ KeccakState)
  | .install x y => StateT.mk fun s ↦ pure
    (!(decide ((x, y) ∈ s.1 ∨ (x, y) ∈ s.2) &&
        s.1.any fun e ↦ decide (e ≠ (x, y) ∧ (e.1 = x ∨ e.2 = y))),
      if (x, y) ∈ s.2 then programEdges x y s.1 else s.1, s.2)

/-- The table of the ideal game and the live and reserved edges agree. -/
private structure Agree (t : Table KeccakState)
    (s : PermutationEdges KeccakState × PermutationEdges KeccakState) : Prop where
  live : ∀ e, e ∈ t.live ↔ e ∈ s.1
  all : ∀ e, e ∈ t.all ↔ e ∈ s.1 ∨ e ∈ s.2
  inj : EdgesInj s.1


private theorem Agree.inj_live {t : Table KeccakState} {s} (h : Agree t s) : EdgesInj t.live :=
  fun e he e' he' hc ↦ h.inj e ((h.live e).1 he) e' ((h.live e').1 he') hc

private theorem Agree.forward {t : Table KeccakState} {s} (h : Agree t s) (x : KeccakState) :
    forwardLookup t.live x = forwardLookup s.1 x := by
  refine Option.ext fun y ↦ ?_
  rw [forwardLookup_eq_some_iff_of_inj h.inj_live, forwardLookup_eq_some_iff_of_inj h.inj, h.live]

private theorem Agree.inverse {t : Table KeccakState} {s} (h : Agree t s) (y : KeccakState) :
    inverseLookup t.live y = inverseLookup s.1 y := by
  refine Option.ext fun x ↦ ?_
  rw [inverseLookup_eq_some_iff_of_inj h.inj_live, inverseLookup_eq_some_iff_of_inj h.inj, h.live]

private theorem resImpl_step {β : Type} (op : EdgeOp KeccakState) (t : Table KeccakState)
    (s : PermutationEdges KeccakState × PermutationEdges KeccakState) (h : Agree t s)
    {F : op.Answer × Table KeccakState → ProbComp β}
    {G : op.Answer × (PermutationEdges KeccakState × PermutationEdges KeccakState) → ProbComp β}
    (hFG : ∀ a t' s', Agree t' s' → F (a, t') =ᵈ G (a, s')) :
    (RpmVcv.idealImpl op).run t >>= F =ᵈ (resImpl op).run s >>= G := by
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · simp only [RpmVcv.idealImpl, resImpl, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
      bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun a ↦ hFG a t s h
  · simp only [RpmVcv.idealImpl, resImpl, lazyRandomPermutation, StateT.run_mk, h.forward]
    cases hx : forwardLookup s.1 x with
    | some y => simpa using hFG y t s h
    | none =>
      have hx' := fwdLookup_eq_none_iff.mp hx
      simp only [Functor.map_map, bind_map_left]
      have hm : ∀ y, y ∈ t.live.map Prod.snd ↔ y ∈ s.1.map Prod.snd := fun y ↦ by
        simp only [List.mem_map, h.live]
      refine ((uniformAvoiding_congr hm).bind_left _).trans
        (EvalDistEq.bind_congr_of_support _ fun y hy ↦ hFG _ _ _ ⟨fun e ↦ ?_, fun e ↦ ?_, ?_⟩)
      · show e ∈ (x, y) :: t.live ↔ _
        rw [List.mem_cons, h.live, List.mem_cons]
      · show e ∈ (x, y) :: t.all ↔ _
        rw [List.mem_cons, h.all, List.mem_cons, or_assoc]
      · exact h.inj.cons hx'
          (not_mem_of_mem_support_uniformAvoiding
            (freeCount_pos.mpr (h.inj.exists_not_mem_snd hx')) hy)
  · simp only [RpmVcv.idealImpl, resImpl, lazyRandomPermutation, StateT.run_mk, h.inverse]
    cases hy : inverseLookup s.1 y with
    | some x => simpa using hFG x t s h
    | none =>
      have hy' := invLookup_eq_none_iff.mp hy
      simp only [Functor.map_map, bind_map_left]
      have hm : ∀ x, x ∈ t.live.map Prod.fst ↔ x ∈ s.1.map Prod.fst := fun x ↦ by
        simp only [List.mem_map, h.live]
      refine ((uniformAvoiding_congr hm).bind_left _).trans
        (EvalDistEq.bind_congr_of_support _ fun x hx ↦ hFG _ _ _ ⟨fun e ↦ ?_, fun e ↦ ?_, ?_⟩)
      · show e ∈ (x, y) :: t.live ↔ _
        rw [List.mem_cons, h.live, List.mem_cons]
      · show e ∈ (x, y) :: t.all ↔ _
        rw [List.mem_cons, h.all, List.mem_cons, or_assoc]
      · exact h.inj.cons
          (not_mem_of_mem_support_uniformAvoiding
            (freeCount_pos.mpr (h.inj.exists_not_mem_fst hy')) hx) hy'
  · simp only [RpmVcv.idealImpl, resImpl, StateT.run_mk, bind_map_left]
    refine EvalDistEq.bind_right _ fun y ↦ hFG _ _ _ ⟨fun e ↦ ?_, fun e ↦ ?_, h.inj⟩
    · exact h.live e
    · show e ∈ (x, y) :: t.all ↔ _
      rw [List.mem_cons, h.all, List.mem_cons, or_left_comm]
  · have hany : ∀ p : KeccakState × KeccakState → Bool, t.live.any p = s.1.any p := fun p ↦ by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      simp only [h.live]
    have hb : t.blocked x y = (decide ((x, y) ∈ s.1 ∨ (x, y) ∈ s.2) &&
        s.1.any fun e ↦ decide (e ≠ (x, y) ∧ (e.1 = x ∨ e.2 = y))) := by
      rw [Table.blocked, hany]
      congr 1
      exact decide_eq_decide.mpr (h.all _)
    simp only [RpmVcv.idealImpl, resImpl, StateT.run_mk, hb]
    have hall : ∀ e, e ∈ (t.install x y).all ↔ e ∈ s.1 ∨ e ∈ s.2 := fun e ↦ by
      rw [Table.all_install, h.all]
    cases hB : (decide ((x, y) ∈ s.1 ∨ (x, y) ∈ s.2) &&
        s.1.any fun e ↦ decide (e ≠ (x, y) ∧ (e.1 = x ∨ e.2 = y)))
    · simp only [Bool.false_eq_true, ite_false, pure_bind, Bool.not_false]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false,
        decide_eq_true_eq, not_and, not_or] at hB
      by_cases hr : (x, y) ∈ s.2
      · have hP : ∀ e ∈ s.1, e.1 = x ∨ e.2 = y → e = (x, y) := fun e he hc ↦ by
          by_contra hne
          rcases hB with hB | hB
          · exact hB.2 hr
          · rcases hc with hc | hc
            · exact (hB e he hne).1 hc
            · exact (hB e he hne).2 hc
        by_cases hc : (s.1.any fun e ↦ decide (e.1 = x ∨ e.2 = y)) = true
        · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
          have hxy : (x, y) ∈ s.1 := hP e he (by simpa using hce) ▸ he
          simp only [hr, ite_true, programEdges, hc]
          refine hFG _ _ _ ⟨fun e ↦ ?_, hall, h.inj⟩
          rw [Table.mem_live_install, h.live]
          exact ⟨fun h' ↦ h'.elim id fun h'' ↦ h''.1 ▸ hxy, .inl⟩
        · simp only [Bool.not_eq_true] at hc
          simp only [hr, ite_true, programEdges, hc, Bool.false_eq_true, ite_false]
          have hc' := List.any_eq_false.mp hc
          refine hFG _ _ _ ⟨fun e ↦ ?_, fun e ↦ ?_, h.inj.cons ?_ ?_⟩
          · rw [Table.mem_live_install, h.live, List.mem_cons, h.all]
            exact ⟨fun h' ↦ h'.elim .inr fun h'' ↦ .inl h''.1, fun h' ↦ h'.elim
              (fun h'' ↦ .inr ⟨h'', .inr hr⟩) .inl⟩
          · rw [hall, List.mem_cons]
            exact ⟨fun h' ↦ h'.elim (.inl ∘ .inr) .inr, fun h' ↦ h'.elim
              (fun h'' ↦ h''.elim (fun h3 ↦ .inr (h3 ▸ hr)) .inl) .inr⟩
          · simp only [List.mem_map, not_exists, not_and]
            exact fun e he hx ↦ hc' e he (by simp [hx])
          · simp only [List.mem_map, not_exists, not_and]
            exact fun e he hy ↦ hc' e he (by simp [hy])
      · simp only [hr, ite_false]
        refine hFG _ _ _ ⟨fun e ↦ ?_, fun e ↦ by rw [hall], h.inj⟩
        rw [Table.mem_live_install, h.live, h.all]
        exact ⟨fun h' ↦ h'.elim id fun h'' ↦ h''.1 ▸ h''.2.resolve_right hr, .inl⟩
    · simp only [ite_true, pure_bind, Bool.not_true]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hB
      obtain ⟨-, e, he, hce⟩ := hB
      have hp : (if (x, y) ∈ s.2 then programEdges x y s.1 else s.1) = s.1 := by
        split_ifs
        · simp only [programEdges]
          rw [ite_eq_left (List.any_eq_true.mpr ⟨e, he, by simpa using hce.2⟩)]
        · rfl
      rw [hp]
      exact hFG _ _ _ h

private theorem idealRun_evalDistEq {α : Type} (g : ZkComp α) :
    ∀ (t : Table KeccakState) (s : PermutationEdges KeccakState × PermutationEdges KeccakState),
      Agree t s → (simulateQ RpmVcv.idealImpl g).run' t =ᵈ (simulateQ resImpl g).run' s := by
  induction g using OracleComp.inductionOn with
  | pure a => intro t s _; simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
              exact EvalDistEq.rfl
  | query_bind op k ih =>
    intro t s h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run'_eq, StateT.run_bind, map_bind]
    exact resImpl_step op t s h fun a t' s' h' ↦ by simpa only [StateT.run'_eq] using ih a t' s' h'

/-- **The ideal game on the live and reserved edges.** -/
private theorem idealGame_evalDistEq_res {α : Type} (g : ZkComp α) :
    idealGame g =ᵈ (simulateQ resImpl g).run' ([], []) :=
  idealRun_evalDistEq g [] ([], []) ⟨fun _ ↦ by simp [Table.live], fun _ ↦ by simp [Table.all],
    fun _ h ↦ by simp at h⟩

/-- A run of a game on the live and reserved edges. -/
private noncomputable abbrev resRun {α : Type} (g : ZkComp α)
    (s : PermutationEdges KeccakState × PermutationEdges KeccakState) :
    ProbComp (α × (PermutationEdges KeccakState × PermutationEdges KeccakState)) :=
  (simulateQ resImpl g).run s

private theorem resRun_bind {α β : Type} (g : ZkComp α) (f : α → ZkComp β)
    (s : PermutationEdges KeccakState × PermutationEdges KeccakState) :
    resRun (g >>= f) s = resRun g s >>= fun z ↦ resRun (f z.1) z.2 := by
  simp only [resRun, simulateQ_bind, StateT.run_bind]

/-- **A computation of the model leaves the reserved edges**, and its run on the live edges is the
run of the programmable model. -/
private theorem resRun_toZkComp {α : Type} (c : Rpm.Comp α) (E R : PermutationEdges KeccakState) :
    resRun (toZkComp c) (E, R) = (fun z ↦ (z.1, z.2, R)) <$> progRun c.toProgrammingComp E := by
  induction c generalizing E with
  | pure a => simp [resRun, progRun, toZkComp, toProgOracle, Rpm.Comp.toProgrammingComp]
  | query q k ih =>
    have h1 : toZkComp (Rpm.Free.query q k) = zkOfQuery q >>= fun r ↦ toZkComp (k r) := rfl
    have h2 : Rpm.Comp.toProgrammingComp (Rpm.Free.query q k) =
        Rpm.Free.ask (Rpm.ProgrammingQuery.model q) >>= fun r ↦
          Rpm.Comp.toProgrammingComp (k r) := rfl
    rw [h1, h2, resRun_bind, progRun_bind, map_bind]
    have h3 : resRun (zkOfQuery q) (E, R) = (fun z ↦ (z.1, z.2, R)) <$>
        progRun (Rpm.Free.ask (Rpm.ProgrammingQuery.model q)) E := by
      rcases q with n | x | y <;>
        simp [resRun, progRun, zkOfQuery, zkAsk, resImpl, progImpl, toProgOracle, Rpm.Free.ask] <;>
        rfl
    rw [h3, bind_map_left]
    exact bind_congr fun z ↦ ih z.1 z.2

private theorem swap_evalDistEq {ρ α γ : Type} (P : ProbComp ρ) (X : ProbComp α)
    (F : ρ → α → ProbComp γ) :
    (do let I ← P; let a ← X; F I a) =ᵈ (do let a ← X; let I ← P; F I a) := by
  let : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap P X F)

/-- **A computation over a permutation in any monad that commutes with monad morphisms.** -/
private def Natural {α : Type}
    (F : ∀ {m : Type → Type} [Monad m], (KeccakState → m KeccakState) → m α) : Prop :=
  ∀ {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {β}, m β → n β), (∀ {β} (a : β), φ (pure a) = pure a) →
    (∀ {β γ} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun a ↦ φ (f a)) →
    ∀ π : KeccakState → m KeccakState, φ (F π) = F fun x ↦ φ (π x)

private theorem resRun_natural {α : Type}
    {F : ∀ {m : Type → Type} [Monad m], (KeccakState → m KeccakState) → m α} (hF : Natural F)
    (E R : PermutationEdges KeccakState) :
    resRun (F zkCall) (E, R) = (fun z ↦ (z.1, z.2, R)) <$> progRun (F progCall) E := by
  have h1 : F zkCall = toZkComp (F Rpm.queryPermutation) := by
    rw [hF toZkComp (fun _ ↦ rfl) toZkComp_bind]
    congr 1
  have h2 : F progCall = Rpm.Comp.toProgrammingComp (F Rpm.queryPermutation) :=
    (hF Rpm.Comp.toProgrammingComp (fun _ ↦ rfl)
      (fun x f ↦ Rpm.Free.interp_bind _ x f) Rpm.queryPermutation).symm
  rw [h1, h2, resRun_toZkComp]

/-- The input of the call of Keccak-f on `block` from `state`. -/
private def absorbBlockInput (state : KeccakState) (block : List UInt8) : KeccakState :=
  Id.run (absorbBlockWith pure state block)

/-- **The edges of the calls of Keccak-256** of `data` from `state` (`absorbWith`, `b` whole
blocks), oldest first, with the outputs `ys` of the calls before the last and `z` of the last. -/
private def chainEdges : ℕ → KeccakState → List UInt8 → List KeccakState → KeccakState →
    List (KeccakState × KeccakState)
  | 0, state, data, _, z => [(absorbBlockInput state (padBlock data), z)]
  | _ + 1, _, _, [], _ => []
  | b + 1, state, data, y :: ys, z =>
    (absorbBlockInput state (data.take rate), y) :: chainEdges b y (data.drop rate) ys z

/-- `b` uniform states. -/
private noncomputable def interDraws : ℕ → ProbComp (List KeccakState)
  | 0 => pure []
  | b + 1 => do
    let y ← $ᵗ KeccakState
    let ys ← interDraws b
    pure (y :: ys)

private theorem resRun_map {α β : Type} (f : α → β) (g : ZkComp α)
    (s : PermutationEdges KeccakState × PermutationEdges KeccakState) :
    resRun (f <$> g) s = (fun z ↦ (f z.1, z.2)) <$> resRun g s := by
  simp only [resRun, simulateQ_map, StateT.run_map]

private theorem resRun_reserve (x : KeccakState) (E R : PermutationEdges KeccakState) :
    resRun (zkAsk (.reserve x)) (E, R) = (fun y ↦ (y, E, (x, y) :: R)) <$> ($ᵗ KeccakState) := by
  simp [resRun, zkAsk, resImpl]

/-- **The tree calls of Keccak-256** draw a uniform state for each call and record each edge. -/
private theorem resRun_absorbWith : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8)
    (l R : PermutationEdges KeccakState) (E : PermutationEdges KeccakState),
    resRun ((absorbWith reserveLogged b st d).run l) (E, R) = (do
      let ys ← interDraws b
      let z ← $ᵗ KeccakState
      pure ((z, (chainEdges b st d ys z).reverse ++ l), (E, (chainEdges b st d ys z).reverse ++ R)))
  | 0, st, d, l, R, E => by
    simp [absorbWith, absorbBlockWith, run_reserveLogged, resRun, zkAsk, resImpl, interDraws,
      chainEdges, absorbBlockInput]
  | b + 1, st, d, l, R, E => by
    have hx : absorbBlockWith reserveLogged st (d.take rate) =
        reserveLogged (absorbBlockInput st (d.take rate)) := rfl
    rw [absorbWith, StateT.run_bind, hx, run_reserveLogged, resRun_bind, resRun_map,
      resRun_reserve, Functor.map_map, bind_map_left, interDraws]
    simp only [bind_assoc, pure_bind, resRun_absorbWith b]
    refine bind_congr fun y ↦ bind_congr fun ys ↦ bind_congr fun z ↦ ?_
    simp only [chainEdges, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- The outputs of the calls of a leaf hash of `b` whole blocks, those before the last and the
last. -/
private noncomputable def chainDraws (b : ℕ) : ProbComp (List KeccakState × KeccakState) := do
  let ys ← interDraws b
  let z ← $ᵗ KeccakState
  pure (ys, z)

/-- The edges of a leaf hash of `data` from the zero state, newest first, as `reserveLogged` logs
them. -/
private def leafLog (data : List UInt8) (w : List KeccakState × KeccakState) :
    List (KeccakState × KeccakState) :=
  (chainEdges (data.length / rate) (Vector.replicate 25 0) data w.1 w.2).reverse

private theorem resRun_pure {α : Type} (a : α)
    (s : PermutationEdges KeccakState × PermutationEdges KeccakState) :
    resRun (pure a) s = pure (a, s) := by
  simp [resRun]

private theorem resRun_keccak (d : List UInt8) (E R : PermutationEdges KeccakState) :
    resRun ((keccak256With reserveLogged d).run []) (E, R) = (do
      let w ← chainDraws (d.length / rate)
      pure ((Compile.Rom.laneDigest w.2, leafLog d w), E, leafLog d w ++ R)) := by
  simp only [KeccakHash.keccak256With, StateT.run_bind, StateT.run_pure, resRun_bind,
    resRun_absorbWith,
    bind_assoc, pure_bind, resRun_pure, chainDraws, leafLog, List.append_nil,
    Compile.Rom.laneDigest]

private theorem resRun_mapM {γ δ : Type} (f : ℕ → ZkComp γ) (D : ℕ → ProbComp δ)
    (g : ℕ → δ → γ) (h : ℕ → δ → PermutationEdges KeccakState) (E : PermutationEdges KeccakState)
    (hf : ∀ i R, resRun (f i) (E, R) = (do let w ← D i; pure (g i w, E, h i w ++ R))) :
    ∀ (l : List ℕ) (R : PermutationEdges KeccakState), resRun (l.mapM f) (E, R) = (do
      let ws ← l.mapM D
      pure (l.zipWith g ws, E, (l.zipWith h ws).reverse.flatten ++ R))
  | [], R => by simp [resRun_pure]
  | i :: l, R => by
    simp only [List.mapM_cons, resRun_bind, hf, bind_assoc, pure_bind, resRun_mapM f D g h E hf l,
      resRun_pure, List.zipWith_cons_cons, List.reverse_cons, List.flatten_append,
      List.flatten_singleton, List.append_assoc]

private theorem natural_levelsM (k : ℕ) (level : Array Digest256) :
    Natural (fun {m} [Monad m] π ↦ levelsM (m := m) π k level) :=
  fun φ hp hb π ↦ levelsM_natural φ hp hb π k level

/-- **A tree of tree calls** draws a uniform state for each call of each leaf hash, records each
edge, and gives the levels on the digests of the last states. -/
private theorem resRun_reservedTree (height : ℕ) (word : Word)
    (E R : PermutationEdges KeccakState) :
    resRun (reservedTree height word) (E, R) = (do
      let ws ← (List.range (2 ^ height)).mapM fun v ↦
        chainDraws (((word v).flatMap K.toBytes).length / rate)
      let logs := (List.range (2 ^ height)).zipWith
        (fun v w ↦ leafLog ((word v).flatMap K.toBytes) w) ws
      let z ← progRun (levelsM progCall height
        ((List.range (2 ^ height)).zipWith (fun _ w ↦ Compile.Rom.laneDigest w.2) ws).toArray) E
      pure ((⟨height, word, z.1.toArray⟩, logs), z.2, logs.reverse.flatten ++ R)) := by
  simp only [reservedTree, resRun_bind, resRun_mapM _ _
    (fun v w ↦ (Compile.Rom.laneDigest w.2, leafLog ((word v).flatMap K.toBytes) w))
    (fun v w ↦ leafLog ((word v).flatMap K.toBytes) w) E (fun i R ↦ resRun_keccak _ E R),
    bind_assoc, pure_bind]
  refine bind_congr fun ws ↦ ?_
  rw [resRun_natural (natural_levelsM _ _), bind_map_left]
  simp only [resRun_pure, List.map_zipWith]

/-- The outputs before the last call of each leaf hash of a tree, the draws that its installation
reads. -/
private noncomputable def pendTree (height : ℕ) (word : Word) :
    ProbComp (List (List KeccakState)) :=
  (List.range (2 ^ height)).mapM fun v ↦ interDraws (((word v).flatMap K.toBytes).length / rate)

private theorem mapM_pair_evalDistEq {α β : Type} (A : ℕ → ProbComp α) (B : ProbComp β) :
    ∀ l : List ℕ, (l.mapM fun v ↦ do let a ← A v; let b ← B; pure (a, b)) =ᵈ
      (do let bs ← l.mapM fun _ ↦ B; let as ← l.mapM A; pure (as.zip bs))
  | [] => by simp only [List.mapM_nil, pure_bind, List.zip_nil_left]; exact EvalDistEq.rfl
  | v :: l => by
    simp only [List.mapM_cons, bind_assoc, pure_bind, List.zip_cons_cons]
    refine EvalDistEq.trans (my := do
        let a ← A v; let b ← B; let bs ← l.mapM fun _ ↦ B; let as ← l.mapM A
        pure ((a, b) :: as.zip bs))
      (EvalDistEq.bind_right _ fun a ↦ EvalDistEq.bind_right _ fun b ↦ by
        simpa only [bind_assoc, pure_bind] using
          (mapM_pair_evalDistEq A B l).bind_left fun rest ↦ pure ((a, b) :: rest)) ?_
    exact (swap_evalDistEq _ _ _).trans
      (EvalDistEq.bind_right _ fun b ↦ swap_evalDistEq _ _ _)

private theorem mapM_congr_evalDistEq {α β : Type} {f g : α → ProbComp β}
    (h : ∀ a, f a =ᵈ g a) : ∀ l : List α, l.mapM f =ᵈ l.mapM g
  | [] => EvalDistEq.rfl
  | a :: l => by
    simp only [List.mapM_cons]
    exact (h a).bind fun b ↦ (mapM_congr_evalDistEq h l).bind fun _ ↦ EvalDistEq.rfl

private theorem mapM_const {α β : Type} (B : ProbComp β) :
    ∀ l : List α, (l.mapM fun _ ↦ B) = (List.replicate l.length ()).mapM fun _ ↦ B
  | [] => rfl
  | a :: l => by simp only [List.mapM_cons, List.length_cons, List.replicate_succ, mapM_const B l]

private theorem uniformAvoiding_nil {S : Type} [DecidableEq S] [Fintype S] [SampleableType S]
    [Inhabited S] : uniformAvoiding ([] : List S) =ᵈ $ᵗ S := by
  refine EvalDistEq.of_forall_prEvent_eq fun p ↦ ?_
  classical
  rw [prEvent_uniformAvoiding ⟨default, List.not_mem_nil⟩, SampleableType.prEvent_uniformSample]
  simp

private theorem toProbComp_draws (N : ℕ) {α : Type} (D : Rpm.Coins α) :
    (draws N D).toProbComp = (List.replicate N ()).mapM fun _ ↦ D.toProbComp := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [toProbComp_draws_succ, ih, List.replicate_succ, List.mapM_cons]
    simp only [map_eq_bind_pure_comp, Function.comp_def]

/-- **The labels of a tree are uniform states.** -/
private theorem toProbComp_labels (N : ℕ) :
    (draws N (Rpm.freshState [])).toProbComp =ᵈ (List.range N).mapM fun _ ↦ $ᵗ KeccakState := by
  rw [toProbComp_draws, mapM_const ($ᵗ KeccakState), List.length_range]
  exact mapM_congr_evalDistEq (fun _ ↦ (Rpm.toProbComp_freshState []).trans uniformAvoiding_nil) _

/-- The edges after the programmings of `es` in order. -/
private def programAll (es : List (KeccakState × KeccakState)) (E : PermutationEdges KeccakState) :
    PermutationEdges KeccakState :=
  es.foldl (fun E e ↦ programEdges e.1 e.2 E) E

/-- **An installation of recorded edges is their programming**, the reserved edges kept. -/
private theorem resRun_installs (es : List (KeccakState × KeccakState))
    (E R : PermutationEdges KeccakState) (h : es ⊆ R) :
    resRun (es.forM fun (x, y) ↦ discard (zkAsk (.install x y))) (E, R) =
      pure ((), programAll es E, R) := by
  induction es generalizing E with
  | nil => simp [resRun, programAll]
  | cons e es ih =>
    obtain ⟨x, y⟩ := e
    have hxy : (x, y) ∈ R := h List.mem_cons_self
    have h1 : resRun (discard (zkAsk (.install x y))) (E, R) =
        pure ((), programEdges x y E, R) := by
      simp [resRun, zkAsk, resImpl, hxy, discard, Functor.mapConst]
    change resRun (discard (zkAsk (.install x y)) >>= fun _ ↦ es.forM _) (E, R) = _
    rw [resRun_bind, h1, pure_bind, ih _ fun a ha ↦ h (List.mem_cons_of_mem _ ha)]
    rfl

private theorem progRun_program (x y : KeccakState) (E : PermutationEdges KeccakState) :
    progRun (Rpm.Free.ask (Rpm.ProgrammingQuery.program x y)) E =
      pure ((), programEdges x y E) := by
  simp [progRun, toProgOracle, progImpl, Rpm.Free.ask, programEdges]

private theorem freshState_evalDistEq : (Rpm.freshState []).toProbComp =ᵈ $ᵗ KeccakState :=
  (Rpm.toProbComp_freshState []).trans uniformAvoiding_nil

/-- **A labelled leaf draws the outputs before its last call** and programs its calls. -/
private theorem progRun_labelLeaf (label : KeccakState) :
    ∀ (b : ℕ) (st : KeccakState) (d : List UInt8) (E : PermutationEdges KeccakState),
      progRun (labelLeaf label b st d) E =ᵈ
        (do let ys ← interDraws b; pure ((), programAll (chainEdges b st d ys label) E))
  | 0, st, d, E => by
    simp only [labelLeaf, interDraws, pure_bind, chainEdges, programAll,
      List.foldl_cons, List.foldl_nil, absorbBlockInput]
    exact EvalDistEq.rfl
  | b + 1, st, d, E => by
    simp only [labelLeaf, progRun_bind, progRun_coins, bind_map_left, interDraws, bind_assoc]
    refine freshState_evalDistEq.bind fun y ↦ ?_
    rw [progRun_program, pure_bind]
    simpa only [pure_bind, chainEdges, programAll, List.foldl_cons, absorbBlockInput] using
      progRun_labelLeaf label b y _ _

private theorem length_of_mem_support_mapM {α β : Type} (D : α → ProbComp β) :
    ∀ (xs : List α) (ys : List β), ys ∈ support (xs.mapM D) → ys.length = xs.length
  | [], ys, h => by simpa using h
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at h
    obtain ⟨_, _, zs, hzs, rfl⟩ := h
    simp [length_of_mem_support_mapM D xs zs hzs]

/-- **One draw of a list of draws taken out first.** -/
private theorem mapM_extract {α β : Type} (D : α → ProbComp β) :
    ∀ (xs : List α) (j : ℕ) (hj : j < xs.length),
      xs.mapM D =ᵈ (do let a ← D xs[j]; let ys ← xs.mapM D; pure (ys.set j a))
  | x :: xs, 0, _ => by
    simp only [List.mapM_cons, List.getElem_cons_zero, bind_assoc, pure_bind, List.set_cons_zero]
    exact EvalDistEq.bind_right _ fun a ↦ (EvalDistEq.bind_const _ _).symm
  | x :: xs, j + 1, hj => by
    simp only [List.mapM_cons, List.getElem_cons_succ, bind_assoc, pure_bind, List.set_cons_succ]
    refine (EvalDistEq.bind_right _ fun b ↦
      (mapM_extract D xs j (by simpa using hj)).bind_left _).trans ?_
    simp only [bind_assoc, pure_bind]
    exact swap_evalDistEq _ _ _

/-- The programming of leaf `v` of a tree with the outputs `ys` before its last call. -/
private def leafPrograms (word : Word) (labels : List KeccakState) (ys : List KeccakState) (v : ℕ)
    (E : PermutationEdges KeccakState) : PermutationEdges KeccakState :=
  programAll (chainEdges (((word v).flatMap K.toBytes).length / rate) (Vector.replicate 25 0)
    ((word v).flatMap K.toBytes) ys (labels.getD v (Vector.replicate 25 0))) E

/-- **The installation of leaves with the outputs drawn at the commitment is the programming with
the outputs drawn at the query**, for distinct leaves. -/
private theorem extract_labelLeaves (height : ℕ) (word : Word) (labels : List KeccakState) :
    ∀ (L : List ℕ), L.Nodup → (∀ v ∈ L, v < 2 ^ height) → ∀ E : PermutationEdges KeccakState,
      (do
        let I ← pendTree height word
        pure ((), L.foldl (fun E v ↦ leafPrograms word labels (I.getD v []) v E) E)) =ᵈ
      progRun (L.forM fun v ↦ labelLeaf (labels.getD v (Vector.replicate 25 0))
        (((word v).flatMap K.toBytes).length / rate) (Vector.replicate 25 0)
        ((word v).flatMap K.toBytes)) E
  | [], _, _, E => by
    simp only [List.foldl_nil]
    refine (EvalDistEq.bind_const _ _).trans ?_
    simp only [progRun, List.getD_eq_getElem?_getD, List.length_flatMap, List.forM_eq_forM,
      List.forM_nil, Rpm.Free.pure_def]
    exact EvalDistEq.rfl
  | v :: L, hnd, hb, E => by
    have hv := hb v List.mem_cons_self
    have hx := mapM_extract (fun v ↦ interDraws (((word v).flatMap K.toBytes).length / rate))
      (List.range (2 ^ height)) v (by simpa using hv)
    simp only [List.getElem_range] at hx
    refine ((hx.bind_left _).trans ?_).trans (EvalDistEq.symm (my := do
        let a ← interDraws (((word v).flatMap K.toBytes).length / rate)
        progRun (L.forM fun v ↦ labelLeaf (labels.getD v (Vector.replicate 25 0))
          (((word v).flatMap K.toBytes).length / rate) (Vector.replicate 25 0)
          ((word v).flatMap K.toBytes)) (leafPrograms word labels a v E)) ?_)
    · simp only [bind_assoc, pure_bind, List.foldl_cons]
      refine EvalDistEq.bind_right _ fun a ↦ ?_
      refine EvalDistEq.trans ?_ (extract_labelLeaves height word labels L
        (List.nodup_cons.mp hnd).2 (fun w hw ↦ hb w (List.mem_cons_of_mem _ hw))
        (leafPrograms word labels a v E))
      refine EvalDistEq.bind_congr_of_support _ fun ys hys ↦ ?_
      have hlen := length_of_mem_support_mapM _ _ ys hys
      rw [List.length_range] at hlen
      have hself : (ys.set v a).getD v [] = a := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
      rw [hself, List.foldl_ext _ _ _ fun E' w hw ↦ ?_]
      have hne : v ≠ w := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hw)
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
    · rw [show ∀ f : ℕ → Rpm.ProgrammingComp PUnit, (v :: L).forM f = f v >>= fun _ ↦ L.forM f
        from fun _ ↦ rfl, progRun_bind]
      refine ((progRun_labelLeaf _ _ _ _ _).bind_left _).trans ?_
      simp only [bind_assoc, pure_bind, leafPrograms]
      exact EvalDistEq.rfl

/-- **The queries of a stock program `P` open the commitments `q`, `q + 1`, … in order**, each
once. -/
private def StockSeq {α : Type} : ℕ → VerifierProgram α → Prop
  | _, .ret _ => True
  | _, .fail => True
  | q, .read k => ∀ x, StockSeq q (k x)
  | q, .sample k => ∀ c, StockSeq q (k c)
  | q, .grind _ k => StockSeq q k
  | q, .commit _ _ _ k => StockSeq q k
  | q, .query i _ k => i = q ∧ ∀ rows, StockSeq (q + 1) (k rows)

/-- A stock program with no query. -/
private def StockNoOpening {α : Type} (P : VerifierProgram α) : Prop := ∀ q, StockSeq q P

private theorem stockSeq_bind_left {α γ : Type} {P : VerifierProgram α} {f : α → VerifierProgram γ}
    {q : ℕ} (h : StockNoOpening P) (hf : ∀ a, StockSeq q (f a)) : StockSeq q (P >>= f) := by
  show StockSeq q (P.bind f)
  induction P with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x fun q' ↦ h q' x
  | sample k ih => exact fun c ↦ ih c fun q' ↦ h q' c
  | grind b k ih => exact ih fun q' ↦ h q'
  | commit ht w r k ih => exact ih fun q' ↦ h q'
  | query i ps k ih => exact absurd ((h q).1.symm.trans (h (q + 1)).1) (by omega)

private theorem stockNoOpening_bind {α γ : Type} {P : VerifierProgram α} {f : α → VerifierProgram γ}
    (h : StockNoOpening P) (hf : ∀ a, StockNoOpening (f a)) : StockNoOpening (P >>= f) :=
  fun _ ↦ stockSeq_bind_left h fun a ↦ hf a _

private theorem stockNoOpening_ret {α : Type} (a : α) : StockNoOpening (VerifierProgram.ret a) :=
  fun _ ↦ trivial

private theorem stockNoOpening_readScalars : ∀ n : ℕ, StockNoOpening (VerifierProgram.readScalars n)
  | 0 => stockNoOpening_ret _
  | n + 1 => stockNoOpening_bind (fun _ _ ↦ trivial) fun _ ↦
      stockNoOpening_bind (stockNoOpening_readScalars n) fun _ ↦ stockNoOpening_ret _

private theorem stockNoOpening_sampleChallenges :
    ∀ n : ℕ, StockNoOpening (VerifierProgram.sampleChallenges n)
  | 0 => stockNoOpening_ret _
  | n + 1 => stockNoOpening_bind (fun _ _ ↦ trivial) fun _ ↦
      stockNoOpening_bind (stockNoOpening_sampleChallenges n) fun _ ↦ stockNoOpening_ret _

private theorem stockNoOpening_grind (bits : ℕ) :
    StockNoOpening (VerifierProgram.grindProofOfWork bits) := by
  rw [grindProofOfWork_eq]
  split <;> exact fun _ ↦ trivial

private theorem stockNoOpening_require (c : Prop) [Decidable c] :
    StockNoOpening (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> exact fun _ ↦ trivial

private theorem stockNoOpening_sumcheck (count : ℕ) : ∀ (l : List (Option E)) (c : E),
    StockNoOpening (sumcheck c count l)
  | [], _ => stockNoOpening_ret _
  | e :: l, c => by
    refine stockNoOpening_bind ?_ fun _ ↦ stockNoOpening_bind (fun _ _ ↦ trivial) fun _ ↦
      stockNoOpening_bind (stockNoOpening_sumcheck count l _) fun _ ↦ stockNoOpening_ret _
    cases e
    · exact stockNoOpening_bind (fun _ _ ↦ trivial) fun _ ↦
        stockNoOpening_bind (stockNoOpening_readScalars _) fun _ ↦ stockNoOpening_ret _
    · exact stockNoOpening_bind (stockNoOpening_readScalars _) fun _ ↦ stockNoOpening_ret _

private theorem stockNoOpening_sampleQueriesAux (depth : ℕ) : ∀ fuel remaining : ℕ,
    StockNoOpening (sampleQueriesAux depth fuel remaining)
  | 0, _ => stockNoOpening_ret _
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · exact stockNoOpening_ret _
    · exact stockNoOpening_bind (fun _ _ ↦ trivial) fun _ ↦
        stockNoOpening_bind (stockNoOpening_sampleQueriesAux depth fuel _) fun _ ↦
          stockNoOpening_ret _

/-- **The queries of `P` open the commitments `q`, `q + 1`, … in order**, each once. -/
private def Seq {α : Type} : ℕ → PcsProgram α → Prop
  | _, .ret _ => True
  | _, .fail => True
  | q, .read k => ∀ x, Seq q (k x)
  | q, .sample k => ∀ c, Seq q (k c)
  | q, .grind _ k => Seq q k
  | q, .commit _ _ _ k => Seq q k
  | q, .query i _ _ k => i = q ∧ ∀ rows, Seq (q + 1) (k rows)

/-- A program with no query. -/
private def NoOpening {α : Type} (P : PcsProgram α) : Prop := ∀ q, Seq q P

/-- **The queries of `P` open the commitments `q`, …, `q' - 1` in order**, each once, and `P`
returns after them. -/
private def SeqTo {α : Type} : ℕ → ℕ → PcsProgram α → Prop
  | q, q', .ret _ => q = q'
  | _, _, .fail => True
  | q, q', .read k => ∀ x, SeqTo q q' (k x)
  | q, q', .sample k => ∀ c, SeqTo q q' (k c)
  | q, q', .grind _ k => SeqTo q q' k
  | q, q', .commit _ _ _ k => SeqTo q q' k
  | q, q', .query i _ _ k => i = q ∧ ∀ rows, SeqTo (q + 1) q' (k rows)

private theorem seq_bind_seqTo {α γ : Type} {f : α → PcsProgram γ} {q' : ℕ}
    (hf : ∀ a, Seq q' (f a)) : ∀ {P : PcsProgram α} {q : ℕ}, SeqTo q q' P → Seq q (P >>= f)
  | .ret a, _, h => by subst h; exact hf a
  | .fail, _, _ => trivial
  | .read _, _, h => fun x ↦ seq_bind_seqTo hf (h x)
  | .sample _, _, h => fun c ↦ seq_bind_seqTo hf (h c)
  | .grind _ k, _, h => seq_bind_seqTo (P := k) hf h
  | .commit _ _ _ k, _, h => seq_bind_seqTo (P := k) hf h
  | .query _ _ _ _, _, h => ⟨h.1, fun rows ↦ seq_bind_seqTo hf (h.2 rows)⟩

private theorem seqTo_bind {α γ : Type} {f : α → PcsProgram γ} {q' q'' : ℕ}
    (hf : ∀ a, SeqTo q' q'' (f a)) :
    ∀ {P : PcsProgram α} {q : ℕ}, SeqTo q q' P → SeqTo q q'' (P >>= f)
  | .ret a, _, h => by subst h; exact hf a
  | .fail, _, _ => trivial
  | .read _, _, h => fun x ↦ seqTo_bind hf (h x)
  | .sample _, _, h => fun c ↦ seqTo_bind hf (h c)
  | .grind _ k, _, h => seqTo_bind (P := k) hf h
  | .commit _ _ _ k, _, h => seqTo_bind (P := k) hf h
  | .query _ _ _ _, _, h => ⟨h.1, fun rows ↦ seqTo_bind hf (h.2 rows)⟩

private theorem seqTo_bind_of {α γ : Type} {P : PcsProgram α} {f : α → PcsProgram γ}
    {q q' q'' : ℕ} (h : SeqTo q q' P) (hf : ∀ a, SeqTo q' q'' (f a)) : SeqTo q q'' (P >>= f) :=
  seqTo_bind hf h

private theorem seqTo_of_noOpening {α : Type} :
    ∀ {P : PcsProgram α} (q : ℕ), NoOpening P → SeqTo q q P
  | .ret _, _, _ => rfl
  | .fail, _, _ => trivial
  | .read _, q, h => fun x ↦ seqTo_of_noOpening q fun q' ↦ h q' x
  | .sample _, q, h => fun c ↦ seqTo_of_noOpening q fun q' ↦ h q' c
  | .grind _ k, q, h => seqTo_of_noOpening (P := k) q fun q' ↦ h q'
  | .commit _ _ _ k, q, h => seqTo_of_noOpening (P := k) q fun q' ↦ h q'
  | .query _ _ _ _, q, h => absurd ((h q).1.symm.trans (h (q + 1)).1) (by omega)

private theorem seq_bind_left {α γ : Type} {P : PcsProgram α} {f : α → PcsProgram γ}
    {q : ℕ} (h : NoOpening P) (hf : ∀ a, Seq q (f a)) : Seq q (P >>= f) :=
  seq_bind_seqTo hf (seqTo_of_noOpening q h)

private theorem seq_bind_right {α γ : Type} {f : α → PcsProgram γ}
    (hf : ∀ a, NoOpening (f a)) :
    ∀ {P : PcsProgram α} {q : ℕ}, Seq q P → Seq q (P >>= f)
  | .ret a, q, _ => hf a q
  | .fail, _, _ => trivial
  | .read _, _, h => fun x ↦ seq_bind_right hf (h x)
  | .sample _, _, h => fun c ↦ seq_bind_right hf (h c)
  | .grind _ k, _, h => seq_bind_right (P := k) hf h
  | .commit _ _ _ k, _, h => seq_bind_right (P := k) hf h
  | .query _ _ _ _, _, h => ⟨h.1, fun rows ↦ seq_bind_right hf (h.2 rows)⟩

private theorem noOpening_bind {α γ : Type} {P : PcsProgram α} {f : α → PcsProgram γ}
    (h : NoOpening P) (hf : ∀ a, NoOpening (f a)) : NoOpening (P >>= f) :=
  fun _ ↦ seq_bind_left h fun a ↦ hf a _

private theorem noOpening_ret {α : Type} (a : α) : NoOpening (PcsProgram.ret a) :=
  fun _ ↦ trivial

/-- **A stock program with no query** is a program with no query. -/
private theorem noOpening_lift {α : Type} :
    ∀ {V : VerifierProgram α}, StockNoOpening V → NoOpening (PcsProgram.lift V)
  | .ret _, _ => fun _ ↦ trivial
  | .fail, _ => fun _ ↦ trivial
  | .read _, h => fun q x ↦ noOpening_lift (fun q' ↦ h q' x) q
  | .sample _, h => fun q c ↦ noOpening_lift (fun q' ↦ h q' c) q
  | .grind _ k, h => fun q ↦ noOpening_lift (V := k) (fun q' ↦ h q') q
  | .commit _ _ _ k, h => fun q ↦ noOpening_lift (V := k) (fun q' ↦ h q') q
  | .query _ _ _, h => absurd ((h 0).1.symm.trans (h 1).1) (by omega)

/-- The rounds of a level open no commitment. -/
private theorem noOpening_rounds (level : Level) (claimOf : E → Model.Claim) :
    NoOpening (Model.rounds level claimOf) := by
  unfold Model.rounds
  exact noOpening_bind (noOpening_lift fun _ _ ↦ trivial) fun _ ↦
    noOpening_bind (noOpening_lift fun _ _ ↦ trivial) fun _ ↦
    noOpening_bind (noOpening_lift (stockNoOpening_sumcheck _ _ _)) fun ⟨_, _⟩ ↦ noOpening_ret _

/-- **A code switch opens the commitment `index` once** and returns. -/
private theorem seqTo_codeSwitch (index : ℕ) (level next : Level) (folded : Model.Folded) :
    SeqTo index (index + 1) (Model.codeSwitch index level next folded) := by
  unfold Model.codeSwitch
  exact seqTo_bind_of (seqTo_of_noOpening _ (noOpening_lift fun _ ↦ trivial)) fun _ ↦
    seqTo_bind_of (seqTo_of_noOpening _ (noOpening_lift (stockNoOpening_sampleChallenges _)))
      fun _ ↦
    seqTo_bind_of (seqTo_of_noOpening _ (noOpening_lift (stockNoOpening_sampleChallenges _)))
      fun _ ↦
    seqTo_bind_of (seqTo_of_noOpening _ (noOpening_lift fun _ _ ↦ trivial)) fun _ ↦
    seqTo_bind_of (seqTo_of_noOpening _ (noOpening_lift (stockNoOpening_grind _))) fun _ ↦
    seqTo_bind_of (seqTo_of_noOpening _ (noOpening_lift (stockNoOpening_sampleQueriesAux _ _ _)))
      fun _ ↦
    seqTo_bind_of (seqTo_of_noOpening _ (noOpening_lift fun _ _ ↦ trivial)) fun _ ↦
    ⟨rfl, fun _ ↦ rfl⟩

/-- **`whirLevels` opens the commitment of each level once, in order.** -/
private theorem seq_whirLevels :
    ∀ (index : ℕ) (levels : List Level) (claimOf : E → Model.Claim),
      Seq index (Model.whirLevels index levels claimOf)
  | _, [], _ => by unfold Model.whirLevels; trivial
  | index, [level], claimOf => by
    rw [Model.whirLevels]
    refine seq_bind_left (noOpening_rounds level claimOf) fun _ ↦
      seq_bind_right (fun _ ↦ noOpening_ret _) ?_
    unfold Model.baseCase
    exact seq_bind_left (noOpening_lift fun _ _ ↦ trivial) fun _ ↦
      seq_bind_left (noOpening_lift fun _ _ ↦ trivial) fun _ ↦
      seq_bind_left (noOpening_lift (stockNoOpening_readScalars _)) fun _ ↦
      seq_bind_left (noOpening_lift (stockNoOpening_grind _)) fun _ ↦
      seq_bind_left (noOpening_lift (stockNoOpening_sampleQueriesAux _ _ _)) fun _ ↦
      seq_bind_left (noOpening_lift (stockNoOpening_sumcheck _ _ _)) fun ⟨_, _⟩ ↦
      seq_bind_left (noOpening_lift (stockNoOpening_require _)) fun _ ↦ ⟨rfl, fun _ ↦ trivial⟩
  | index, level :: next :: more, claimOf => by
    rw [Model.whirLevels]
    exact seq_bind_left (noOpening_rounds level claimOf) fun folded ↦
      seq_bind_seqTo (fun _ ↦ seq_bind_right (fun _ ↦ noOpening_ret _)
        (seq_whirLevels (index + 1) (next :: more) _))
        (seqTo_codeSwitch index level next folded)

/-- **Draws in front move past a step that keeps the reserved edges.** -/
private theorem pend_lift {ρ α γ : Type} (P : ProbComp ρ) (R : ρ → PermutationEdges KeccakState)
    (X : ZkComp α) (Y : ProbComp (α × PermutationEdges KeccakState))
    (E : PermutationEdges KeccakState)
    (hX : ∀ R0, resRun X (E, R0) = (fun z ↦ (z.1, z.2, R0)) <$> Y)
    (F : ρ → α × (PermutationEdges KeccakState × PermutationEdges KeccakState) → ProbComp γ)
    (G : α × PermutationEdges KeccakState → ProbComp γ)
    (h : ∀ a E', (do let I ← P; F I (a, E', R I)) =ᵈ G (a, E')) :
    (do let I ← P; resRun X (E, R I) >>= F I) =ᵈ Y >>= G := by
  simp only [hX, bind_map_left]
  exact (swap_evalDistEq P _ _).trans (EvalDistEq.bind_right _ fun z ↦ h z.1 z.2)

/-- **Draws in front move past a draw of coins**, which keeps the edges. -/
private theorem pend_coins {ρ α γ : Type} (P : ProbComp ρ) (R : ρ → PermutationEdges KeccakState)
    (c : Rpm.Coins α) (E : PermutationEdges KeccakState)
    (F : ρ → α × (PermutationEdges KeccakState × PermutationEdges KeccakState) → ProbComp γ)
    (G : α → ProbComp γ) (h : ∀ a, (do let I ← P; F I (a, E, R I)) =ᵈ G a) :
    (do let I ← P; resRun (toZkComp c.toComp) (E, R I) >>= F I) =ᵈ c.toProbComp >>= G := by
  simp only [resRun_toZkComp, progRun_coins, Functor.map_map, bind_map_left]
  exact (swap_evalDistEq _ _ _).trans (EvalDistEq.bind_right _ h)

private theorem pend_const {ρ γ : Type} (P : ProbComp ρ) {F : ρ → ProbComp γ} {G : ProbComp γ}
    (h : ∀ I, F I =ᵈ G) : (do let I ← P; F I) =ᵈ G :=
  (EvalDistEq.bind_right _ h).trans (EvalDistEq.bind_const _ _)

private theorem natural_oodPointsWith (shape : Shape) (root : Digest256) :
    Natural (fun {m} [Monad m] π ↦ oodPointsWith (M := m) π shape root) :=
  fun φ hp hb π ↦ oodPointsWith_natural φ hp hb π shape root

private theorem natural_claimSeedWith (shape : Shape)
    (commitment : Commitment) (claim : PcsClaim shape.n) :
    Natural (fun {m} [Monad m] π ↦ claimSeedWith (M := m) π shape commitment claim) :=
  fun φ hp hb π ↦ claimSeedWith_natural φ hp hb π shape commitment claim

private theorem natural_run {α : Type} (P : PcsProgram α) (s : VerifierProgramState) :
    Natural (fun {m} [Monad m] π ↦ LeanPcs.run (M := m) π P s) :=
  fun φ hp hb π ↦ run_natural φ hp hb π P s

private theorem natural_absorb (sp : Sponge) (x : E) (t : ℕ) :
    Natural (fun {m} [Monad m] π ↦ Compile.absorb (m := m) π sp x t) :=
  fun φ hp hb π ↦ absorb_natural φ hp hb π sp x t

private theorem natural_squeeze (sp : Sponge) :
    Natural (fun {m} [Monad m] π ↦ squeeze (m := m) π sp) :=
  fun φ hp hb π ↦ squeeze_natural φ hp hb π sp

private theorem natural_absorbNonce (sp : Sponge) (nonce : E) :
    Natural (fun {m} [Monad m] π ↦ absorbNonce (m := m) π sp nonce) :=
  fun φ hp hb π ↦ absorbNonce_natural φ hp hb π sp nonce

private theorem natural_findNonceM (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    Natural (fun {m} [Monad m] π ↦ findNonceM (m := m) π bits sp fuel) :=
  fun φ hp hb π ↦ findNonceM_natural φ hp hb π bits sp fuel

/-- **A query installs the opened leaves of its tree**, a programming when each edge is recorded. -/
private theorem resRun_zkInstall (height : ℕ) (logs : List (List (KeccakState × KeccakState)))
    (ps : List ℕ) (E R : PermutationEdges KeccakState)
    (h : ∀ v ∈ (ps.map (· % 2 ^ height)).eraseDups, logs.getD v [] ⊆ R) :
    resRun (zkInstall height logs ps) (E, R) = pure ((),
      (ps.map (· % 2 ^ height)).eraseDups.foldl (fun E v ↦ programAll (logs.getD v []).reverse E) E,
      R) := by
  unfold zkInstall
  generalize (ps.map (· % 2 ^ height)).eraseDups = L at h ⊢
  induction L generalizing E with
  | nil => simp [resRun]
  | cons v L ih =>
    change resRun (_ >>= fun _ ↦ L.forM _) (E, R) = _
    rw [resRun_bind, resRun_installs _ _ _ fun e he ↦ h v List.mem_cons_self
      (List.mem_reverse.mp he), pure_bind, ih _ fun w hw ↦ h w (List.mem_cons_of_mem _ hw)]
    rfl

/-- The pending draws of the trees from `q` on. -/
private noncomputable def pend (cs : List ((Tree × List KeccakState) × ℕ)) (q : ℕ) :
    ProbComp (List (List (List KeccakState))) :=
  (cs.drop q).mapM fun e ↦ pendTree e.1.1.height e.1.1.word

/-- **The tree of the real game** of a tree of labels, with the outputs `I` before the last call of
each leaf. -/
private def leftEntry (e : (Tree × List KeccakState) × ℕ) (I : List (List KeccakState)) :
    (Tree × List (List (KeccakState × KeccakState))) × ℕ :=
  ((e.1.1, (List.range (2 ^ e.1.1.height)).map fun v ↦
    leafLog ((e.1.1.word v).flatMap K.toBytes) (I.getD v [], e.1.2.getD v (Vector.replicate 25 0))),
    e.2)

/-- The trees of the real game, those queried before `q` and then the pending ones. -/
private def leftCs (done : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ))
    (cs : List ((Tree × List KeccakState) × ℕ)) (q : ℕ) (Is : List (List (List KeccakState))) :
    List ((Tree × List (List (KeccakState × KeccakState))) × ℕ) :=
  done ++ (cs.drop q).zipWith leftEntry Is

/-- The pending trees record each edge of their leaves. -/
private def Covered (cs : List ((Tree × List KeccakState) × ℕ)) (q : ℕ)
    (R : List (List (List KeccakState)) → PermutationEdges KeccakState) : Prop :=
  ∀ Is ∈ support (pend cs q), ∀ e ∈ (cs.drop q).zipWith leftEntry Is, ∀ l ∈ e.1.2, l ⊆ R Is

private theorem seq_verifyWhir (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (oodPoints : List E × List E) :
    Seq 0 (Model.verifyWhir shape commitment claim oodPoints) := by
  unfold Model.verifyWhir
  split
  · trivial
  · exact seq_whirLevels 0 _ _

private theorem pend_append (cs : List ((Tree × List KeccakState) × ℕ))
    (e : (Tree × List KeccakState) × ℕ) {q : ℕ} (hq : q ≤ cs.length) :
    pend (cs ++ [e]) q = (do
      let Is ← pend cs q
      let I ← pendTree e.1.1.height e.1.1.word
      pure (Is ++ [I])) := by
  simp [pend, List.drop_append_of_le_length hq, List.mapM_append]

private theorem leftCs_append (done : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ))
    (cs : List ((Tree × List KeccakState) × ℕ)) (e : (Tree × List KeccakState) × ℕ) {q : ℕ}
    (hq : q ≤ cs.length) (Is : List (List (List KeccakState))) (I : List (List KeccakState))
    (hIs : Is.length = (cs.drop q).length) :
    leftCs done (cs ++ [e]) q (Is ++ [I]) = leftCs done cs q Is ++ [leftEntry e I] := by
  simp [leftCs, List.drop_append_of_le_length hq, List.zipWith_append hIs.symm]

private theorem map_range_getD {X : Type} (l : List X) (d : X) {N : ℕ} (h : l.length = N) :
    (List.range N).map (fun v ↦ l.getD v d) = l := by
  refine List.ext_getElem (by simp [h]) fun v h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, h, h1]

/-- **The tree calls of a tree are its labels and, apart, the outputs before the last calls.** -/
private theorem chainDraws_tree (height : ℕ) (word : Word) :
    (List.range (2 ^ height)).mapM (fun v ↦ chainDraws (((word v).flatMap K.toBytes).length / rate))
      =ᵈ (do
        let zs ← (List.range (2 ^ height)).mapM fun _ ↦ $ᵗ KeccakState
        let I ← pendTree height word
        pure ((List.range (2 ^ height)).map fun v ↦
          (I.getD v [], zs.getD v (Vector.replicate 25 0)))) := by
  refine (mapM_pair_evalDistEq _ _ _).trans (EvalDistEq.bind_congr_of_support _ fun zs hzs ↦
    EvalDistEq.bind_congr_of_support _ fun I hI ↦ ?_)
  have h1 := length_of_mem_support_mapM _ _ zs hzs
  have h2 := length_of_mem_support_mapM _ _ I hI
  rw [List.length_range] at h1 h2
  rw [← map_range_getD (I.zip zs) ([], Vector.replicate 25 0) (N := 2 ^ height) (by simp [h1, h2]),
    List.map_congr_left fun v hv ↦ ?_]
  have hv' : v < 2 ^ height := List.mem_range.mp hv
  simp [List.getD_eq_getElem?_getD, hv', h1, h2]

private theorem bind_pair {α β γ : Type} (A : ProbComp α) (B : ProbComp β)
    (K : α → β → ProbComp γ) :
    (do let a ← A; let b ← B; K a b) =
      (do let p ← (do let a ← A; let b ← B; pure (a, b)); K p.1 p.2) := by
  simp only [bind_assoc, pure_bind]

private theorem nodup_eraseDups (l : List ℕ) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp, ih _ (h ▸ ?_) _ rfl⟩
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- **The run of the real game in the ideal game is the run of labels.** The tree calls of a leaf
are uniform states, drawn in front until the query of their tree, whose installation is the
programming of the labelled leaf. -/
private theorem zkRunFrom_evalDistEq (stop : List E → Bool) (fuel : ℕ) {α β γ : Type}
    (P : PcsProgram α) :
    ∀ (q : ℕ), Seq q P → ∀ (S : Option (Script β)) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List KeccakState) × ℕ))
      (done : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)),
      done.length = q → q ≤ cs.length → ∀ (E : PermutationEdges KeccakState)
      (R : List (List (List KeccakState)) → PermutationEdges KeccakState), Covered cs q R →
      ∀ (Kl : Option Bytes × (PermutationEdges KeccakState × PermutationEdges KeccakState) →
          ProbComp γ) (Kr : Option Bytes × PermutationEdges KeccakState → ProbComp γ),
      (∀ b E' R', Kl (b, E', R') =ᵈ Kr (b, E')) →
      (do
        let Is ← pend cs q
        resRun (zkRunFrom stop fuel P S sp samples (leftCs done cs q Is)) (E, R Is) >>= Kl) =ᵈ
        (progRun (labelRunFrom stop fuel P S sp samples cs) E >>= Kr) := by
  induction P with
  | ret a =>
    intro q _ S sp samples cs done _ _ E R _ Kl Kr hK
    simp only [zkRunFrom, labelRunFrom, resRun_pure, progRun_pure, pure_bind]
    exact pend_const _ fun _ ↦ hK _ _ _
  | fail =>
    intro q _ S sp samples cs done _ _ E R _ Kl Kr hK
    simp only [zkRunFrom, labelRunFrom, resRun_pure, progRun_pure, pure_bind]
    exact pend_const _ fun _ ↦ hK _ _ _
  | read k ih =>
    intro q hP S sp samples cs done hq hcs E R hR Kl Kr hK
    simp only [zkRunFrom, labelRunFrom, resRun_bind, progRun_bind, bind_assoc, resRun_pure,
      progRun_pure, pure_bind]
    exact pend_lift _ _ _ _ E (resRun_natural (natural_absorb _ _ _) E) _ _ fun sp' E' ↦
      ih _ q (hP _) _ sp' samples cs done hq hcs E' R hR _ _ fun b E'' R' ↦ hK _ E'' R'
  | sample k ih =>
    intro q hP S sp samples cs done hq hcs E R hR Kl Kr hK
    simp only [zkRunFrom, labelRunFrom, resRun_bind, progRun_bind, bind_assoc]
    refine pend_lift _ _ _ _ E (resRun_natural (natural_squeeze _) E) _ _ fun r E' ↦ ?_
    split
    · simp only [resRun_pure, progRun_pure, pure_bind]
      exact pend_const _ fun _ ↦ hK _ _ _
    · dsimp only
      exact ih r.1 q (hP r.1) _ r.2 (samples ++ [r.1]) cs done hq hcs E' R hR Kl Kr hK
  | grind bits k ih =>
    intro q hP S sp samples cs done hq hcs E R hR Kl Kr hK
    simp only [zkRunFrom, labelRunFrom, resRun_bind, progRun_bind, bind_assoc]
    refine pend_lift _ _ _ _ E (resRun_natural (natural_findNonceM _ _ _) E) _ _ fun n E' ↦ ?_
    rcases n with _ | n
    · simp only [resRun_pure, progRun_pure, pure_bind]
      exact pend_const _ fun _ ↦ hK _ _ _
    · simp only [resRun_bind, progRun_bind, bind_assoc, resRun_pure, progRun_pure, pure_bind]
      refine pend_lift _ _ _ _ E' (resRun_natural (natural_absorbNonce _ _) E') _ _ fun r E'' ↦ ?_
      exact ih q hP (Script.afterGrind S) r.2 samples cs done hq hcs E'' R hR _ _
        fun b E3 R' ↦ hK _ E3 R'
  | commit ht w row k ih =>
    intro q hP S sp samples cs done hq hcs E R hR Kl Kr hK
    simp only [zkRunFrom, labelRunFrom, resRun_bind, progRun_bind, bind_assoc, resRun_reservedTree,
      resRun_pure, progRun_pure, pure_bind, progRun_coins, bind_map_left]
    refine (swap_evalDistEq _ _ _).trans (((chainDraws_tree ht (Script.wordOf S)).bind_left _).trans
      (EvalDistEq.trans ?_ ((toProbComp_labels _).bind_left _).symm))
    simp only [bind_assoc, pure_bind, List.zipWith_map_right, List.zipWith_self]
    refine EvalDistEq.bind_congr_of_support _ fun zs hzs ↦ ?_
    have hzl := length_of_mem_support_mapM _ _ zs hzs
    rw [List.length_range] at hzl
    conv_rhs => rw [← map_range_getD zs (Vector.replicate 25 0) hzl, List.map_map]
    refine (EvalDistEq.bind_right _ fun _ ↦ swap_evalDistEq _ _ _).trans
      ((swap_evalDistEq _ _ _).trans (EvalDistEq.bind_right _ fun z ↦ ?_))
    refine (swap_evalDistEq _ _ _).trans ?_
    rw [bind_pair]
    refine pend_lift _ _ _ _ z.2 (resRun_natural (natural_absorb _ _ _) z.2) _ _ fun sp0 E0 ↦ ?_
    refine pend_lift _ _ _ _ E0 (resRun_natural (natural_absorb _ _ _) E0) _ _ fun sp1 E1 ↦ ?_
    dsimp only
    set L0 := (List.range (2 ^ ht)).map fun v ↦ zs.getD v (Vector.replicate 25 0)
    set tr : Tree := ⟨ht, Script.wordOf S, z.1.toArray⟩
    set newLogs : List (List KeccakState) → List (List (KeccakState × KeccakState)) := fun I ↦
      (List.range (2 ^ ht)).map fun a ↦ leafLog ((Script.wordOf S a).flatMap K.toBytes)
        (I.getD a [], zs.getD a (Vector.replicate 25 0))
    have hL0 : ∀ a < 2 ^ ht,
        L0.getD a (Vector.replicate 25 0) = zs.getD a (Vector.replicate 25 0) :=
      fun a ha ↦ by simp [L0, List.getD_eq_getElem?_getD, ha]
    have hentry : ∀ I, leftEntry ((tr, L0), row) I = ((tr, newLogs I), row) := fun I ↦ by
      simp only [leftEntry, newLogs, tr, Prod.mk.injEq, and_true, true_and]
      exact List.map_congr_left fun a ha ↦ by rw [hL0 a (List.mem_range.mp ha)]
    have hsupp : ∀ Is' ∈ support (pend (cs ++ [((tr, L0), row)]) q), ∃ Is ∈ support (pend cs q),
        ∃ I ∈ support (pendTree ht (Script.wordOf S)), Is' = Is ++ [I] := fun Is' h ↦ by
      rw [pend_append _ _ hcs] at h
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at h
      obtain ⟨Is, hIs, I, hI, rfl⟩ := h
      exact ⟨Is, hIs, I, hI, rfl⟩
    have hlenIs : ∀ Is ∈ support (pend cs q), Is.length = (cs.drop q).length := fun Is h ↦
      length_of_mem_support_mapM _ _ Is h
    have hIH := ih q hP (Script.afterCommit S) sp1 samples (cs ++ [((tr, L0), row)]) done hq
      (by simp only [List.length_append, List.length_singleton]; omega) E1
      (fun Is' ↦ (newLogs (Is'.getLastD [])).reverse.flatten ++ R Is'.dropLast) ?_
      (fun x ↦ Kl (Option.map (fun x ↦ digestBytes tr.root ++ x) x.1, x.2))
      (fun x ↦ Kr (Option.map (fun x ↦ digestBytes tr.root ++ x) x.1, x.2))
      fun b E' R' ↦ hK _ E' R'
    · rw [pend_append _ _ hcs] at hIH
      refine EvalDistEq.trans ?_ hIH
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_congr_of_support _ fun Is hIs ↦ EvalDistEq.bind_right _ fun I ↦ ?_
      rw [leftCs_append _ _ _ hcs _ _ (hlenIs Is hIs), List.dropLast_concat, List.getLastD_concat,
        hentry]
    · intro Is' hIs' en hen l hl
      obtain ⟨Is, hIs, I, hI, rfl⟩ := hsupp Is' hIs'
      rw [List.drop_append_of_le_length hcs, List.zipWith_append (hlenIs Is hIs).symm,
        List.mem_append] at hen
      simp only [List.dropLast_concat, List.getLastD_concat]
      rcases hen with hen | hen
      · exact List.subset_append_of_subset_right _ (hR Is hIs en hen l hl)
      · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_singleton] at hen
        rw [hen, hentry] at hl
        refine List.subset_append_of_subset_left _ fun x hx ↦ ?_
        exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mpr hl, hx⟩
  | query i ps f k ih =>
    intro q hP S sp samples cs done hq hcs E R hR Kl Kr hK
    obtain ⟨rfl, hk⟩ := hP
    have hget : cs[i]? = (cs.drop i)[0]? := by simp
    rcases hd : cs.drop i with _ | ⟨⟨⟨tree, labels⟩, row⟩, rest⟩
    · have hl : ∀ Is, (leftCs done cs i Is)[i]? = none := fun Is ↦ by
        simp [leftCs, hd, hq]
      simp only [pend, hd, List.mapM_nil, pure_bind, zkRunFrom, labelRunFrom, hl, hget,
        List.getElem?_nil, resRun_pure, progRun_pure]
      exact hK _ _ _
    · have hl : ∀ I0 Irest, (leftCs done cs i (I0 :: Irest))[i]? =
          some (leftEntry ((tree, labels), row) I0) := fun I0 Irest ↦ by
        simp [leftCs, hd, hq]
      simp only [pend, hd, List.mapM_cons, bind_assoc, pure_bind, zkRunFrom, labelRunFrom, hl,
        hget, List.getElem?_cons_zero, leftEntry, resRun_bind, progRun_bind, resRun_pure,
        progRun_pure]
      have hd' : cs.drop (i + 1) = rest := by rw [← List.tail_drop, hd]; rfl
      have hlen : i + 1 ≤ cs.length := by
        have := congrArg List.length hd
        simp only [List.length_drop, List.length_cons] at this
        omega
      set L := (ps.map (· % 2 ^ tree.height)).eraseDups
      set logs : List (List KeccakState) → List (List (KeccakState × KeccakState)) := fun I0 ↦
        (List.range (2 ^ tree.height)).map fun v ↦ leafLog ((tree.word v).flatMap K.toBytes)
          (I0.getD v [], labels.getD v (Vector.replicate 25 0))
      have hL : ∀ v ∈ L, v < 2 ^ tree.height := fun v hv ↦ by
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hv)
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hlog : ∀ I0, ∀ v ∈ L, (logs I0).getD v [] = leafLog ((tree.word v).flatMap K.toBytes)
          (I0.getD v [], labels.getD v (Vector.replicate 25 0)) := fun I0 v hv ↦ by
        simp [logs, List.getD_eq_getElem?_getD, hL v hv]
      have hsupp : ∀ I0 ∈ support (pendTree tree.height tree.word),
          ∀ Irest ∈ support (rest.mapM fun e ↦ pendTree e.1.1.height e.1.1.word),
          I0 :: Irest ∈ support (pend cs i) := fun I0 h0 Irest h1 ↦ by
        simp only [pend, hd, List.mapM_cons, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff, exists_prop]
        exact ⟨I0, h0, Irest, h1, rfl⟩
      set rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      set opening :=
        ({ tree with word := fun q ↦ (tree.word q).take row } : Tree).openingBytes row ps
      refine EvalDistEq.trans (my := do
          let I0 ← pendTree tree.height tree.word
          progRun (labelRunFrom stop fuel (k rows) (Script.afterQuery rows S) sp samples cs)
            (L.foldl (fun E v ↦ leafPrograms tree.word labels (I0.getD v []) v E) E) >>= fun x ↦
            Kr (Option.map (fun x ↦ x ++ opening) x.1, x.2)) ?_ ?_
      · refine EvalDistEq.bind_congr_of_support _ fun I0 hI0 ↦ ?_
        refine EvalDistEq.trans (my := do
            let Irest ← rest.mapM fun (e : (Tree × List KeccakState) × ℕ) ↦
              pendTree e.1.1.height e.1.1.word
            resRun (zkRunFrom stop fuel (k rows) (Script.afterQuery rows S) sp samples
              (leftCs (done ++ [leftEntry ((tree, labels), row) I0]) cs (i + 1) Irest))
              (L.foldl (fun E v ↦ leafPrograms tree.word labels (I0.getD v []) v E) E,
                R (I0 :: Irest)) >>= fun x ↦
              Kl (Option.map (fun x ↦ x ++ opening) x.1, x.2)) ?_ ?_
        · refine EvalDistEq.bind_congr_of_support _ fun Irest hIrest ↦ ?_
          have hcov : ∀ v ∈ L, (logs I0).getD v [] ⊆ R (I0 :: Irest) := fun v hv ↦
            hR _ (hsupp I0 hI0 Irest hIrest) (leftEntry ((tree, labels), row) I0)
              (by simp [hd]) _ (by
                rw [hlog I0 v hv]
                exact List.mem_map.mpr ⟨v, List.mem_range.mpr (hL v hv), rfl⟩)
          rw [resRun_zkInstall _ _ _ _ _ hcov, pure_bind]
          have e1 : leftCs done cs i (I0 :: Irest) =
              leftCs (done ++ [leftEntry ((tree, labels), row) I0]) cs (i + 1) Irest := by
            simp [leftCs, hd, hd']
          have e2 : L.foldl (fun E v ↦ programAll ((logs I0).getD v []).reverse E) E =
              L.foldl (fun E v ↦ leafPrograms tree.word labels (I0.getD v []) v E) E :=
            List.foldl_ext _ _ _ fun E' v hv ↦ by
              rw [hlog I0 v hv, leafLog, List.reverse_reverse, leafPrograms]
          rw [e1, e2]
        · have := ih rows (i + 1) (hk rows) (Script.afterQuery rows S) sp samples cs
            (done ++ [leftEntry ((tree, labels), row) I0]) (by simp [hq]) hlen
            (L.foldl (fun E v ↦ leafPrograms tree.word labels (I0.getD v []) v E) E)
            (fun Irest ↦ R (I0 :: Irest)) (fun Irest hIrest e he l hl ↦ hR _
              (hsupp I0 hI0 Irest (by simpa [pend, hd'] using hIrest)) e
              (by rw [hd]; exact List.mem_cons_of_mem _ (by simpa [hd'] using he)) l hl)
            (fun x ↦ Kl (Option.map (fun x ↦ x ++ opening) x.1, x.2))
            (fun x ↦ Kr (Option.map (fun x ↦ x ++ opening) x.1, x.2))
            fun b E' R' ↦ hK _ E' R'
          simpa only [pend, hd'] using this
      · refine EvalDistEq.trans ?_ ((extract_labelLeaves tree.height tree.word labels L
          (nodup_eraseDups _) hL E).bind_left _)
        simp only [bind_assoc, pure_bind]
        exact EvalDistEq.rfl

/-- **The labels' commitment** of the words: the tree on the labels of the leaves of level `0`,
then the two out-of-domain values of the words at the points of its root. -/
private noncomputable def commitL (shape : Shape)
    (words : Vector K (2 ^ shape.n)) : Rpm.ProgrammingComp (Option (Commitment × LabelState)) :=
  if shape.Valid then
    match Model.zkLevels shape.n shape.logInvRate with
    | [] => pure none
    | first :: _ => do
      let labels ← (draws (2 ^ first.logDomain) (Rpm.freshState [])).toComp.toProgrammingComp
      let levels ← levelsM progCall first.logDomain (labels.map Compile.Rom.laneDigest).toArray
      let root := (⟨first.logDomain, fun _ ↦ [], levels.toArray⟩ : Tree).root
      let (z0, z1) ← oodPointsWith progCall shape root
      let f := words.toList.map ofK
      return some (⟨root, multilinearEval f z0, multilinearEval f z1⟩, ⟨labels, levels⟩)
  else pure none

/-- **The labels' opening with the honest coins** `r` and `coins`: `labelOpenOn` after its draws
of the coins, on the words. -/
private noncomputable def openL (shape : Shape)
    (words : Vector K (2 ^ shape.n)) (s : LabelState) (commitment : Commitment)
    (r : LaneRandomness K) (coins : List SwitchRandomness) (claim : PcsClaim shape.n) :
    Rpm.ProgrammingComp (Option Proof) :=
  if shape.Valid then
    match Model.zkLevels shape.n shape.logInvRate with
    | [] => pure none
    | levels@(first :: _) => do
      let (z0, z1) ← oodPointsWith progCall shape commitment.root
      let claims := [(claim.point.toList, claim.value), (z0, commitment.oodValues.1),
        (z1, commitment.oodValues.2)]
      let lanes := Model.Prover.levelLanes first words.toArray r
      let codes := lanes.map fun lane ↦ Model.Prover.encode first (lane.map ofK)
      let tree : Tree := ⟨first.logDomain, Model.Prover.firstWord codes, s.levels.toArray⟩
      let seed ← claimSeedWith progCall shape commitment claim
      let verifier := Model.verifyWhir shape commitment claim (z0, z1)
      let prover := Model.Prover.proveWhir levels lanes claims coins
      match ← labelRunFrom (badBetas levels) (2 ^ 25) verifier (some prover) ⟨seed, [], none⟩ []
          [((tree, s.labels), shape.lanes)] with
      | none => pure none
      | some proof =>
        let roots := [(commitment.root, first.logDomain, shape.lanes, shape.lanes)]
        match ← LeanPcs.run progCall verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
        | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
        | none => pure none
  else pure none

/-- **The hybrid on the words with the honest coins**, the order of draws of `realZkGame`. -/
private noncomputable def coinsExperiment
    (adversary : ZeroKnowledgeAdversary) : Rpm.ProgrammingComp Bool := do
  let (⟨choice, _⟩, state) ← adversary.chooseWords.toProgrammingComp
  let r ← (Model.Prover.sampleCommitRandomness choice.shape).toComp.toProgrammingComp
  let commit ← commitL choice.shape choice.words
  let (point, state) ← (adversary.choosePoint choice state (commit.map (·.1))).toProgrammingComp
  let proof ← match commit with
    | none => pure none
    | some (commitment, s) => do
      let coins ← (Model.Prover.sampleProveRandomness choice.shape).toComp.toProgrammingComp
      openL choice.shape choice.words s commitment r coins (choice.claimAt point)
  (adversary.distinguish state proof).toProgrammingComp

/-- **The run of the real game from the tree of the commitment** is the run of labels, the outputs
before the last call of each leaf drawn in front. -/
private theorem zkRunFrom_top (stop : List E → Bool) (fuel : ℕ) {α β γ : Type}
    (P : PcsProgram α) (hP : Seq 0 P) (S : Option (Script β)) (sp : Sponge)
    (samples : List E) (tree : Tree) (zs : List KeccakState) (row : ℕ)
    (E R : PermutationEdges KeccakState)
    (Kl : Option Bytes × (PermutationEdges KeccakState × PermutationEdges KeccakState) →
      ProbComp γ) (Kr : Option Bytes × PermutationEdges KeccakState → ProbComp γ)
    (hK : ∀ b E' R', Kl (b, E', R') =ᵈ Kr (b, E')) :
    (do
      let I ← pendTree tree.height tree.word
      let logs := (List.range (2 ^ tree.height)).map fun a ↦
        leafLog ((tree.word a).flatMap K.toBytes) (I.getD a [], zs.getD a (Vector.replicate 25 0))
      resRun (zkRunFrom stop fuel P S sp samples [((tree, logs), row)])
        (E, logs.reverse.flatten ++ R) >>= Kl) =ᵈ
      progRun (labelRunFrom stop fuel P S sp samples
        [((tree, (List.range (2 ^ tree.height)).map fun v ↦ zs.getD v (Vector.replicate 25 0)),
          row)]) E >>= Kr := by
  set L0 := (List.range (2 ^ tree.height)).map fun v ↦ zs.getD v (Vector.replicate 25 0)
  set logs : List (List KeccakState) → List (List (KeccakState × KeccakState)) := fun I ↦
    (List.range (2 ^ tree.height)).map fun a ↦
      leafLog ((tree.word a).flatMap K.toBytes) (I.getD a [], zs.getD a (Vector.replicate 25 0))
  have hentry : ∀ I, leftEntry ((tree, L0), row) I = ((tree, logs I), row) := fun I ↦ by
    simp only [leftEntry, logs, Prod.mk.injEq, and_true, true_and]
    exact List.map_congr_left fun a ha ↦ by
      simp [L0, List.getD_eq_getElem?_getD, List.mem_range.mp ha]
  have hpend : pend [((tree, L0), row)] 0 =
      (do let I ← pendTree tree.height tree.word; pure [I]) := by
    simp [pend]
  have h := zkRunFrom_evalDistEq stop fuel P 0 hP S sp samples [((tree, L0), row)] [] rfl
    (by simp) E (fun Is ↦ (logs (Is.headD [])).reverse.flatten ++ R) (fun Is hIs e he l hl ↦ by
      rw [hpend] at hIs
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hIs
      obtain ⟨I, -, rfl⟩ := hIs
      simp only [List.drop_zero, List.zipWith_cons_cons, List.zipWith_nil_left,
        List.mem_singleton] at he
      rw [he, hentry] at hl
      refine List.subset_append_of_subset_left _ fun x hx ↦ ?_
      exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mpr hl, hx⟩) Kl Kr hK
  rw [hpend] at h
  refine EvalDistEq.trans ?_ h
  simp only [bind_assoc, pure_bind, leftCs, List.drop_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.nil_append, hentry, List.headD_cons]
  exact EvalDistEq.rfl

/-- **A game and a computation of the programmable model with one law**, the reserved edges aside,
whatever follows them. -/
private def Sim {α : Type} (X : ZkComp α) (Y : Rpm.ProgrammingComp α) : Prop :=
  ∀ {γ : Type} (E R : PermutationEdges KeccakState)
    (Kl : α × (PermutationEdges KeccakState × PermutationEdges KeccakState) → ProbComp γ)
    (Kr : α × PermutationEdges KeccakState → ProbComp γ),
    (∀ a E' R', Kl (a, E', R') =ᵈ Kr (a, E')) → resRun X (E, R) >>= Kl =ᵈ progRun Y E >>= Kr

private theorem sim_lift {α : Type} {X : ZkComp α} {Y : Rpm.ProgrammingComp α}
    (h : ∀ E R, resRun X (E, R) = (fun z ↦ (z.1, z.2, R)) <$> progRun Y E) : Sim X Y :=
  fun E R _ _ hK ↦ by
    rw [h, bind_map_left]
    exact EvalDistEq.bind_right _ fun z ↦ hK _ _ _

private theorem sim_bind {α β : Type} {X : ZkComp α} {Y : Rpm.ProgrammingComp α}
    {f : α → ZkComp β} {g : α → Rpm.ProgrammingComp β} (h : Sim X Y) (hf : ∀ a, Sim (f a) (g a)) :
    Sim (X >>= f) (Y >>= g) := fun E R Kl Kr hK ↦ by
  rw [resRun_bind, progRun_bind, bind_assoc, bind_assoc]
  exact h E R _ _ fun a E' R' ↦ hf a E' R' Kl Kr hK

private theorem sim_toZkComp {α : Type} (c : Rpm.Comp α) : Sim (toZkComp c) c.toProgrammingComp :=
  sim_lift (resRun_toZkComp c)

private theorem sim_natural {α : Type}
    {F : ∀ {m : Type → Type} [Monad m], (KeccakState → m KeccakState) → m α} (hF : Natural F) :
    Sim (F zkCall) (F progCall) :=
  sim_lift (resRun_natural hF)

/-- **The real opening in the ideal game is the labels' opening** with the same coins, the leaves
of level `0` drawn in front. -/
private theorem pend_open {shape : Shape} (hvalid : shape.Valid)
    {level next : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: rest)
    (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) (commitment : Commitment) (treeLevels : List (Array Digest256))
    (tree : Tree) (htree : tree = ⟨level.logDomain, Model.Prover.firstWord
      ((Model.Prover.levelLanes level words.toArray r).map fun lane ↦
        Model.Prover.encode level (lane.map ofK)), treeLevels.toArray⟩)
    (zs : List KeccakState) (point : Vector E shape.n) (coins : List SwitchRandomness) {γ : Type}
    (E R : PermutationEdges KeccakState)
    (Kl : Option Proof × (PermutationEdges KeccakState × PermutationEdges KeccakState) →
      ProbComp γ) (Kr : Option Proof × PermutationEdges KeccakState → ProbComp γ)
    (hK : ∀ b E' R', Kl (b, E', R') =ᵈ Kr (b, E')) :
    (do
      let I ← pendTree tree.height tree.word
      let logs := (List.range (2 ^ tree.height)).map fun a ↦
        leafLog ((tree.word a).flatMap K.toBytes) (I.getD a [], zs.getD a (Vector.replicate 25 0))
      resRun (zkOpen ⟨words, r, commitment, tree⟩ logs point coins (2 ^ 25))
        (E, logs.reverse.flatten ++ R) >>= Kl) =ᵈ
      progRun (openL shape words
        ⟨(List.range (2 ^ tree.height)).map fun v ↦ zs.getD v (Vector.replicate 25 0), treeLevels⟩
        commitment r coins ⟨point, multilinearEval (words.toList.map ofK) point.toList⟩) E >>=
      Kr := by
  unfold zkOpen openL
  simp only [hvalid, ite_true, hl, resRun_bind, progRun_bind, bind_assoc, ← htree]
  refine pend_lift _ _ _ _ E (resRun_natural (natural_oodPointsWith _ _) E) _ _
    fun w E5 ↦ ?_
  refine pend_lift _ _ _ _ E5 (resRun_natural (natural_claimSeedWith _ _ _) E5) _ _
    fun seed E6 ↦ ?_
  simp only [Committed.claimAt]
  refine zkRunFrom_top _ _ _ (seq_verifyWhir _ _ _ _) _ _ _ tree zs _ E6 R _ _
    fun b E' R' ↦ ?_
  dsimp only
  rcases b with _ | proof
  · simp only [resRun_pure, progRun_pure, pure_bind]
    exact hK _ E' R'
  simp only [resRun_bind, progRun_bind, bind_assoc]
  refine sim_natural (natural_run _ _) E' R' _ _ fun res E'' R'' ↦ ?_
  rcases res with _ | ⟨betas, st⟩
  · simp only [resRun_pure, progRun_pure, pure_bind]
    exact hK _ E'' R''
  · simp only [resRun_pure, progRun_pure, pure_bind]
    exact hK _ E'' R''

/-- **The real game in the ideal game is the hybrid on the words with the honest coins.** -/
private theorem sim_realZkGame (adversary : ZeroKnowledgeAdversary) :
    Sim (realZkGame adversary) (coinsExperiment adversary) := by
  unfold realZkGame coinsExperiment
  refine sim_bind (sim_toZkComp _) fun ⟨⟨choice, hv⟩, state⟩ ↦ ?_
  refine sim_bind (sim_toZkComp _) fun r ↦ ?_
  obtain ⟨level, next, rest, hl⟩ := exists_zkLevels_cons hv
  unfold zkCommit commitL
  simp only [show choice.shape.Valid from hv, ite_true, hl]
  intro γ E R Kl Kr hK
  simp only [resRun_bind, progRun_bind, bind_assoc, resRun_reservedTree, pure_bind,
    progRun_coins, bind_map_left]
  refine ((chainDraws_tree _ _).bind_left _).trans
    (EvalDistEq.trans ?_ ((toProbComp_labels _).bind_left _).symm)
  simp only [bind_assoc, pure_bind, List.zipWith_map_right, List.zipWith_self]
  refine EvalDistEq.bind_congr_of_support _ fun zs hzs ↦ ?_
  have hzl := length_of_mem_support_mapM _ _ zs hzs
  rw [List.length_range] at hzl
  conv_rhs => rw [← map_range_getD zs (Vector.replicate 25 0) hzl, List.map_map]
  refine (swap_evalDistEq _ _ _).trans (EvalDistEq.bind_right _ fun z ↦ ?_)
  refine pend_lift _ _ _ _ z.2 (resRun_natural (natural_oodPointsWith _ _) z.2) _ _
    fun v E2 ↦ ?_
  dsimp only
  simp only [Option.map_some]
  refine pend_lift _ _ _ _ E2 (resRun_toZkComp _ E2 ·) _ _ fun pt E3 ↦ ?_
  dsimp only
  refine pend_coins _ _ _ E3 _ _ fun coins ↦ ?_
  dsimp only
  refine pend_open hv hl choice.words r _ z.1 _ rfl zs pt.1 coins E3 R _ _
    fun b E' R' ↦ ?_
  exact sim_toZkComp _ E' R' Kl Kr hK

private theorem length_levelsM (k : ℕ) : ∀ (level : Array Digest256)
    (E : PermutationEdges KeccakState), ∀ z ∈ support (progRun (levelsM progCall k level) E),
      z.1.length = k + 1 := by
  induction k with
  | zero =>
    intro level E z hz
    rw [show progRun (levelsM progCall 0 level) E = pure ([level], E) from rfl] at hz
    simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    simp [hz]
  | succ k ih =>
    intro level E z hz
    simp only [levelsM, progRun_bind, progRun_pure, support_bind, Set.mem_iUnion,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨a, -, b, hb, rfl⟩ := hz
    simp [ih _ _ _ hb]

private theorem root_eq {levels : List (Array Digest256)} {k : ℕ} (h : levels.length = k + 1) :
    (⟨k, fun _ ↦ [], levels.toArray⟩ : Tree).root =
      (levels.getLast?.map (·.getD 0 default)).getD default := by
  simp [Tree.root, List.getLast?_eq_getElem?, h]

/-- **The opening of the labels** on fixed words draws the honest coins and opens with them. -/
private theorem labelOpenOn_eq {shape : Shape} (hvalid : shape.Valid)
    {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) (s : LabelState) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    labelOpenOn shape (fun _ ↦ words) s commitment claim = (do
      let r ← (Model.Prover.sampleCommitRandomness shape).toComp.toProgrammingComp
      let coins ← (Model.Prover.sampleProveRandomness shape).toComp.toProgrammingComp
      openL shape words s commitment r coins claim) := by
  unfold labelOpenOn openL
  simp only [hvalid, ite_true, hl]
  rfl

/-- **The hybrid on the words has the law of the hybrid with the honest coins.** -/
private theorem wordsExperiment_evalDistEq
    (adversary : ZeroKnowledgeAdversary) :
    progRun (wordsExperiment adversary) [] =ᵈ
      progRun (coinsExperiment adversary) [] := by
  unfold wordsExperiment coinsExperiment
  simp only [progRun_bind]
  refine EvalDistEq.bind_congr_of_support _ fun w₁ _ ↦ ?_
  rcases w₁ with ⟨⟨⟨choice, hv⟩, state⟩, E₁⟩
  obtain ⟨level, next, rest, hl⟩ := exists_zkLevels_cons hv
  unfold labelRoot commitL
  simp only [show choice.shape.Valid from hv, ite_true, hl, toProgrammingComp_oodPointsWith,
    labelOpenOn_eq hv hl, progRun_bind, progRun_coins, bind_map_left, bind_assoc, progRun_pure,
    pure_bind, Option.map_some]
  refine EvalDistEq.trans ?_ (EvalDistEq.symm ((swap_evalDistEq _ _ _).trans
    (EvalDistEq.bind_right _ fun x ↦ (swap_evalDistEq _ _ _).trans
      (EvalDistEq.bind_right _ fun x₁ ↦ (swap_evalDistEq _ _ _).trans
        (EvalDistEq.bind_right _ fun x₂ ↦ swap_evalDistEq _ _ _)))))
  refine EvalDistEq.bind_right _ fun labels ↦ ?_
  refine EvalDistEq.bind_congr_of_support _ fun x₁ hx₁ ↦ ?_
  rw [root_eq (length_levelsM _ _ _ _ hx₁)]

/-- **`H_2 = H_3`.** The real game in the ideal model and the hybrid on the words have one law of
the adversary's bit. -/
theorem idealGame_realZkGame_eq (adversary : ZeroKnowledgeAdversary)
    (p : Bool → Prop) :
    Pr{let a ← idealGame (realZkGame adversary)}[p a] =
      Pr{let a ← progGame (toProgOracle (wordsExperiment adversary))}[p a] := by
  have hg : progGame (toProgOracle (wordsExperiment adversary)) =
      progRun (wordsExperiment adversary) [] >>= fun z ↦ pure z.1 := by
    rw [show progGame (toProgOracle (wordsExperiment adversary)) =
      Prod.fst <$> progRun (wordsExperiment adversary) [] by
        simp [progGame, progRun, StateT.run'_eq], map_eq_bind_pure_comp]
    rfl
  have hr : (simulateQ resImpl (realZkGame adversary)).run' ([], []) =
      resRun (realZkGame adversary) ([], []) >>= fun z ↦ pure z.1 := by
    rw [StateT.run'_eq, map_eq_bind_pure_comp]
    rfl
  rw [hg]
  refine EvalDistEq.prEvent_eq ?_ p
  refine (idealGame_evalDistEq_res _).trans ?_
  rw [hr]
  exact (sim_realZkGame adversary [] [] (fun z ↦ pure z.1) (fun z ↦ pure z.1)
    fun _ _ _ ↦ EvalDistEq.rfl).trans
    (EvalDistEq.bind_left (wordsExperiment_evalDistEq adversary).symm _)

end

end LeanPcs.Zk
