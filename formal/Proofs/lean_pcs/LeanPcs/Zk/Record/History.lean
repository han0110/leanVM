/-
  LeanPcs.Zk.Record.History

  The factorization of the cut run by its history.
-/

module

public import LeanPcs.Zk.Record.Factor

/-!
# The factorization of the cut run

* `historyFactorization`: for a prover's program that meets the verifier's program (`Meets`) on the
  tape of the history of an outcome of `zkRunCut`, trees that hold the words of the commitments, and
  words that are those that the causal run commits, the probability of the outcome is its
  probability in the run driven by its history, `zkDrivenRun`, times the indicator that its history
  is a prefix of the causal run.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover LeanPcs.RpmVcv OracleComp
  OracleSpec Common
open scoped ENNReal

@[expose] public section

/-- A bind with the same first step and continuations in the ratio `c` on its support. -/
private theorem prEvent_bind_eq_mul_of_support {γ δ : Type} (X : ProbComp γ)
    (Y Y' : γ → ProbComp δ) (z : δ) (c : ℝ≥0∞)
    (h : ∀ v ∈ support X, Pr{let y ← Y v}[y = z] = Pr{let y ← Y' v}[y = z] * c) :
    Pr{let y ← X >>= Y}[y = z] = Pr{let y ← X >>= Y'}[y = z] * c := by
  simp only [prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v ∈ support X
  · rw [h v hv, mul_assoc]
  · simp [prEvent_eq_zero_of_not_mem_support X hv]

/-- The trees give the rows of the commitments. -/
private theorem answerOf_of_forall₂_edges
    {cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)} {csE : Commits}
    (h : List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE) (i : ℕ)
    (ps : List ℕ) :
    answerOf csE i ps = cs[i]?.map fun e ↦ ps.map fun q ↦ e.1.1.word (q % 2 ^ e.1.1.height) := by
  induction h generalizing i with
  | nil => simp [answerOf]
  | cons hab _ ih => cases i <;> simp_all [answerOf]

open Classical in
/-- The factorization, by induction on the program. -/
private theorem prEvent_zkRunCut_eq (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ)
    {α β : Type} :
    ∀ (P : PcsProgram α) (S : Script β) (csE : Commits) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (h : List Ev)
      (W : ℕ → Word) (s : Table KeccakState × ZkLog)
      (z : (Option Bytes × List Ev × Bool) × Table KeccakState × ZkLog),
    Meets (onTape (historyTape (h ++ z.1.2.1))) S P csE h →
    List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE →
    (∀ m g' Wd, (causalCommits (onTape (historyTape (h ++ z.1.2.1))) S P csE h)[m]? =
      some (g', Wd) → W (csE.length + m) = Wd) →
    Pr{let y ← (simulateQ logImpl (zkRunCut i vo stop fuel P (some S) sp samples cs)).run s}[
        y = z] =
      Pr{let y ← (simulateQ logImpl (zkDrivenRun i vo stop fuel W P z.1.2.1 sp samples cs)).run
          s}[y = z] *
        if h ++ z.1.2.1 <+: (causalRun (onTape (historyTape (h ++ z.1.2.1))) S P csE h).1 then 1
        else 0
  | .ret _, S, _, _, _, _, h, W, s, z, _, _, _ | .fail, S, _, _, _, _, h, W, s, z, _, _, _ => by
    simp only [zkRunCut, zkDrivenRun, simulateQ_pure, StateT.run_pure]
    refine prEvent_pure_eq_mul _ _ _ fun hx ↦ ?_
    subst hx
    cases S <;> simp [causalRun]
  | .read k', S, csE, sp, samples, cs, h, W, s, ⟨⟨b, H, f⟩, t⟩, hm, hcs, hW => by
    cases S with
    | send x k =>
      simp only [zkRunCut, zkDrivenRun, simulateQ_bind, StateT.run_bind, simulateQ_pure,
        StateT.run_pure, Script.msgOf, Script.afterSend, causalRun]
      simp only [Meets] at hm
      simp only [causalCommits] at hW
      rcases H with _ | ⟨e, H⟩
      · rw [prEvent_bind_bind_pure_eq_zero _ _ _ _ fun _ ↦ by simp,
          prEvent_bind_bind_pure_eq_zero _ _ _ _ fun _ ↦ by simp, zero_mul]
      by_cases he : e = Ev.read x
      · subst he
        rw [show h ++ Ev.read x :: H = (h ++ [Ev.read x]) ++ H by simp] at hm hW
        simp only [show h ++ Ev.read x :: H = (h ++ [Ev.read x]) ++ H by simp]
        simp only [readOf, List.tail_cons]
        refine prEvent_bind_eq_mul _ _ _ _ _ fun v ↦
          prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H', f'⟩, t'⟩ ha ↦ ?_
        simp only [Prod.mk.injEq, List.cons.injEq, true_and] at ha
        obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := ha
        exact prEvent_zkRunCut_eq i vo stop fuel (k' x) k csE v.1 samples cs (h ++ [Ev.read x])
          W v.2 _ hm hcs hW
      · rw [prEvent_bind_bind_pure_eq_zero _ _ _ _ fun _ ↦ by simp [Ne.symm he],
          zero_eq_mul]
        exact .inr (by simp [not_prefix_of_ne he (prefix_causalRun _ _ _ _ _)])
    | _ => simp [Meets] at hm
  | .sample k', S, csE, sp, samples, cs, h, W, s, ⟨⟨b, H, f⟩, t⟩, hm, hcs, hW => by
    cases S with
    | sample k =>
      simp only [zkRunCut, zkDrivenRun, simulateQ_bind, StateT.run_bind, Script.afterSample,
        causalRun]
      simp only [Meets] at hm
      simp only [causalCommits] at hW
      refine prEvent_bind_eq_mul _ _ _ _ _ fun v ↦ ?_
      by_cases hv : ∃ H', H = Ev.sample v.1.1 :: H'
      · obtain ⟨H, rfl⟩ := hv
        have hc : onTape (historyTape (h ++ Ev.sample v.1.1 :: H)) h = v.1.1 :=
          historyTape_sample h H v.1.1
        rw [hc] at hm hW
        simp only [hc]
        by_cases hs : stop (samples ++ [v.1.1]) = true
        · simp only [hs, ↓reduceIte, simulateQ_pure, StateT.run_pure]
          refine prEvent_pure_eq_mul _ _ _ fun hx ↦ ?_
          simp only [Prod.mk.injEq, List.cons.injEq, true_and] at hx
          obtain ⟨⟨-, rfl, -⟩, -⟩ := hx
          simp [prefix_causalRun]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
            simulateQ_pure, StateT.run_pure]
          refine prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H', f'⟩, t'⟩ ha ↦ ?_
          simp only [Prod.mk.injEq, List.cons.injEq, true_and] at ha
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := ha
          rw [show h ++ Ev.sample v.1.1 :: H' = (h ++ [Ev.sample v.1.1]) ++ H' by simp] at hm hW
          simp only [show h ++ Ev.sample v.1.1 :: H' = (h ++ [Ev.sample v.1.1]) ++ H' by simp]
          exact prEvent_zkRunCut_eq i vo stop fuel (k' v.1.1) (k v.1.1) csE v.1.2
            (samples ++ [v.1.1]) cs (h ++ [Ev.sample v.1.1]) W v.2 _ hm hcs hW
      · have hne : ∀ (o : Option Bytes) (H' : List Ev) (f' : Bool)
            (t' : Table KeccakState × ZkLog), ((o, Ev.sample v.1.1 :: H', f'), t') ≠
              ((b, H, f), t) := fun o H' f' t' he ↦
          hv ⟨H', by simp only [Prod.mk.injEq] at he; exact he.1.2.1.symm⟩
        by_cases hs : stop (samples ++ [v.1.1]) = true
        · simp only [hs, ↓reduceIte, simulateQ_pure, StateT.run_pure]
          simp [hne]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
            simulateQ_pure, StateT.run_pure]
          rw [prEvent_bind_pure_eq_zero _ _ _ fun _ ↦ hne _ _ _ _, zero_eq_mul]
          refine .inl ?_
          split
          · next c H' =>
            have hcv : ¬ c = v.1.1 := fun e ↦ hv ⟨H', by rw [e]⟩
            rw [ite_eq_right hcv]
            simp [hne none [] false v.2]
          · simp [hne none [] false v.2]
    | _ => simp [Meets] at hm
  | .grind bits k', S, csE, sp, samples, cs, h, W, s, z, hm, hcs, hW => by
    cases S with
    | grind k =>
      simp only [Meets] at hm
      simp only [causalCommits] at hW
      simp only [zkRunCut, zkDrivenRun, simulateQ_bind, StateT.run_bind, Script.afterGrind,
        causalRun]
      refine prEvent_bind_eq_mul _ _ _ _ _ fun ⟨on, s₁⟩ ↦ ?_
      rcases on with _ | n
      · simp only [simulateQ_pure, StateT.run_pure]
        refine prEvent_pure_eq_mul _ _ _ fun hx ↦ ?_
        subst hx
        simp [prefix_causalRun]
      · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
        refine prEvent_bind_eq_mul _ _ _ _ _ fun v ↦
          prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H', f'⟩, t'⟩ ha ↦ ?_
        subst ha
        exact prEvent_zkRunCut_eq i vo stop fuel k' k csE v.1.2 samples cs h W v.2 _ hm hcs hW
    | _ => simp [Meets] at hm
  | .commit ht w row k', S, csE, sp, samples, cs, h, W, s, z, hm, hcs, hW => by
    cases S with
    | commit Wd k =>
      simp only [Meets] at hm
      simp only [causalCommits] at hW
      have h0 : W cs.length = Wd := by
        rw [hcs.length_eq]
        simpa using hW 0 h Wd rfl
      have hW' : ∀ m g' Wd', (causalCommits (onTape (historyTape (h ++ z.1.2.1))) k k'
          (csE ++ [(ht, w, Wd)]) h)[m]? = some (g', Wd') →
            W ((csE ++ [(ht, w, Wd)]).length + m) = Wd' := fun m g' Wd' hm' ↦ by
        rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 m]
        exact hW (m + 1) g' Wd' (by simpa using hm')
      simp only [zkRunCut, zkDrivenRun, h0, simulateQ_bind, StateT.run_bind, simulateQ_pure,
        StateT.run_pure, Script.wordOf, Script.afterCommit, causalRun]
      refine prEvent_bind_eq_mul_of_support _ _ _ _ _ fun p hp ↦ ?_
      obtain ⟨hht, hpw⟩ := reservedTree_height_word ht Wd s hp
      refine prEvent_bind_eq_mul _ _ _ _ _ fun v₀ ↦ prEvent_bind_eq_mul _ _ _ _ _ fun v₁ ↦
          prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H', f'⟩, t'⟩ ha ↦ ?_
      subst ha
      exact prEvent_zkRunCut_eq i vo stop fuel k' k _ v₁.1 samples _ h W v₁.2 _ hm
        (List.rel_append hcs (.cons ⟨hht, hpw⟩ .nil)) hW'
    | _ => simp [Meets] at hm
  | .query j ps _ k', S, csE, sp, samples, cs, h, W, s, ⟨⟨b, H, f⟩, t⟩, hm, hcs, hW => by
    cases S with
    | query k =>
      have hans := answerOf_of_forall₂_edges hcs j ps
      simp only [Meets, hans] at hm
      simp only [causalCommits, hans] at hW
      simp only [zkRunCut, zkDrivenRun, causalRun, hans]
      rcases hj : cs[j]? with _ | ⟨⟨tree, edges⟩, row⟩
      · simp only [Option.map_none, simulateQ_pure, StateT.run_pure]
        refine prEvent_pure_eq_mul _ _ _ fun hx ↦ ?_
        simp only [Prod.mk.injEq] at hx
        obtain ⟨⟨-, rfl, -⟩, -⟩ := hx
        simp
      simp only [hj, Option.map_some] at hm hW ⊢
      by_cases hc : j = i ∧ vo.all (· ∈ ps.map (· % 2 ^ tree.height))
      · rw [ite_eq_left hc, ite_eq_left hc]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
        refine prEvent_bind_eq_mul _ _ _ _ _ fun _ ↦ prEvent_pure_eq_mul _ _ _ fun hx ↦ ?_
        simp only [Prod.mk.injEq] at hx
        obtain ⟨⟨-, rfl, -⟩, -⟩ := hx
        rw [List.append_nil]
        exact ite_eq_left ((List.prefix_append _ _).trans (prefix_causalRun _ _ _ _ _))
      · rw [ite_eq_right hc, ite_eq_right hc]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
        refine prEvent_bind_eq_mul _ _ _ _ _ fun u ↦ ?_
        rcases H with _ | ⟨e, H⟩
        · rw [prEvent_bind_pure_eq_zero _ _ _ fun _ ↦ by simp,
            prEvent_bind_pure_eq_zero _ _ _ fun _ ↦ by simp, zero_mul]
        by_cases he : e = Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height))
        · subst he
          simp only [rowsOf, List.tail_cons, Script.afterQuery]
          have hH : h ++ Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height)) :: H =
              (h ++ [Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height))]) ++ H := by simp
          rw [hH] at hm hW
          simp only [hH]
          refine prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H', f'⟩, t'⟩ ha ↦ ?_
          simp only [Prod.mk.injEq, List.cons.injEq, true_and] at ha
          obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := ha
          exact prEvent_zkRunCut_eq i vo stop fuel _ _ csE sp samples cs _ W u.2 _ (hm _ rfl)
            hcs hW
        · rw [prEvent_bind_pure_eq_zero _ _ _ fun _ ↦ by simp [Ne.symm he], zero_eq_mul]
          exact .inr (by simp [not_prefix_of_ne he (prefix_causalRun _ _ _ _ _)])
    | _ => simp [Meets] at hm

/-- **The factorization of the cut run by its history.** -/
theorem historyFactorization : HistoryFactorization :=
  fun i vo stop fuel ↦ prEvent_zkRunCut_eq i vo stop fuel

end

end LeanPcs.Zk
