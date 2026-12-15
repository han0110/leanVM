/-
  LeanPcs.Zk.Machine.Simulator

  The honest openings of two word vectors with the same claims on a public machine: one law of
  their outputs stopped at the first all-zero group of pad weights.
-/

module

public import LeanPcs.Zk.Machine.Run
public import LeanPcs.Zk.Games.Label
import LeanPcs.Parameters.Shape

/-!
# The simulator on a public machine

The simulator in the order of the wire is the honest opening of other words with the same claims:
the claim and the two out-of-domain values `y_0`, `y_1` of the commitment. On a fixed tape with no
all-zero group of pad weights both runs are a function of the view of the opening (`run_open`),
whose law is that of `openSimulator` for both word vectors (`openView_evalDistEq`). On a tape with
such a group the stopped run is a function of the run on a tape without one that agrees before the
group ends. With `evalDistEq_stopOpen_of_causal` this holds on every public machine.

* `map_evalDistEq_of_view`: the law of an output that the view determines.
* `columns_evalDistEq`: the columns of a matrix of draws have the law of a matrix of draws.
* `sampleLaneRandomness_evalDistEq`, `mapM_switchCoins_evalDistEq`, `honestCoins_evalDistEq`:
  the coins of the honest prover are the uniform coins of the view.
* `honestCoins_fit`, `honestCoins_shaped`: the coins of the honest prover have the lengths of the
  levels, and they are the regrouped coins of the view at the challenges of every tape.
* `openRun_eq`, `openRun_onTape_evalDistEq`: the run of the opening, and the law of the openings
  on a tape with no all-zero group.
* `BadHistory`, `stopOpen`, `evalDistEq_stopOpen_of_causal`: the stop of the simulator
  (`badBetas`) on a history, the stopped output, and its law on a public machine.
* `exists_badBetas`, `stopOpen_onTape`: the stop on a tape and the stopped run from a good tape.
* `openRun_stopped_evalDistEq`: the law of the stopped openings on every public machine.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover OracleComp

@[expose] public section


/-! ## The law -/

/-- **An output that the view determines** has one law on two sides whose views have one law. -/
theorem map_evalDistEq_of_view {X₁ X₂ V O : Type} [Inhabited O] (m₁ : ProbComp X₁)
    (m₂ : ProbComp X₂) (v₁ : X₁ → V) (v₂ : X₂ → V) (o₁ : X₁ → O) (o₂ : X₂ → O)
    (h₁₁ : ∀ x x', v₁ x = v₁ x' → o₁ x = o₁ x') (h₂₂ : ∀ x x', v₂ x = v₂ x' → o₂ x = o₂ x')
    (h₁₂ : ∀ x x', v₁ x = v₂ x' → o₁ x = o₂ x') (hv : v₁ <$> m₁ =ᵈ v₂ <$> m₂) :
    o₁ <$> m₁ =ᵈ o₂ <$> m₂ := by
  classical
  let Φ : V → O := fun v ↦ if h : ∃ x, v₁ x = v then o₁ h.choose
    else if h' : ∃ x, v₂ x = v then o₂ h'.choose else default
  have e₁ : o₁ = Φ ∘ v₁ := funext fun x ↦ by
    have h : ∃ x', v₁ x' = v₁ x := ⟨x, rfl⟩
    simp only [Function.comp_apply, Φ, h, ↓reduceDIte]
    exact h₁₁ _ _ h.choose_spec.symm
  have e₂ : o₂ = Φ ∘ v₂ := funext fun x ↦ by
    simp only [Function.comp_apply, Φ]
    split_ifs with h h'
    · exact (h₁₂ _ _ h.choose_spec).symm
    · exact h₂₂ _ _ h'.choose_spec.symm
    · exact absurd ⟨x, rfl⟩ h'
  rw [e₁, e₂]
  simpa only [Functor.map_map, Function.comp_def] using hv.map Φ


/-! ## The honest coins -/

private theorem toProbComp_bind {α β : Type} (c : Rpm.Coins α) (f : α → Rpm.Coins β) :
    Rpm.Coins.toProbComp (c >>= f) = c.toProbComp >>= fun a ↦ (f a).toProbComp := by
  simp only [Rpm.Coins.toProbComp, Rpm.Free.bind_def, Rpm.Free.interp_bind]

/-- One more draw is a draw before the others. -/
theorem toProbComp_draws_succ {α : Type} (draw : Rpm.Coins α) (count : ℕ) :
    Rpm.Coins.toProbComp (draws (count + 1) draw) =
      Rpm.Coins.toProbComp draw >>= fun b ↦
        (b :: ·) <$> Rpm.Coins.toProbComp (draws count draw) := by
  simp only [draws, List.replicate_succ, List.mapM_cons, id, Rpm.Coins.toProbComp]
  simp only [Rpm.Free.bind_def, Rpm.Free.interp_bind, map_eq_bind_pure_comp]
  rfl

/-- **`count` draws of a map of a uniform element.** If one draw has the law of `g` of a uniform
element of `α`, then `count` draws are `g` of a uniform function `Fin count → α`. -/
private theorem draws_map_evalDistEq {α β : Type} [SampleableType α] (draw : Rpm.Coins β)
    (g : α → β) (hdraw : Rpm.Coins.toProbComp draw =ᵈ g <$> ($ᵗ α)) : ∀ count,
    Rpm.Coins.toProbComp (draws count draw) =ᵈ
      (fun f : Fin count → α ↦ List.ofFn (g ∘ f)) <$> ($ᵗ (Fin count → α))
  | 0 => by
    have h : ∀ f : Fin 0 → α, List.ofFn (g ∘ f) = [] := fun _ ↦ List.ofFn_zero
    rw [show (fun f : Fin 0 → α ↦ List.ofFn (g ∘ f)) = fun _ ↦ [] from funext h]
    exact (EvalDistEq.map_const ($ᵗ (Fin 0 → α)) ([] : List β)).symm
  | count + 1 => by
    have hcons := (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (Fin.consEquiv fun _ : Fin (count + 1) ↦ α).bijective).map fun f ↦ List.ofFn (g ∘ f)
    rw [Functor.map_map] at hcons
    refine EvalDistEq.trans ?_ hcons
    rw [SampleableType.uniformSample_prod_eq_bind]
    rw [toProbComp_draws_succ]
    refine (hdraw.bind fun b ↦ EvalDistEq.refl _).trans ?_
    rw [bind_map_left]
    simp only [map_bind]
    refine EvalDistEq.bind (EvalDistEq.refl _) fun a ↦ ?_
    have h := (draws_map_evalDistEq draw g hdraw count).map (g a :: ·)
    rw [Functor.map_map] at h
    simp only [map_pure, bind_pure_comp]
    convert h using 2
    funext f
    simp [Fin.consEquiv, List.ofFn_succ, Function.comp_def]

/-- A draw of `count` draws gives lists of length `count`. -/
private theorem length_of_mem_support_draws {α : Type} (draw : Rpm.Coins α) :
    ∀ (count : ℕ) (l : List α), l ∈ support (Rpm.Coins.toProbComp (draws count draw)) →
      l.length = count
  | 0, l, hl => by simpa [draws, Rpm.Coins.toProbComp] using hl
  | count + 1, l, hl => by
    rw [toProbComp_draws_succ] at hl
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hl
    obtain ⟨_, _, l', hl', rfl⟩ := hl
    simp [length_of_mem_support_draws draw count l' hl']

/-- **`count` draws of a pair are the two lists of draws, zipped by `f`.** -/
private theorem draws_zipWith_evalDistEq {α β γ : Type} (X : Rpm.Coins α) (Y : Rpm.Coins β)
    (Z : Rpm.Coins γ) (f : α → β → γ)
    (hZ : Rpm.Coins.toProbComp Z =ᵈ
      (do let a ← Rpm.Coins.toProbComp X; let b ← Rpm.Coins.toProbComp Y; return f a b)) :
    ∀ count, Rpm.Coins.toProbComp (draws count Z) =ᵈ
      (do let as ← Rpm.Coins.toProbComp (draws count X)
          let bs ← Rpm.Coins.toProbComp (draws count Y)
          return List.zipWith f as bs)
  | 0 => by simp [draws, Rpm.Coins.toProbComp]
  | count + 1 => by
    simp only [toProbComp_draws_succ, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
      pure_bind, List.zipWith_cons_cons]
    refine (hZ.bind fun c ↦ (draws_zipWith_evalDistEq X Y Z f hZ count).bind
      fun _ ↦ EvalDistEq.refl _).trans ?_
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.bind (EvalDistEq.refl _) fun a ↦ EvalDistEq.bind_bind_swap _ _ _

/-- The columns of a matrix with one more row: column `u` gets the cell `u` of the row. -/
private theorem columns_cons {α : Type} {N : ℕ} (row : List α) (hrow : row.length = N)
    (cells : List (List α)) :
    (List.range N).map (fun u ↦ (row :: cells).filterMap (·[u]?)) =
      List.zipWith (· :: ·) row ((List.range N).map fun u ↦ cells.filterMap (·[u]?)) := by
  subst hrow
  refine List.ext_getElem (by simp) fun u h₁ h₂ ↦ ?_
  simp only [List.length_map, List.length_range] at h₁
  simp [List.filterMap_cons, h₁]

/-- **The columns of `count` rows of `N` draws are `N` columns of `count` draws.** The transpose of
a matrix of independent draws of one law is such a matrix. -/
theorem columns_evalDistEq {α : Type} (N count : ℕ) (draw : Rpm.Coins α) :
    Rpm.Coins.toProbComp (draws count (draws N draw) >>= fun cells ↦
      pure ((List.range N).map fun u ↦ cells.filterMap (·[u]?))) =ᵈ
    Rpm.Coins.toProbComp (draws N (draws count draw)) := by
  rw [toProbComp_bind]
  induction count with
  | zero =>
    have h : ∀ N, Rpm.Coins.toProbComp (draws N (draws 0 draw)) = pure (List.replicate N []) :=
      fun N ↦ by
        induction N with
        | zero => rfl
        | succ N ih => rw [toProbComp_draws_succ, ih]; rfl
    rw [h]
    simp [draws, Rpm.Coins.toProbComp, List.map_const']
  | succ count ih =>
    rw [toProbComp_draws_succ, bind_assoc]
    refine (EvalDistEq.bind_congr_of_support _ fun row hrow ↦ ?_).trans
      (draws_zipWith_evalDistEq draw (draws count draw) (draws (count + 1) draw) (· :: ·)
        (by simp only [toProbComp_draws_succ, map_eq_bind_pure_comp]; exact EvalDistEq.refl _)
        N).symm
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
      columns_cons row (length_of_mem_support_draws draw _ row hrow)]
    refine EvalDistEq.trans ?_ (ih.bind fun cols ↦ EvalDistEq.refl
      (pure (List.zipWith (· :: ·) row cols)))
    simp only [bind_assoc]
    exact EvalDistEq.refl _

/-- A bind on a map of a uniform sample is a bind on the sample. -/
private theorem bind_evalDistEq_of_map {α β γ : Type} [SampleableType α] {mx : ProbComp β}
    {g : α → β} (h : mx =ᵈ g <$> ($ᵗ α)) {k : β → ProbComp γ} {k' : α → ProbComp γ}
    (hk : ∀ a, k (g a) =ᵈ k' a) : mx >>= k =ᵈ ($ᵗ α) >>= k' := by
  refine (h.bind fun b ↦ EvalDistEq.refl (k b)).trans ?_
  rw [bind_map_left]
  exact EvalDistEq.bind (EvalDistEq.refl _) hk

/-- **The seeds and the masks of a level are uniform**: `sampleLaneRandomness` of uniform draws is
`seedLists` and `maskLists` of uniform seeds and masks, `k + 1 = k_i + 1` masks of `p` cells. -/
theorem sampleLaneRandomness_evalDistEq {α : Type} [SampleableType α] (draw : Rpm.Coins α)
    (hdraw : Rpm.Coins.toProbComp draw =ᵈ ($ᵗ α)) (level : Level) {k p : ℕ}
    (hk : level.fold = k) (hp : level.maskLen = p) :
    Rpm.Coins.toProbComp (sampleLaneRandomness level draw) =ᵈ
      (fun x : (Fin (k + 1) → Fin p → α) × (Fin (2 ^ level.fold) → Fin level.seedLen → α) ↦
        (⟨seedLists x.2, maskLists x.1⟩ : LaneRandomness α)) <$> ($ᵗ _) := by
  subst hk hp
  have hrow : Rpm.Coins.toProbComp (draws level.seedLen draw) =ᵈ
      (fun f : Fin level.seedLen → α ↦ List.ofFn f) <$> ($ᵗ _) :=
    draws_evalDistEq _ hdraw _
  have hmaskRow : Rpm.Coins.toProbComp (draws level.maskLen draw) =ᵈ
      (fun f : Fin level.maskLen → α ↦ List.ofFn f) <$> ($ᵗ _) :=
    draws_evalDistEq _ hdraw _
  have hseeds := (columns_evalDistEq (2 ^ level.fold) level.seedLen draw).trans
    (draws_map_evalDistEq _ _ hrow (2 ^ level.fold))
  have hsigma := draws_map_evalDistEq _ _ hmaskRow (level.fold + 1)
  have e : Rpm.Coins.toProbComp (sampleLaneRandomness level draw) =
      Rpm.Coins.toProbComp (draws level.seedLen (draws (2 ^ level.fold) draw) >>= fun cells ↦
        pure ((List.range (2 ^ level.fold)).map fun u ↦ cells.filterMap (·[u]?))) >>= fun seeds ↦
        Rpm.Coins.toProbComp (draws (level.fold + 1) (draws level.maskLen draw)) >>= fun sigma ↦
          pure ⟨seeds, sigma⟩ := by
    simp only [sampleLaneRandomness, toProbComp_bind, bind_assoc]
    rfl
  rw [e]
  refine (bind_evalDistEq_of_map hseeds fun seeds ↦
    bind_evalDistEq_of_map hsigma fun sigma ↦ EvalDistEq.refl _).trans ?_
  simp only [SampleableType.uniformSample_prod_eq_bind, map_bind, map_pure]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- The coins of the code switch from `level` into `next`, record `i` of `N` levels, as
`Model.Prover.sampleProveRandomness` draws them. -/
def switchCoins (N : ℕ) : (Level × Level) × ℕ → Rpm.Coins SwitchRandomness :=
  fun ((level, next), i) ↦ do
    let pad ← draws level.padLen uniformElement
    let lanes ← sampleLaneRandomness next uniformElement
    let baseCaseMask ← if i + 2 = N then draws next.laneLen uniformElement else pure []
    return ⟨pad, lanes, baseCaseMask⟩

/-- `Model.Prover.sampleProveRandomness` as `switchCoins` on the records of the code switches. -/
private theorem sampleProveRandomness_eq_switchCoins (shape : Shape) :
    Model.Prover.sampleProveRandomness shape = ((Model.zkLevels shape.n shape.logInvRate).zip
      (Model.zkLevels shape.n shape.logInvRate).tail).zipIdx.mapM
        (switchCoins (Model.zkLevels shape.n shape.logInvRate).length) :=
  rfl

/-- **The coins of the code switches are the uniform coins of the view**, regrouped. The record of
a switch holds the pad `r_ood` of its level and the seeds, masks and `g` of the next level. -/
theorem mapM_switchCoins_evalDistEq (τ : ℕ → E) (N : ℕ) : ∀ (level next : Level)
    (more : List Level) (i p : ℕ) (ch : SwitchChallenges) (cs : List SwitchChallenges)
    (c : LastChallenges), i + 2 + more.length = N → (∀ l ∈ next :: more, l.maskLen = 2) →
    tailAt τ (level :: next :: more) p = (ch :: cs, c) →
    Rpm.Coins.toProbComp ((((level :: next :: more).zip (next :: more)).zipIdx i).mapM
      (switchCoins N)) =ᵈ
      (fun x : (Fin ch.betas.length → E) × TailCoins (next :: more) cs c ↦
        levelsCoins (next :: more) cs c (List.ofFn x.1) x.2) <$>
        (do let θ ← $ᵗ (Fin ch.betas.length → E); let t ← tailCoins (next :: more) cs c
            return (θ, t))
  | level, next, [], i, p, ch, cs, c, hN, hmask, htape => by
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := htape
    have hθ : (switchAt τ level p).1.betas.length = level.padLen := length_tapeValues τ _ _
    have hγ : (lastAt τ next (switchAt τ level p).2).γ.length = next.fold := length_tapeValues τ _ _
    have hi : i + 2 = N := by simpa using hN
    have hlanes := sampleLaneRandomness_evalDistEq _ uniformElement_evalDistEq next
      hγ.symm (hmask next List.mem_cons_self)
    simp only [List.zip, List.zipWith, List.zipIdx, List.mapM_cons, List.mapM_nil, switchCoins, hi,
      ↓reduceIte, toProbComp_bind, tailCoins, levelsCoins,
      SampleableType.uniformSample_prod_eq_bind, map_bind, bind_assoc, pure_bind]
    rw [hθ]
    refine bind_evalDistEq_of_map (draws_evalDistEq _ uniformElement_evalDistEq _) fun θ ↦ ?_
    refine (EvalDistEq.bind hlanes fun r ↦
      EvalDistEq.bind (draws_evalDistEq _ uniformElement_evalDistEq _) fun g ↦
        EvalDistEq.refl _).trans ?_
    dsimp only [TailCoins]
    simp only [SampleableType.uniformSample_prod_eq_bind, map_bind, map_pure, bind_assoc,
      pure_bind, bind_map_left]
    exact EvalDistEq.refl _
  | level, next, m :: more, i, p, ch, cs, c, hN, hmask, htape => by
    simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := htape
    have hθ : (switchAt τ level p).1.betas.length = level.padLen := length_tapeValues τ _ _
    have hi : ¬ i + 2 = N := by simp only [List.length_cons] at hN; omega
    have ih := mapM_switchCoins_evalDistEq τ N next m more (i + 1) (switchAt τ level p).2 _ _ _
      (by simp only [List.length_cons] at hN; omega)
      (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl)) rfl
    have hlanes := sampleLaneRandomness_evalDistEq _ uniformElement_evalDistEq next
      (length_tapeValues τ ((switchAt τ level p).2 + 1) next.fold).symm
      (hmask next List.mem_cons_self)
    have hcoins : switchCoins N ((level, next), i) = (do
        let pad ← draws level.padLen uniformElement
        let lanes ← sampleLaneRandomness next uniformElement
        return ⟨pad, lanes, []⟩) := by
      simp only [switchCoins, hi, ↓reduceIte, pure_bind]
    rw [show (level :: next :: m :: more).zip (next :: m :: more) =
      (level, next) :: (next :: m :: more).zip (m :: more) from rfl, List.zipIdx_cons,
      List.mapM_cons, hcoins, hθ]
    simp only [toProbComp_bind, tailCoins, SampleableType.uniformSample_prod_eq_bind,
      map_bind, bind_assoc, pure_bind]
    refine bind_evalDistEq_of_map (draws_evalDistEq _ uniformElement_evalDistEq _) fun θ ↦ ?_
    refine (EvalDistEq.bind hlanes fun r ↦ ih.bind fun bs ↦ EvalDistEq.refl _).trans ?_
    dsimp only [TailCoins]
    simp only [SampleableType.uniformSample_prod_eq_bind, map_bind, map_pure, bind_assoc,
      pure_bind]
    exact EvalDistEq.refl _

/-- **The coins of the honest prover**, those of `Model.Prover.commit`, then those of
`Model.Prover.prove`. -/
def honestCoins (shape : Shape) : ProbComp (LaneRandomness K × List SwitchRandomness) := do
  let r ← Rpm.Coins.toProbComp (Model.Prover.sampleCommitRandomness shape)
  let coins ← Rpm.Coins.toProbComp (Model.Prover.sampleProveRandomness shape)
  return (r, coins)

/-- **The coins of the honest prover are the uniform coins of the view of the opening**
(`openView_eq`), regrouped by `seedLists`, `maskLists` and `levelsCoins`. -/
theorem honestCoins_evalDistEq {shape : Shape} {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more) {ch : SwitchChallenges}
    {cs : List SwitchChallenges} {c : LastChallenges} (τ : ℕ → E)
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c)) :
    honestCoins shape =ᵈ (fun y : Level0Coins level ch × TailCoins (next :: more) cs c ↦
      ((⟨seedLists y.1.2.1, maskLists y.1.1⟩ : LaneRandomness K),
        levelsCoins (next :: more) cs c (List.ofFn y.1.2.2) y.2)) <$>
      (do let r ← $ᵗ (Level0Coins level ch); let t ← tailCoins (next :: more) cs c
          return (r, t)) := by
  obtain ⟨-, hmask, hmasks⟩ := zkLevels_masks hl
  have hcommit : Rpm.Coins.toProbComp (Model.Prover.sampleCommitRandomness shape) =ᵈ
      (fun x : (Fin (ch.γ.length + 1) → Fin 6 → K) ×
          (Fin (2 ^ level.fold) → Fin level.seedLen → K) ↦
        (⟨seedLists x.2, maskLists x.1⟩ : LaneRandomness K)) <$> ($ᵗ _) := by
    simp only [Model.Prover.sampleCommitRandomness, hl]
    have hγ : ch.γ.length = level.fold := by
      simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
      rw [← htape.1.1]
      exact length_tapeValues τ _ _
    exact sampleLaneRandomness_evalDistEq _ uniformWord_evalDistEq level hγ.symm hmask
  have hopen := mapM_switchCoins_evalDistEq τ (level :: next :: more).length level next more 0 0
    ch cs c (by simp; omega) hmasks htape
  rw [← hl] at hopen
  simp only [honestCoins, sampleProveRandomness_eq_switchCoins, hl] at hopen ⊢
  refine (bind_evalDistEq_of_map hcommit (k' := fun r ↦
    (fun x : (Fin ch.betas.length → E) × TailCoins (next :: more) cs c ↦
      ((⟨seedLists r.2, maskLists r.1⟩ : LaneRandomness K),
        levelsCoins (next :: more) cs c (List.ofFn x.1) x.2)) <$>
    (do let θ ← $ᵗ (Fin ch.betas.length → E); let t ← tailCoins (next :: more) cs c
        return (θ, t))) fun r ↦ ?_).trans ?_
  · refine (hopen.bind fun _ ↦ EvalDistEq.refl _).trans ?_
    rw [bind_map_left, map_eq_bind_pure_comp]
    exact EvalDistEq.refl _
  · simp only [SampleableType.uniformSample_prod_eq_bind, map_bind, map_pure, bind_assoc,
      pure_bind]
    exact EvalDistEq.refl _

/-! ## The opening on a fixed tape -/

/-- The levels of a shape in scope have a domain of `1` to `128` variables. -/
theorem domain_of_zkLevels {n logInvRate : ℕ} (hs : Shape.Valid ⟨n, logInvRate⟩) {level : Level}
    (hl : level ∈ Model.zkLevels n logInvRate) : 1 ≤ level.logDomain ∧ level.logDomain ≤ 128 := by
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_, (logDomain_lt_of_zkLevels hs hl).le.trans
    (by norm_num)⟩
  have h := dimension_lt_of_zkLevels hs hl
  have h2 := Nat.one_le_two_pow (n := level.mainVars)
  simp only [Level.laneLen, h0, pow_zero] at h
  omega

/-- On the tape of ones each code switch has a nonzero pad weight if each level before the last has
a pad cell. -/
theorem betas_ne_zero_tailAt_one : ∀ (level : Level) (more : List Level) (p : ℕ),
    (∀ l ∈ (level :: more).dropLast, 0 < l.padLen) →
    ∀ ch ∈ (tailAt (fun _ ↦ (1 : E)) (level :: more) p).1, ∃ β ∈ ch.betas, β ≠ 0
  | _, [], _, _, ch, hch => by simp [tailAt] at hch
  | level, next :: more, p, hpad, ch, hch => by
    simp only [tailAt, List.mem_cons] at hch
    rcases hch with rfl | hch
    · refine ⟨1, ?_, one_ne_zero⟩
      simp only [switchAt, tapeValues, List.mem_map, List.mem_range]
      exact ⟨0, hpad level (by simp), trivial⟩
    · exact betas_ne_zero_tailAt_one next more _ (fun l hl ↦ hpad l (by
        rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hl)) ch hch

/-- **The coins of the honest prover fit the levels** (`LanesFit`, `CoinsFit`): the seeds and the
masks of level `0` fit its lanes, and the coins of each code switch have the lengths of the
levels. -/
theorem honestCoins_fit {shape : Shape} (hs : shape.Valid) {first : Level}
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = first :: rest)
    {x : LaneRandomness K × List SwitchRandomness} (hx : x ∈ support (honestCoins shape)) :
    LanesFit first x.1 ∧ CoinsFit (first :: rest) x.2 := by
  obtain ⟨level, next, more, hl'⟩ := exists_zkLevels_cons hs
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hl'
  obtain ⟨ch, cs, c, htape⟩ : ∃ ch cs c,
      tailAt (fun _ ↦ (1 : E)) (first :: next :: more) 0 = (ch :: cs, c) := ⟨_, _, _, rfl⟩
  have hc : ChallengesOk (first :: next :: more) (ch :: cs) c := by
    have h := challengesOk_tailAt (fun _ ↦ (1 : E)) first (next :: more) 0
      (fun l hl' ↦ domain_of_zkLevels hs (hl ▸ hl'))
      (betas_ne_zero_tailAt_one first (next :: more) 0 (hl ▸ pad_pos_of_zkLevels hs))
    rwa [htape] at h
  obtain ⟨-, hmask, hmasks⟩ := zkLevels_masks hl
  rw [mem_support_iff_prEvent_ne_zero, (honestCoins_evalDistEq hl _ htape).prEvent_eq,
    ← mem_support_iff_prEvent_ne_zero, support_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact ⟨lanesFit_lists hc.1 hmask.symm y.1.1 y.1.2.1,
    coinsFit_levelsCoins first next more ch cs c _ y.2 hmasks hc⟩

/-- **The coins of the honest prover at the challenges of every tape**: each pair of coins of the
honest prover is the regrouped coins of the view at the challenges of the tape `τ`, as in
`honestCoins_evalDistEq`, with no condition on the pad weights. -/
theorem honestCoins_shaped {shape : Shape} {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    {x : LaneRandomness K × List SwitchRandomness} (hx : x ∈ support (honestCoins shape))
    (τ : ℕ → E) {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c)) :
    ∃ (r : Level0Coins level ch) (t : TailCoins (next :: more) cs c),
      x = (⟨seedLists r.2.1, maskLists r.1⟩,
        levelsCoins (next :: more) cs c (List.ofFn r.2.2) t) := by
  rw [mem_support_iff_prEvent_ne_zero, (honestCoins_evalDistEq hl τ htape).prEvent_eq,
    ← mem_support_iff_prEvent_ne_zero, support_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact ⟨y.1, y.2, rfl⟩

/-- `openRun` on a shape with levels is the causal run of the honest opening. -/
theorem openRun_eq {shape : Shape} {first : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = first :: rest) (chal : List Ev → E)
    (claims : List (List E × E)) (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K)
    (coins : List SwitchRandomness) :
    openRun chal shape claims words r coins =
      causalRun chal
        (Model.Prover.proveWhir (first :: rest) (Model.Prover.levelLanes first words.toArray r)
          claims coins) (Model.whirLevels 0 (first :: rest) (Model.inputClaim first claims))
        [level0Commit shape first (Model.Prover.levelLanes first words.toArray r)] [] := by
  simp only [openRun, hl]

/-- **The openings of two word vectors with the same claims have one law on a fixed tape** whose
pad weights of each code switch are not all zero ([CFW26] Theorem 4.7 at fixed challenges). Both
views have the law of `openSimulator` (`openView_evalDistEq`), and each run is a function of its
view (`run_open`). -/
theorem openRun_onTape_evalDistEq
    {shape : Shape} (hvalid : shape.Valid) (words₁ words₂ : Vector K (2 ^ shape.n))
    {claims : List (List E × E)}
    (hclaims₁ : ∀ p ∈ claims, p.1.length = shape.n ∧
      multilinearEval (words₁.toList.map ofK) p.1 = p.2)
    (hclaims₂ : ∀ p ∈ claims, p.1.length = shape.n ∧
      multilinearEval (words₂.toList.map ofK) p.1 = p.2) (τ : ℕ → E)
    (hgood : ∀ ch ∈ (tailAt τ (Model.zkLevels shape.n shape.logInvRate) 0).1,
      ∃ β ∈ ch.betas, β ≠ 0) :
    (fun x ↦ openRun (onTape τ) shape claims words₁ x.1 x.2) <$> honestCoins shape =ᵈ
      (fun x ↦ openRun (onTape τ) shape claims words₂ x.1 x.2) <$> honestCoins shape := by
  have hs := hvalid
  obtain ⟨level, next, more, hl⟩ := exists_zkLevels_cons hs
  obtain ⟨ch, cs, c, htape⟩ : ∃ ch cs c, tailAt τ (level :: next :: more) 0 = (ch :: cs, c) :=
    ⟨_, _, _, rfl⟩
  rw [hl] at hgood
  have hc : ChallengesOk (level :: next :: more) (ch :: cs) c := by
    have h := challengesOk_tailAt τ level (next :: more) 0
      (fun l hl' ↦ domain_of_zkLevels hs (hl ▸ hl')) hgood
    rwa [htape] at h
  refine ((honestCoins_evalDistEq hl τ htape).map _).trans
    (EvalDistEq.trans ?_ ((honestCoins_evalDistEq hl τ htape).map _).symm)
  rw [Functor.map_map, Functor.map_map]
  let mx : ProbComp (Level0Coins level ch × TailCoins (next :: more) cs c) := do
    let r ← $ᵗ (Level0Coins level ch)
    let t ← tailCoins (next :: more) cs c
    return (r, t)
  have hview : ∀ words : Vector K (2 ^ shape.n),
      (fun y ↦ openViewAt shape words claims level next more ch cs c y.1 y.2) <$> mx =
        openView shape words claims (level :: next :: more) (ch :: cs) c := fun words ↦ by
    rw [openView_eq]
    simp only [mx, map_bind, map_pure]
  have hlaw : ∀ words : Vector K (2 ^ shape.n),
      (∀ p ∈ claims, p.1.length = shape.n ∧ multilinearEval (words.toList.map ofK) p.1 = p.2) →
      openView shape words claims (level :: next :: more) (ch :: cs) c =ᵈ
        openSimulator claims (level :: next :: more) (ch :: cs) c :=
    fun words hclaims ↦ by
      have h := openView_evalDistEq hvalid words hclaims (cs := ch :: cs)
        (c := c) (by rw [hl]; exact hc)
      rwa [hl] at h
  have hR : ∀ (t₁ t₂ : Vector K (2 ^ shape.n))
      (y y' : Level0Coins level ch × TailCoins (next :: more) cs c),
      openViewAt shape t₁ claims level next more ch cs c y.1 y.2 =
        openViewAt shape t₂ claims level next more ch cs c y'.1 y'.2 →
      openRun (onTape τ) shape claims t₁ ⟨seedLists y.1.2.1, maskLists y.1.1⟩
          (levelsCoins (next :: more) cs c (List.ofFn y.1.2.2) y.2) =
        openRun (onTape τ) shape claims t₂ ⟨seedLists y'.1.2.1, maskLists y'.1.1⟩
          (levelsCoins (next :: more) cs c (List.ofFn y'.1.2.2) y'.2) := fun t₁ t₂ y y' hv ↦ by
    rw [openRun_eq hl, openRun_eq hl]
    exact (run_open τ hvalid hl claims htape t₁ t₂ y.1 y'.1 y.2 y'.2 hv).1
  refine map_evalDistEq_of_view mx mx
    (fun y ↦ openViewAt shape words₁ claims level next more ch cs c y.1 y.2)
    (fun y ↦ openViewAt shape words₂ claims level next more ch cs c y.1 y.2)
    _ _ (hR _ _) (hR _ _) (hR _ _) ?_
  rw [hview, hview]
  exact (hlaw words₁ hclaims₁).trans (hlaw words₂ hclaims₂).symm

/-! ## The stop at an all-zero group of pad weights -/

/-- The challenges of a history, in order. -/
def sampleValues (H : List Ev) : List E :=
  H.filterMap fun | Ev.sample c => some c | _ => none

/-- **The stop of an opening**: the challenges of the history hold a complete all-zero group of
pad weights, the stop `badBetas` of the simulator. -/
def BadHistory (levels : List Level) (H : List Ev) : Prop :=
  badBetas levels (sampleValues H) = true

instance (levels : List Level) : DecidablePred (BadHistory levels) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- **The output of an opening stopped at its first all-zero group of pad weights**: the history
through that group and no result, or the whole history and the result. -/
noncomputable def stopOpen (levels : List Level) {X : Type} (o : List Ev × Option X) :
    List Ev × Option X :=
  ((stopAt (BadHistory levels) o).1,
    if BadHistory levels (stopAt (BadHistory levels) o).1 then none
    else (stopAt (BadHistory levels) o).2)

/-- **The law of a stopped opening on a public machine**. Two causal and prefix-causal runs whose
stopped outputs have one law on every fixed tape have one law on every public machine `chal`. -/
theorem evalDistEq_stopOpen_of_causal (levels : List Level) {R₁ R₂ X : Type}
    (mx₁ : ProbComp R₁) (mx₂ : ProbComp R₂)
    {run₁ : R₁ → (List Ev → E) → List Ev × Option X}
    {run₂ : R₂ → (List Ev → E) → List Ev × Option X}
    (h₁ : ∀ r, Causal (run₁ r)) (hp₁ : ∀ r, PrefixCausal (run₁ r))
    (h₂ : ∀ r, Causal (run₂ r)) (hp₂ : ∀ r, PrefixCausal (run₂ r))
    (htape : ∀ τ : ℕ → E, (fun r ↦ stopOpen levels (run₁ r (onTape τ))) <$> mx₁ =ᵈ
      (fun r ↦ stopOpen levels (run₂ r (onTape τ))) <$> mx₂)
    (chal : List Ev → E) :
    (fun r ↦ stopOpen levels (run₁ r chal)) <$> mx₁ =ᵈ
      (fun r ↦ stopOpen levels (run₂ r chal)) <$> mx₂ := by
  refine evalDistEq_of_forall_prEvent_eq_output fun s ↦ ?_
  have hc : ∀ g c, g ++ [Ev.sample c] <+: s.1 → chal g = onTape (tapeAlong chal s.1) g :=
    fun g c hg ↦ by rw [onTape, tapeAlong, beforeSample_sampleCount g s.1 c hg]
  have hfib : ∀ {R : Type} (run : R → (List Ev → E) → List Ev × Option X),
      (∀ r, Causal (run r)) → (∀ r, PrefixCausal (run r)) → ∀ r,
      (stopOpen levels (run r chal) = s ↔
        stopOpen levels (run r (onTape (tapeAlong chal s.1))) = s) := by
    intro R run hr hp r
    have key : ∀ chal chal' : List Ev → E,
        (∀ g c, g ++ [Ev.sample c] <+: s.1 → chal g = chal' g) →
        stopOpen levels (run r chal) = s → stopOpen levels (run r chal') = s := by
      intro chal chal' hcc e
      have h1 : (stopAt (BadHistory levels) (run r chal)).1 = s.1 := by rw [← e]; rfl
      have e' := stopAt_eq_of_agree (hr r) (hp r) (BadHistory levels)
        (s := stopAt (BadHistory levels) (run r chal)) (fun g c hg ↦ hcc g c (h1 ▸ hg)) rfl
      rw [← e]
      simp only [stopOpen, e']
    exact ⟨key _ _ hc, key _ _ fun g c hg ↦ (hc g c hg).symm⟩
  simp only [prEvent_map, hfib run₁ h₁ hp₁, hfib run₂ h₂ hp₂]
  have e := (htape (tapeAlong chal s.1)).prEvent_eq (· = s)
  simpa only [prEvent_map, Function.comp_def] using e

/-- The challenges of `m` samples from `p` after `d` of them. -/
private theorem drop_tapeValues (τ : ℕ → E) (p m d : ℕ) :
    (tapeValues τ p m).drop d = tapeValues τ (p + d) (m - d) :=
  List.ext_getElem (by simp [tapeValues]) fun i _ _ ↦ by simp [tapeValues, Nat.add_assoc]

private theorem take_tapeValues (τ : ℕ → E) (p m k : ℕ) :
    (tapeValues τ p m).take k = tapeValues τ p (min k m) :=
  List.ext_getElem (by simp [tapeValues]) fun i _ _ ↦ by simp [tapeValues]

private theorem tapeValues_add (τ : ℕ → E) (p a b : ℕ) :
    tapeValues τ p (a + b) = tapeValues τ p a ++ tapeValues τ (p + a) b := by
  simp [tapeValues, List.range_add, Function.comp_def, Nat.add_assoc]

/-- The pad weights of each code switch number at least one. -/
def PadsPos : List Level → Prop
  | level :: next :: more => 1 ≤ level.padLen ∧ PadsPos (next :: more)
  | _ => True

private theorem padsPos_of_pad_pos :
    ∀ levels : List Level, (∀ l ∈ levels.dropLast, 0 < l.padLen) → PadsPos levels
  | level :: next :: more, h => ⟨h level (by simp), padsPos_of_pad_pos (next :: more) fun l hl ↦
      h l (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hl)⟩
  | [], _ => trivial
  | [_], _ => trivial

/-- A complete all-zero group stays one in a longer list. -/
private theorem badBetas_append :
    ∀ (levels : List Level) (l t : List E), badBetas levels l = true →
    badBetas levels (l ++ t) = true
  | level :: next :: more, l, t, h => by
    simp only [badBetas, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ⟨hlen, hz⟩ | h
    · refine Or.inl ⟨by simp only [List.length_append]; omega, ?_⟩
      rwa [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
    · refine Or.inr ?_
      by_cases hD : 1 + level.fold + level.logLaneLen + level.padLen +
          queryCoins level.logDomain level.queries level.queries + 1 ≤ l.length
      · rw [List.drop_append_of_le_length hD]
        exact badBetas_append _ _ _ h
      · rw [List.drop_eq_nil_of_le (by omega), badBetas_nil] at h
        exact absurd h (by simp)
  | [_], _, _, h | [], _, _, h => h

/-- A list with no complete all-zero group keeps none when ones follow it, if each code switch has
a pad weight (`PadsPos`). -/
private theorem badBetas_append_ones : ∀ (levels : List Level), PadsPos levels → ∀ (l : List E)
    (k : ℕ), badBetas levels l = false → badBetas levels (l ++ List.replicate k 1) = false
  | level :: next :: more, ⟨hpad, hpads⟩, l, k, h => by
    simp only [badBetas, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      not_le] at h ⊢
    refine ⟨?_, ?_⟩
    · by_cases hlen : 1 + level.fold + level.logLaneLen + level.padLen ≤ l.length
      · rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
        exact Or.inr (h.1.resolve_left (by omega))
      · refine (lt_or_ge (l ++ List.replicate k 1).length
          (1 + level.fold + level.logLaneLen + level.padLen)).imp id fun hle ↦ ?_
        simp only [Bool.not_eq_false', List.any_eq_true]
        simp only [List.length_append, List.length_replicate] at hle
        refine ⟨1, List.mem_iff_getElem.2 ⟨level.padLen - 1, by simp; omega, ?_⟩,
          decide_eq_true one_ne_zero⟩
        rw [List.getElem_take, List.getElem_drop,
          List.getElem_append_right (by omega), List.getElem_replicate]
    · by_cases hD : 1 + level.fold + level.logLaneLen + level.padLen +
          queryCoins level.logDomain level.queries level.queries + 1 ≤ l.length
      · rw [List.drop_append_of_le_length hD]
        exact badBetas_append_ones _ hpads _ _ h.2
      · rw [List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append, List.drop_replicate]
        have h0 := fun j ↦ badBetas_append_ones _ hpads [] j (badBetas_nil _)
        simp only [List.nil_append] at h0
        exact h0 _
  | [_], _, _, _, h | [], _, _, _, h => h

/-- **The stop and the code switches on a tape**: a code switch of the tape with all-zero pad
weights gives a complete all-zero group of the challenges. -/
theorem exists_badBetas (τ : ℕ → E) : ∀ (levels : List Level) (p : ℕ),
    (∃ ch ∈ (tailAt τ levels p).1, ∀ β ∈ ch.betas, β = 0) →
    ∃ m, badBetas levels (tapeValues τ p m) = true
  | level :: next :: more, p, ⟨ch, hch, hz⟩ => by
    simp only [tailAt, List.mem_cons] at hch
    rcases hch with rfl | hch
    · refine ⟨1 + level.fold + level.logLaneLen + level.padLen, ?_⟩
      simp only [badBetas, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine Or.inl ⟨by simp [length_tapeValues], ?_⟩
      rw [drop_tapeValues, take_tapeValues, Nat.add_sub_cancel_left, min_self]
      simp only [switchAt] at hz
      simpa [Nat.add_assoc] using hz
    · obtain ⟨m, hm⟩ := exists_badBetas τ (next :: more) _ ⟨ch, hch, hz⟩
      refine ⟨1 + level.fold + level.logLaneLen + level.padLen +
        queryCoins level.logDomain level.queries level.queries + 1 + m, ?_⟩
      simp only [badBetas, Bool.or_eq_true]
      refine Or.inr ?_
      rw [drop_tapeValues, Nat.add_sub_cancel_left]
      convert hm using 3
      simp only [switchAt]
      omega
  | [_], _, ⟨_, h, _⟩ | [], _, ⟨_, h, _⟩ => by simp [tailAt] at h

/-- **The samples of a run on a tape** are the values of the tape in order. -/
private theorem sample_eq_of_causalRun {α β : Type} (τ : ℕ → E) :
    ∀ (S : Script α) (P : PcsProgram β) (cs : Commits) (h : List Ev),
    (∀ g c, g ++ [Ev.sample c] <+: h → c = τ (sampleCount g)) →
    ∀ g c, g ++ [Ev.sample c] <+: (causalRun (onTape τ) S P cs h).1 → c = τ (sampleCount g) := by
  have step : ∀ (h : List Ev) (e : Ev), (∀ g c, g ++ [Ev.sample c] <+: h → c = τ (sampleCount g)) →
      (∀ c, e = Ev.sample c → c = τ (sampleCount h)) →
      ∀ g c, g ++ [Ev.sample c] <+: h ++ [e] → c = τ (sampleCount g) := fun h e hh he g c hg ↦ by
    rcases List.prefix_concat_iff.1 hg with h1 | h1
    · obtain ⟨rfl, h2⟩ := List.append_inj' h1 rfl
      exact he c (List.singleton_inj.1 h2).symm
    · exact hh g c h1
  intro S
  induction S with
  | ret _ => intro P cs h hh; cases P <;> exact hh
  | send x k ih =>
    intro P cs h hh
    cases P with
    | read k' => exact ih _ cs _ (step h _ hh fun c hc ↦ by cases hc)
    | _ => exact hh
  | sample k ih =>
    intro P cs h hh
    cases P with
    | sample k' => exact ih _ _ cs _ (step h _ hh fun c hc ↦ by cases hc; rfl)
    | _ => exact hh
  | grind k ih =>
    intro P cs h hh
    cases P with
    | grind _ k' => exact ih _ cs h hh
    | _ => exact hh
  | commit _ k ih =>
    intro P cs h hh
    cases P with
    | commit _ _ _ k' => exact ih _ _ h hh
    | _ => exact hh
  | query k ih =>
    intro P cs h hh
    cases P with
    | query i ps _ k' =>
      simp only [causalRun]
      split
      · exact ih _ _ cs _ (step h _ hh fun c hc ↦ by cases hc)
      · exact hh
    | _ => exact hh

private theorem sampleValues_eq (τ : ℕ → E) (G : List Ev)
    (hG : ∀ g c, g ++ [Ev.sample c] <+: G → c = τ (sampleCount g)) :
    sampleValues G = tapeValues τ 0 (sampleCount G) := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G e ih =>
    have hG' := ih fun g c hg ↦ hG g c (hg.trans (List.prefix_append G [e]))
    simp only [sampleValues, List.filterMap_append] at hG' ⊢
    rw [hG', sampleCount_append]
    cases e with
    | sample c =>
      rw [hG G c (List.prefix_refl _)]
      simp [sampleCount, tapeValues, List.range_succ]
    | _ => simp [sampleCount]

private theorem sampleCount_lt_of_prefix {g X : List Ev} {c : E} (h : g ++ [Ev.sample c] <+: X) :
    sampleCount g < sampleCount X := by
  obtain ⟨t, rfl⟩ := h
  simp only [sampleCount_append, sampleCount]
  omega

private theorem beforeSample_prefix : ∀ (H : List Ev) (q : ℕ), beforeSample H q <+: H
  | [], _ => List.prefix_refl _
  | Ev.sample _ :: _, 0 => List.nil_prefix
  | Ev.sample _ :: H, q + 1 => List.cons_prefix_cons.2 ⟨rfl, beforeSample_prefix H q⟩
  | Ev.read _ :: H, q | Ev.grind _ :: H, q | Ev.commit _ _ _ :: H, q | Ev.query _ :: H, q =>
    List.cons_prefix_cons.2 ⟨rfl, beforeSample_prefix H q⟩

/-- A prefix of `H` with at most `q` challenges is a prefix of `H` before its challenge `q`. -/
private theorem prefix_beforeSample : ∀ (H G : List Ev) (q : ℕ), G <+: H → sampleCount G ≤ q →
    G <+: beforeSample H q
  | _, [], _, _, _ => List.nil_prefix
  | [], _ :: _, _, h, _ => absurd h (by simp)
  | e :: H, e' :: G, q, h, hq => by
    obtain ⟨rfl, hGH⟩ := List.cons_prefix_cons.1 h
    cases e' with
    | sample c =>
      cases q with
      | zero => simp [sampleCount] at hq
      | succ q =>
        exact List.cons_prefix_cons.2 ⟨rfl, prefix_beforeSample H G q hGH (by
          simp only [sampleCount] at hq; omega)⟩
    | _ => exact List.cons_prefix_cons.2 ⟨rfl, prefix_beforeSample H G q hGH hq⟩

/-- `H` before its challenge `q`, for `q` below its count, is followed by that challenge. -/
private theorem beforeSample_sample : ∀ (H : List Ev) (q : ℕ), q < sampleCount H →
    sampleCount (beforeSample H q) = q ∧ ∃ c, beforeSample H q ++ [Ev.sample c] <+: H
  | [], _, h => absurd h (by simp [sampleCount])
  | Ev.sample c :: _, 0, _ => ⟨rfl, c, List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩⟩
  | Ev.sample _ :: H, q + 1, h => by
    obtain ⟨h1, c, h2⟩ := beforeSample_sample H q (by simp only [sampleCount] at h; omega)
    exact ⟨by simp [beforeSample, sampleCount, h1], c, List.cons_prefix_cons.2 ⟨rfl, h2⟩⟩
  | Ev.read _ :: H, q, h | Ev.grind _ :: H, q, h | Ev.commit _ _ _ :: H, q, h
  | Ev.query _ :: H, q, h => by
    obtain ⟨h1, c, h2⟩ := beforeSample_sample H q (by simpa only [sampleCount] using h)
    exact ⟨by simpa [beforeSample, sampleCount] using h1, c, List.cons_prefix_cons.2 ⟨rfl, h2⟩⟩

/-- **The cut of a history** is its prefix on which `bad` holds first. -/
private theorem cutAt_eq_of_first (bad : List Ev → Prop) [DecidablePred bad] :
    ∀ {H G : List Ev}, G <+: H → bad G → (∀ G', G' <+: G → G' ≠ G → ¬ bad G') → cutAt bad H = G
  | [], G, hG, _, _ => by rw [List.prefix_nil.1 hG]; rfl
  | _ :: _, [], _, hb, _ => by simp [cutAt, hb]
  | e :: H, e' :: G, hG, hb, hmin => by
    obtain ⟨rfl, hG'⟩ := List.cons_prefix_cons.1 hG
    have hnb : ¬ bad [] := hmin [] List.nil_prefix (by simp)
    simp only [cutAt, hnb, ↓reduceIte, List.cons.injEq, true_and]
    exact cutAt_eq_of_first (fun g ↦ bad (e' :: g)) hG' hb fun G' hG'' hne ↦
      hmin (e' :: G') (List.cons_prefix_cons.2 ⟨rfl, hG''⟩) (by simpa using hne)

/-- **The stopped run on a tape with a bad group**, from the run on a tape `τ'` that agrees with
`τ` before challenge `q`, if the first complete all-zero group of `τ` ends at challenge `q`. -/
theorem stopOpen_onTape {α β : Type} (levels : List Level) (S : Script α)
    (P : PcsProgram β) (cs : Commits) {τ τ' : ℕ → E} {q : ℕ} (hτ : ∀ k < q, τ k = τ' k)
    (hbad : ∀ m, badBetas levels (tapeValues τ 0 m) = true ↔ q < m) :
    stopOpen levels (causalRun (onTape τ) S P cs []) =
      if q < sampleCount (causalRun (onTape τ') S P cs []).1 then
        (beforeSample (causalRun (onTape τ') S P cs []).1 q ++ [Ev.sample (τ q)], none)
      else stopOpen levels (causalRun (onTape τ') S P cs []) := by
  set H := (causalRun (onTape τ) S P cs []).1 with hH
  set H' := (causalRun (onTape τ') S P cs []).1 with hH'
  have hagree : ∀ X : List Ev, sampleCount X ≤ q → ∀ g c, g ++ [Ev.sample c] <+: X →
      onTape τ g = onTape τ' g := fun X hX g c hg ↦ hτ _ ((sampleCount_lt_of_prefix hg).trans_le hX)
  have hcausal := causal_causalRun S P cs []
  have hprefix := prefixCausal_causalRun S P cs []
  by_cases hq' : q < sampleCount H'
  · simp only [hq', ↓reduceIte]
    have hq : q < sampleCount H := by
      by_contra hq
      have e : causalRun (onTape τ) S P cs [] = causalRun (onTape τ') S P cs [] :=
        hcausal _ _ (hagree H (by omega))
      exact hq (by rw [hH, e]; exact hq')
    obtain ⟨hcount, c, hc⟩ := beforeSample_sample H q hq
    have hB : beforeSample H q = beforeSample H' q := by
      have h₁ := prefix_beforeSample H' _ q (hprefix (onTape τ) (onTape τ') _
        (hagree _ (by omega)) (beforeSample_prefix H q)) (by omega)
      have h₂ := prefix_beforeSample H _ q (hprefix (onTape τ') (onTape τ) _
        (fun g c hg ↦ (hagree _ (beforeSample_sample H' q hq').1.le g c hg).symm)
        (beforeSample_prefix H' q)) (beforeSample_sample H' q hq').1.le
      exact h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le)
    have hval : c = τ q := by
      have := sample_eq_of_causalRun τ S P cs [] (by simp) _ c hc
      rwa [hcount] at this
    subst hval
    have hbadG : ∀ G, G <+: H → (BadHistory levels G ↔ q < sampleCount G) := fun G hG ↦ by
      rw [BadHistory, sampleValues_eq τ G fun g c hg ↦
        sample_eq_of_causalRun τ S P cs [] (by simp) g c (hg.trans hG), hbad]
    have hcut : cutAt (BadHistory levels) H = beforeSample H q ++ [Ev.sample (τ q)] := by
      refine cutAt_eq_of_first _ hc ((hbadG _ hc).2 (by simp [sampleCount_append, sampleCount,
        hcount])) fun G' hG' hne ↦ ?_
      rw [hbadG _ (hG'.trans hc)]
      rcases List.prefix_concat_iff.1 hG' with h | h
      · exact absurd h hne
      · obtain ⟨t, ht⟩ := h
        have := congrArg sampleCount ht
        rw [sampleCount_append, hcount] at this
        omega
    have hb : BadHistory levels (beforeSample H' q ++ [Ev.sample (τ q)]) :=
      hB ▸ (hbadG _ hc).2 (by simp [sampleCount_append, sampleCount, hcount])
    have hcut' : cutAt (BadHistory levels) (causalRun (onTape τ) S P cs []).1 =
        beforeSample H' q ++ [Ev.sample (τ q)] := hB ▸ hcut
    simp only [stopOpen, stopAt, hcut', hb, ↓reduceIte]
  · simp only [hq', ↓reduceIte]
    have e : causalRun (onTape τ') S P cs [] = causalRun (onTape τ) S P cs [] :=
      hcausal _ _ fun g c hg ↦ (hagree H' (by omega) g c hg).symm
    exact congrArg (stopOpen levels) e.symm

/-- **The openings of two word vectors with the same claims have one law of their stopped outputs
on every public machine** ([CFW26] Theorem 4.7, the simulator in the order of the wire). Both run
the honest opening of the claims, the claim and the two out-of-domain values of the commitment
among them, against the program of the levels. For every machine `chal` whose challenges are
functions of the history, the histories through the first all-zero group of pad weights, or the
whole histories with their results, have one law (`stopOpen`). -/
theorem openRun_stopped_evalDistEq
    {shape : Shape} (hvalid : shape.Valid) (words₁ words₂ : Vector K (2 ^ shape.n))
    {claims : List (List E × E)}
    (hclaims₁ : ∀ p ∈ claims, p.1.length = shape.n ∧
      multilinearEval (words₁.toList.map ofK) p.1 = p.2)
    (hclaims₂ : ∀ p ∈ claims, p.1.length = shape.n ∧
      multilinearEval (words₂.toList.map ofK) p.1 = p.2) (chal : List Ev → E) :
    (fun x ↦ stopOpen (Model.zkLevels shape.n shape.logInvRate)
      (openRun chal shape claims words₁ x.1 x.2)) <$> honestCoins shape =ᵈ
    (fun x ↦ stopOpen (Model.zkLevels shape.n shape.logInvRate)
      (openRun chal shape claims words₂ x.1 x.2)) <$> honestCoins shape := by
  have hs := hvalid
  obtain ⟨level, next, more, hl⟩ := exists_zkLevels_cons hs
  have hpads : PadsPos (Model.zkLevels shape.n shape.logInvRate) :=
    padsPos_of_pad_pos _ (pad_pos_of_zkLevels hs)
  have hcausal : ∀ (words : Vector K (2 ^ shape.n)) (x : LaneRandomness K × List SwitchRandomness),
      Causal (fun chal ↦ openRun chal shape claims words x.1 x.2) ∧
        PrefixCausal (fun chal ↦ openRun chal shape claims words x.1 x.2) := by
    intro words x
    simp only [openRun_eq hl]
    exact ⟨causal_causalRun _ _ _ _, prefixCausal_causalRun _ _ _ _⟩
  refine evalDistEq_stopOpen_of_causal _ _ _ (fun x ↦ (hcausal words₁ x).1)
    (fun x ↦ (hcausal words₁ x).2) (fun x ↦ (hcausal words₂ x).1)
    (fun x ↦ (hcausal words₂ x).2) (fun τ ↦ ?_) chal
  have hgood : ∀ τ : ℕ → E,
      (∀ m, badBetas (Model.zkLevels shape.n shape.logInvRate) (tapeValues τ 0 m) = false) →
      ∀ ch ∈ (tailAt τ (Model.zkLevels shape.n shape.logInvRate) 0).1, ∃ β ∈ ch.betas, β ≠ 0 := by
    intro τ hτ ch hch
    by_contra h
    obtain ⟨m, hm⟩ := exists_badBetas τ _ 0
      ⟨ch, hch, fun β hβ ↦ by_contra fun hne ↦ h ⟨β, hβ, hne⟩⟩
    simp [hτ m] at hm
  have hlaw := fun τ hτ ↦ openRun_onTape_evalDistEq hvalid words₁ words₂ hclaims₁ hclaims₂ τ
    (hgood τ hτ)
  by_cases hb : ∃ m, badBetas (Model.zkLevels shape.n shape.logInvRate) (tapeValues τ 0 m) = true
  swap
  · have h := (hlaw τ fun m ↦ by simpa using fun h ↦ hb ⟨m, h⟩).map
      (stopOpen (Model.zkLevels shape.n shape.logInvRate))
    rw [Functor.map_map, Functor.map_map] at h
    exact h
  classical
  have hmono : ∀ a b, a ≤ b →
      badBetas (Model.zkLevels shape.n shape.logInvRate) (tapeValues τ 0 a) = true →
      badBetas (Model.zkLevels shape.n shape.logInvRate) (tapeValues τ 0 b) = true :=
    fun a b hab h ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [tapeValues_add]
    exact badBetas_append _ _ _ h
  have h0 : Nat.find hb ≠ 0 := fun h ↦ by
    have := Nat.find_spec hb
    rw [h] at this
    simp [tapeValues, badBetas_nil] at this
  set q := Nat.find hb - 1 with hq
  have hbad : ∀ m,
      badBetas (Model.zkLevels shape.n shape.logInvRate) (tapeValues τ 0 m) = true ↔ q < m :=
    fun m ↦ ⟨fun h ↦ by have := Nat.find_min' hb h; omega,
      fun h ↦ hmono _ _ (by omega) (Nat.find_spec hb)⟩
  let τ' : ℕ → E := fun k ↦ if k < q then τ k else 1
  have hτ : ∀ k < q, τ k = τ' k := fun k hk ↦ by simp [τ', hk]
  have hgood' : ∀ m,
      badBetas (Model.zkLevels shape.n shape.logInvRate) (tapeValues τ' 0 m) = false := by
    intro m
    have hq' : badBetas (Model.zkLevels shape.n shape.logInvRate) (tapeValues τ 0 q) = false := by
      exact Bool.eq_false_iff.2 fun h ↦ lt_irrefl q ((hbad q).1 h)
    by_cases hm : m ≤ q
    · have e : tapeValues τ' 0 m = tapeValues τ 0 m :=
        List.ext_getElem (by simp [tapeValues]) fun i h₁ _ ↦ by
          simp only [length_tapeValues] at h₁
          simp [tapeValues, τ', show i < q by omega]
      rw [e]
      exact Bool.eq_false_iff.2 fun h ↦ absurd ((hbad m).1 h) (Nat.not_lt.2 hm)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ m by omega)
      have e : tapeValues τ' 0 (q + d) = tapeValues τ 0 q ++ List.replicate d 1 := by
        rw [tapeValues_add]
        congr 1
        · exact List.ext_getElem (by simp [tapeValues]) fun i h₁ _ ↦ by
            simp only [length_tapeValues] at h₁
            simp [tapeValues, τ', h₁]
        · exact List.ext_getElem (by simp [tapeValues]) fun i _ _ ↦ by simp [tapeValues, τ']
      rw [e]
      exact badBetas_append_ones _ hpads _ _ hq'
  have hstop : ∀ (words : Vector K (2 ^ shape.n)) (x : LaneRandomness K × List SwitchRandomness),
      stopOpen (Model.zkLevels shape.n shape.logInvRate)
        (openRun (onTape τ) shape claims words x.1 x.2) =
      (fun o : List Ev × Option (List (List E)) ↦ if q < sampleCount o.1 then
        (beforeSample o.1 q ++ [Ev.sample (τ q)], none)
        else stopOpen (Model.zkLevels shape.n shape.logInvRate) o)
        (openRun (onTape τ') shape claims words x.1 x.2) := fun _ _ ↦ by
    rw [openRun_eq hl, openRun_eq hl]
    exact stopOpen_onTape _ _ _ _ hτ hbad
  have h := (hlaw τ' hgood').map (fun o : List Ev × Option (List (List E)) ↦
    if q < sampleCount o.1 then (beforeSample o.1 q ++ [Ev.sample (τ q)], none)
    else stopOpen (Model.zkLevels shape.n shape.logInvRate) o)
  rw [Functor.map_map, Functor.map_map] at h
  convert h using 2 <;> exact funext fun x ↦ hstop _ x

end

end LeanPcs.Zk
