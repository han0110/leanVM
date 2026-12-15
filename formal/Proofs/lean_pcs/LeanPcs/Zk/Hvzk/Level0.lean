/-
  LeanPcs.Zk.Hvzk.Level0

  Honest-verifier zero knowledge of level `0` of the opening: the joint law of the mask messages,
  the padded answer of the code switch and the rows on the wire.
-/

module

public import LeanPcs.Zk.Hvzk.Level
import LeanVM.Protocol.Whir.Complete.Tables

/-!
# Level `0`

[CFW26] Lemma 6.5 and Lemma 9.10 at fixed challenges, in the sequential form of Theorem 4.7, for
level `0`. The lanes of level `0` are in `K` (`level0Lanes`): lane `u` has its main cells, its seed
`r_u`, the six cells of its mask `s_u` and no aux cell. The randomness is the masks, the seed of
each lane and the pad `r_ood` of the next message. The commitment's values `y_0`, `y_1` are public,
so the claim of level `0` is public, and the view holds no commitment answer.

* `level0Lanes`, `level0View`, `level0Simulator`: the lanes, the view of level `0` and its
  simulator. The simulator reads the level, the challenges and the queried leaves, and nothing of
  the words.
* `level0View_evalDistEq`: for all main cells and weights, all challenges, pad weights not all zero
  and at most `t + 1` distinct leaves, the view has the law of the simulator.
* `level0NextClaim`: the claim of level `1`, a function of the view, the claim and the challenges.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanPcs LeanPcs.Prover
  OracleComp Finset
open LeanVM.Protocol.Whir.Complete (sumE_eq)

@[expose] public section

variable (level : Level)

/-! ## The view of level `0` -/

/-- The seeds of the lanes as the cell lists of `Prover.LaneRandomness`. -/
def seedLists {α : Type} {o t : ℕ} (seeds : Fin o → Fin t → α) : List (List α) :=
  List.ofFn fun s ↦ List.ofFn (seeds s)

/-- **The lanes of level `0`**, `[f_u | r_u | s_u]`: the main cells `data u`, the seed of lane
`u` and the mask cells of `σ`, in `K`. -/
def level0Lanes {γ : List E} (data : List (List K)) (σ : Fin (γ.length + 1) → Fin 6 → K)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K) : List (List K) :=
  packLanes level data (seedLists seeds) (maskLanes γ.length (maskLists σ))

/-- The type of the view of level `0`: the mask sum and the round messages, the padded answer and
the rows on the wire, `2^k_0` words of `K` each. -/
abbrev Level0View (γ : List E) (queries : List ℕ) : Type :=
  (E × (Fin γ.length → E × E)) × E × (Fin queries.length → Fin (2 ^ level.fold) → K)

/-- **The view of level `0`** on the main cells `data u` with the weights `weights` of the main
cells, the challenges `γ`, the out-of-domain weights `eqZ`, the pad weights `betas` and the leaves
in sample order. It is the mask sum `Σ_u ⟨sl(u), s_u⟩`, the round messages `(c_0, c_2)`, the
answer `⟨eq(z, ·), F⟩ + Σ_j β_j r_ood[j]` and the value of each lane at each leaf. -/
def level0View (data : List (List K)) (weights : List (List E)) (γ eqZ betas : List E)
    (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 6 → K) × (Fin (2 ^ level.fold) → Fin level.seedLen → K) ×
      (Fin betas.length → E)) : Level0View level γ queries :=
  let lanes := level0Lanes level data r.1 r.2.1
  ((∑ u ∈ range (2 ^ level.fold), dot ((maskWeights level.maskLen 0 level.fold).getD u [])
      (((maskLanes γ.length (maskLists r.1)).map (·.map ofK)).getD u []),
    fun j ↦ (laneRounds γ (levelWeights level weights) (lanes.map (·.map ofK))).getD j 0),
    dot eqZ ((foldAll γ (lanes.map (·.map ofK))).getD 0 []) + dot betas (List.ofFn r.2.2),
    fun q u ↦ laneValue level (lanes.getD u []) queries[q])

/-- **The simulator of level `0`**: a uniform mask sum and round messages, a uniform answer and
uniform values of each lane at the distinct leaves, copied in sample order. -/
def level0Simulator (γ : List E) (queries : List ℕ) : ProbComp (Level0View level γ queries) :=
  do
  let transcript ← $ᵗ (E × (Fin γ.length → E × E))
  let values ← $ᵗ (Fin (2 ^ level.fold) → Fin queries.dedup.length → K)
  let answer ← $ᵗ E
  return (transcript, answer, fun q u ↦ values u (dedupIndex queries q))

/-- **The claim of level `1`** ([CFW26] Construction 9.9): the claim after the rounds from
`μ~ + ε μ`, plus `λ y`, plus `Σ_q λ^(q+2) ⟨eq(γ, ·), leaf_q⟩`. It reads the view, the claim `μ`
and the challenges only. -/
def level0NextClaim {γ : List E} {queries : List ℕ} (claim epsilon lam : E)
    (view : Level0View level γ queries) : E :=
  roundClaim (view.1.1 + epsilon * claim) (List.ofFn view.1.2) γ + lam * view.2.1 +
    dot (powersFrom (lam * lam) lam queries.length)
      (List.ofFn fun q ↦ dot (eqKernel γ) ((List.ofFn (view.2.2 q)).map ofK))

/-! ## The proof -/

private theorem map_zipWith_append {α β : Type} (f : α → β) :
    ∀ A B : List (List α), (List.zipWith (· ++ ·) A B).map (·.map f) =
      List.zipWith (· ++ ·) (A.map (·.map f)) (B.map (·.map f))
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: A, b :: B => by simp [map_zipWith_append f A B]

/-- `packLanes` commutes with a map of the cells. -/
theorem packLanes_map {α β : Type} (f : α → β) (data S M : List (List α)) :
    (packLanes level data S M).map (·.map f) =
      packLanes level (data.map (·.map f)) (S.map (·.map f)) (M.map (·.map f)) := by
  simp only [packLanes, map_zipWith_append, List.map_map, Function.comp_def, List.map_take,
    List.map_drop]

variable {level}

/-- **Level `0` is zero knowledge** ([CFW26] Lemma 6.5 and Lemma 9.10 at fixed challenges). For
all main cells `data u` of `2^μ` words each and weights of the main cells, all challenges `γ`,
`z`, pad weights `β` not all zero and leaves in sample order with at most `t + 1` distinct leaves
of the domain, the mask messages, the padded answer and the rows of uniform masks, seeds and pad
have the law of `level0Simulator`. -/
theorem level0View_evalDistEq
    (hmask : level.maskLen = 6) (haux : level.auxLen = 0) (hm : level.logDomain < 64)
    (hdim : level.laneLen < 2 ^ level.logDomain) {data : List (List K)}
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars) {weights : List (List E)}
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars) {γ : List E}
    (hγ : γ.length = level.fold) (eqZ : List E) {betas : List E} (hbetas : ∃ β ∈ betas, β ≠ 0)
    {queries : List ℕ} (hqueries : ∀ p ∈ queries, p < 2 ^ level.logDomain)
    (hcount : queries.dedup.length ≤ level.seedLen) :
    level0View level data weights γ eqZ betas queries <$> ($ᵗ _) =ᵈ
      level0Simulator level γ queries := by
  let M : (Fin (γ.length + 1) → Fin 6 → K) → List (List K) := fun σ ↦
    maskLanes γ.length (maskLists σ)
  let D : E × (Fin γ.length → E × E) := ((0 : E), fun j ↦
    (laneRounds γ weights (data.map (·.map ofK))).getD j 0)
  let tr : (Fin (γ.length + 1) → Fin 6 → K) → E × (Fin γ.length → E × E) := fun σ ↦
    D + maskMessages level.maskLen γ ((M σ).map (·.map ofK))
  let Q : (Fin (γ.length + 1) → Fin 6 → K) → Fin (2 ^ level.fold) → Fin queries.dedup.length → K :=
    fun σ u b ↦ laneValue level ((packLanes level data
      (List.replicate (2 ^ level.fold) (List.replicate level.seedLen 0)) (M σ)).getD u [])
      (dedupPoints queries b)
  let copy : (Fin (2 ^ level.fold) → Fin queries.dedup.length → K) → Fin queries.length →
      Fin (2 ^ level.fold) → K :=
    fun values q u ↦ values u (dedupIndex queries q)
  let col : (Fin (γ.length + 1) → Fin 6 → K) → (Fin (2 ^ level.fold) → Fin level.seedLen → K) →
      Fin queries.length → Fin (2 ^ level.fold) → K := fun σ seeds ↦
    copy fun u ↦ Q σ u + seedPart level (dedupPoints queries) (seeds u)
  let ans : (Fin (γ.length + 1) → Fin 6 → K) → (Fin (2 ^ level.fold) → Fin level.seedLen → K) →
      (Fin betas.length → E) → E := fun σ seeds θ ↦
    dot eqZ ((foldAll γ ((level0Lanes level data σ seeds).map (·.map ofK))).getD 0 [])
      + dot betas (List.ofFn θ)
  have hML : ∀ σ, (M σ).length = 2 ^ level.fold := fun σ ↦ by
    simp only [M]; rw [length_maskLanes, hγ]
  have hdataLen' : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen := fun lane h ↦ by
    rw [hdataLen lane h, haux, add_zero]
  have hview : level0View level data weights γ eqZ betas queries =
      fun r ↦ (tr r.1, ans r.1 r.2.1 r.2.2, col r.1 r.2.1) := by
    funext r
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · dsimp only [level0View, level0Lanes]
      rw [packLanes_map]
      refine levelTranscript_eq level (half := 3) hmask le_rfl hγ (by simp [hdata])
        (fun lane hlane ↦ ?_) hweights (fun lane h ↦ by rw [hweightsLen lane h, haux, add_zero])
        (by simp [length_maskLanes, hγ]) (fun lane hlane ↦ ?_) (by simp [seedLists])
        (fun lane hlane ↦ ?_)
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hlane
        rw [List.length_map, hdataLen' l hl]
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hlane
        rw [List.length_map, length_mem_maskLanes r.1 l hl, hmask]
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hlane
        rw [seedLists, List.mem_ofFn] at hl
        obtain ⟨u, rfl⟩ := hl
        rw [List.length_map, List.length_ofFn]
    · funext q u
      have hS : (seedLists r.2.1).getD u [] = List.ofFn (r.2.1 u) := by
        rw [seedLists, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      have hmain : ((data.getD u []).take (2 ^ level.mainVars)).length = 2 ^ level.mainVars := by
        rw [List.length_take, length_getD_of_forall hdataLen (by omega)]
        omega
      dsimp only [level0View, level0Lanes, col, copy, Q]
      rw [getD_packLanes level (by simp [seedLists, hdata]) (by rw [hML, hdata]),
        getD_packLanes level (by simp [hdata]) (by rw [hML, hdata]), hS,
        List.getD_eq_getElem (List.replicate _ _) _ (by simp), List.getElem_replicate,
        laneValue_seeds level _ _ _ hmain]
      simp only [M, Pi.add_apply, dedupPoints, dedup_getElem_dedupIndex, seedPart,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  -- The masks give uniform messages ([CFW26] Lemma 6.2).
  have htr : tr <$> ($ᵗ (Fin (γ.length + 1) → Fin 6 → K)) =ᵈ
      ($ᵗ (E × (Fin γ.length → E × E))) := by
    have h := ((LeanPcs.maskMessages_level0_evalDistEq γ).map (D + ·)).trans
      (SampleableType.map_uniformSample_evalDistEq_of_bijective (AddGroup.addLeft_bijective D))
    rw [Functor.map_map] at h
    convert h using 2
    funext σ
    simp only [tr, M, hmask, maskLists]
  -- The seeds give uniform values at the distinct leaves ([CFW26] Lemma 3.29).
  have hx : Function.Surjective (seedPart level (F := K) (dedupPoints queries)) :=
    LeanPcs.seedPart_surjective level K _ hm hdim hcount
      (fun b ↦ hqueries _ (List.mem_dedup.1 (List.getElem_mem b.isLt)))
      (dedupPoints_injective queries)
  have hcol : ∀ σ, col σ <$> ($ᵗ (Fin (2 ^ level.fold) → Fin level.seedLen → K)) =ᵈ
      copy <$> ($ᵗ (Fin (2 ^ level.fold) → Fin queries.dedup.length → K)) := fun σ ↦ by
    have h := (seedLanes_evalDistEq hx (Q σ)).map copy
    simp only [Functor.map_map] at h
    exact h
  -- The pad gives a uniform answer ([CFW26] Lemma 9.4).
  have hans : ∀ σ seeds, ans σ seeds <$> ($ᵗ (Fin betas.length → E)) =ᵈ ($ᵗ E) :=
    fun σ seeds ↦ switchOod_evalDistEq eqZ _ hbetas
  have hinner : ∀ σ,
      (fun p : (Fin (2 ^ level.fold) → Fin level.seedLen → K) × (Fin betas.length → E) ↦
      (col σ p.1, ans σ p.1 p.2)) <$> ($ᵗ _) =ᵈ
      (do let c ← copy <$> ($ᵗ (Fin (2 ^ level.fold) → Fin queries.dedup.length → K))
          let y ← $ᵗ E; return (c, y)) :=
    fun σ ↦ map_prod_evalDistEq (col σ) _ (hcol σ) (ans σ) _ (hans σ)
  have houter := map_prod_evalDistEq (M := Fin (γ.length + 1) → Fin 6 → K)
    (R := (Fin (2 ^ level.fold) → Fin level.seedLen → K) × (Fin betas.length → E)) tr _ htr
    (fun σ p ↦ (col σ p.1, ans σ p.1 p.2)) _ hinner
  have hmap := houter.map fun t ↦ (t.1, t.2.2, t.2.1)
  rw [Functor.map_map] at hmap
  rw [hview]
  refine hmap.trans ?_
  convert EvalDistEq.refl (level0Simulator level γ queries) using 1
  simp only [level0Simulator, map_bind, bind_assoc, map_pure, bind_map_left, pure_bind]
  rfl

end

end LeanPcs.Zk
