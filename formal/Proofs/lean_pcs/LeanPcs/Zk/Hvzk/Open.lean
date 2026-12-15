/-
  LeanPcs.Zk.Hvzk.Open

  Honest-verifier zero knowledge of the opening: level `0` joined to the levels after it.
-/

module

public import LeanPcs.Zk.Hvzk.Tail
public import LeanPcs.Zk.Hvzk.Level0
public import LeanPcs.Parameters.Shape
import LeanPcs.Sound.Chain
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Whir.Complete.Tables

/-!
# The opening

[CFW26] Theorem 4.7 at fixed challenges, over all the levels. Level `0` holds the words in its main
cells (`firstData`, word `c 2^k_0 + u` in cell `c` of lane `u`), and its claim batches the claims
`(z, y)`, `(z^(0), y_0)`, `(z^(1), y_1)` with the weight of `inputClaim` (`firstWeights`). Its
lanes are the honest lanes `Model.Prover.levelLanes` (`level0Lanes_eq_levelLanes`).

* `zkLevels_masks`: level `0` folds `k_0` variables and has six mask cells of `K`, the levels after
  it two mask cells of `E`.
* `sum_cell`, `laneSum_firstWeights`: the words in the main cells satisfy the batched claim.
* `level0NextData`, `laneSum_level0NextData`: the data of level `1`, and the completeness of the
  first code switch.
* `QueriesOk`, `ChallengesOk`, `tailOk_of_zkLevels`: the conditions on the challenges, and
  `TailOk` from them and the levels of a shape.
* `OpenView`, `openView`, `openSimulator`, `openView_evalDistEq`: the view of the opening, its
  simulator and their law.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover OracleComp Finset
open LeanVM.Protocol.Whir.Complete (dot_nil_right dot_cons)

@[expose] public section

/-! ## The levels -/

private theorem mask_zkLevelsFrom : ∀ (i mainVars aux : ℕ) (pairs : List (ℕ × ℕ)) (qs : List ℕ),
    ∀ level ∈ levelsFrom (i + 1) mainVars aux pairs qs, level.maskLen = 2
  | _, _, _, [], _ | _, _, _, _ :: _, [] => by simp [levelsFrom]
  | i, mainVars, aux, (f, logInvRate) :: ps, q :: qs => by
    intro level hlevel
    simp only [levelsFrom] at hlevel
    rcases List.mem_cons.1 hlevel with rfl | hlevel
    · simp
    · exact mask_zkLevelsFrom (i + 1) _ _ ps qs level hlevel

/-- **Level `0` folds `k_0` variables with six mask cells**, and the levels after it have two
mask cells. -/
theorem zkLevels_masks {n logInvRate : ℕ} {first : Level} {rest : List Level}
    (hl : Model.zkLevels n logInvRate = first :: rest) :
    first.fold = firstFold n ∧ first.maskLen = 6 ∧ ∀ level ∈ rest, level.maskLen = 2 := by
  unfold Model.zkLevels at hl
  split_ifs at hl
  · unfold Model.levelsWithQueries ladderShape at hl
    generalize (queryTable.getD (logInvRate - 1) []).getD (n - minVariables) [] = qs at hl
    cases qs with
    | nil => simp [levelsFrom] at hl
    | cons q qs =>
      simp only [levelsFrom] at hl
      obtain ⟨rfl, rfl⟩ := List.cons.inj hl
      exact ⟨rfl, by simp, mask_zkLevelsFrom 0 _ _ _ _⟩

/-! ## The claim of level `0` -/


/-- **The main cells of the lanes of level `0`**: main cell `c` of lane `u` holds the word
`c 2^k_0 + u`. -/
def firstData {n : ℕ} (level : Level) (words : Vector K (2 ^ n)) : List (List K) :=
  (List.range (2 ^ level.fold)).map fun u ↦
    (List.range (2 ^ level.mainVars)).map fun c ↦
      words.toArray.getD (Level.messageIndex level u c) 0

/-- **The weights of the main cells of level `0`** before `ε`, those of `inputClaim`: main cell `c`
of lane `u` weighs `c_0(i) = Σ_k ε^k eq(z^(k), i)` of its word `i = c 2^k_0 + u`. -/
def firstWeights (level : Level) (claims : List (List E × E)) (epsilon : E) : List (List E) :=
  let words := Prover.linearCombination (powers epsilon claims.length) (claims.map (eqKernel ·.1))
    (2 ^ (level.fold + level.mainVars))
  (List.range (2 ^ level.fold)).map fun u ↦
    (List.range (2 ^ level.mainVars)).map fun c ↦
      words.toArray.getD (Level.messageIndex level u c) 0


/-- **A sum over the main cells of level `0`** is the sum over the words. -/
theorem sum_cell (level : Level) (f : ℕ → E) :
    ∑ u ∈ range (2 ^ level.fold), ∑ c ∈ range (2 ^ level.mainVars),
        f (Level.messageIndex level u c) =
      ∑ i ∈ range (2 ^ (level.fold + level.mainVars)), f i := by
  rw [sum_comm, add_comm, pow_add, sum_range_blocks]
  rfl

/-- **The words satisfy the batched claim of level `0`**: if each claim holds of the words,
`Σ_u ⟨W_u, f_u⟩ = Σ_k ε^k y_k`. -/
theorem laneSum_firstWeights {n : ℕ} {level : Level}
    (hn : level.fold + level.mainVars = n) (words : Vector K (2 ^ n))
    {claims : List (List E × E)}
    (hclaims : ∀ p ∈ claims, p.1.length = n ∧ multilinearEval (words.toList.map ofK) p.1 = p.2)
    (epsilon : E) :
    laneSum (firstWeights level claims epsilon)
        ((firstData level words).map (·.map ofK)) =
      dot (powers epsilon claims.length) (claims.map (·.2)) := by
  set ww := Prover.linearCombination (powers epsilon claims.length) (claims.map (eqKernel ·.1))
    (2 ^ (level.fold + level.mainVars))
  have hP : (powers epsilon claims.length).length = claims.length := Sound.length_powersFrom _ _ _
  have harr : ∀ (l : List E) i, l.toArray.getD i 0 = l.getD i 0 := fun l i ↦ by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have harrK : ∀ i, ofK (words.toArray.getD i 0) = (words.toList.map ofK).getD i 0 := fun i ↦ by
    rw [show (0 : E) = ofK 0 from ofKHom.map_zero.symm, List.getD_map]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hword : ∀ i < 2 ^ (level.fold + level.mainVars), ww.toArray.getD i 0 =
      ∑ k ∈ range claims.length, (powers epsilon claims.length).getD k 0 *
        (eqKernel (claims.getD k ([], 0)).1).getD i 0 := fun i hi ↦ by
    rw [harr, (Sound.getD_combine hi _ _ fun v hv ↦ ?_).2, hP]
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [List.getD_eq_getElem (claims.map fun x ↦ eqKernel x.1) _ (by simpa using hk),
        List.getElem_map, List.getD_eq_getElem claims _ (by simpa using hk)]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      rw [eqKernel_length, (hclaims p hp).1, hn]
  have hmle : ∀ k < claims.length, ∑ i ∈ range (2 ^ (level.fold + level.mainVars)),
      (eqKernel (claims.getD k ([], 0)).1).getD i 0 * ofK (words.toArray.getD i 0) =
        (claims.getD k ([], 0)).2 := fun k hk ↦ by
    have hmem : claims.getD k ([], 0) ∈ claims := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨hlen, hval⟩ := hclaims _ hmem
    rw [← hval, Complete.multilinearEval_eq_sum n _ _ (by simp) hlen, hn]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Complete.getD_eqKernel _ _ (by rw [hlen]; exact mem_range.1 hi), harrK, hlen, mul_comm]
  have hdata : (firstData level words).length = 2 ^ level.fold := by simp [firstData]
  have hlen : ∀ u ∈ range (2 ^ level.fold),
      ((firstWeights level claims epsilon).getD u []).length = 2 ^ level.mainVars ∧
        (((firstData level words).map (·.map ofK)).getD u []).length =
          2 ^ level.mainVars := fun u hu ↦ by
    have hu' := mem_range.1 hu
    simp [firstWeights, firstData, List.getD_eq_getElem?_getD, hu']
  have hcell : ∀ u ∈ range (2 ^ level.fold), ∀ c ∈ range (2 ^ level.mainVars),
      ((firstWeights level claims epsilon).getD u []).getD c 0 *
          (((firstData level words).map (·.map ofK)).getD u []).getD c 0 =
        ww.toArray.getD (Level.messageIndex level u c) 0 *
          ofK (words.toArray.getD (Level.messageIndex level u c) 0) := fun u hu c hc ↦ by
    have hu' := mem_range.1 hu
    have hc' := mem_range.1 hc
    simp [firstWeights, firstData, List.getD_eq_getElem?_getD, hu', hc', ww]
  simp only [laneSum, List.length_map, hdata]
  rw [sum_congr rfl fun u hu ↦ dot_eq_sum_range (hlen u hu).1 (hlen u hu).2,
    sum_congr rfl fun u hu ↦ sum_congr rfl fun c hc ↦ hcell u hu c hc]
  rw [sum_cell level (fun i ↦ ww.toArray.getD i 0 * ofK (words.toArray.getD i 0))]
  rw [sum_congr rfl fun i hi ↦ by rw [hword i (mem_range.1 hi), sum_mul], sum_comm,
    dot_eq_sum_range hP (by simp)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  rw [show (claims.map (·.2)).getD k 0 = (claims.getD k ([], 0)).2 by
      rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
        List.getD_eq_getElem _ _ hk'],
    ← hmle k hk', mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring


/-- **The lanes of level `0` are the honest lanes**: `level0Lanes` on the words is
`Model.Prover.levelLanes` with the seeds and the masks as lists. -/
theorem level0Lanes_eq_levelLanes {n : ℕ} {level : Level} (words : Vector K (2 ^ n))
    (haux : level.auxLen = 0) {γ : List E} (hγ : γ.length = level.fold)
    (σ : Fin (γ.length + 1) → Fin 6 → K) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K) :
    level0Lanes level (firstData level words) σ seeds =
      Model.Prover.levelLanes level words.toArray ⟨seedLists seeds, maskLists σ⟩ := by
  have hM : maskLanes γ.length (maskLists σ) =
      maskLanes level.fold (maskLists σ) :=
    congrArg (fun k ↦ maskLanes k (maskLists σ)) hγ
  rw [level0Lanes, hM]
  simp only [packLanes, firstData, Model.Prover.levelLanes, maskLanes, haux]
  refine List.ext_getElem (by simp [seedLists]) fun i _ h2 ↦ ?_
  have hi : i < 2 ^ level.fold := by simpa using h2
  simp [List.take_of_length_le, List.drop_of_length_le, seedLists, hi]

/-- A row of `n` words is the column `f` of its lanes. -/
private theorem ofFn_eq_map_range {o n : ℕ} (row : Fin o → K) (f : ℕ → K) (hn : o = n)
    (hrow : ∀ u : Fin o, row u = f u) : List.ofFn row = (List.range n).map f := by
  subst hn
  exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [hrow]

/-- **The data of level `1`**: the next message `[f̄ | r̄ | s̄ | v̄ | r_ood]` of level `0`, its
folded lane in `E` and its pad, cut into lanes. -/
def level0NextData (level next : Level) (data : List (List K)) (γ betas : List E)
    (r : (Fin (γ.length + 1) → Fin 6 → K) × (Fin (2 ^ level.fold) → Fin level.seedLen → K) ×
      (Fin betas.length → E)) : List (List E) :=
  cutLanes next ((foldAll γ ((level0Lanes level data r.1 r.2.1).map (·.map ofK))).getD 0
    [] ++ List.ofFn r.2.2)

/-- **The next message of level `0` satisfies the claim of level `1`** ([CFW26] Construction 9.9,
completeness of the first code switch). If the main cells satisfy the claim
`Σ_u ⟨w_u, data_u⟩ = claim`, the lanes of level `1` satisfy `level0NextClaim` of the view of level
`0`. -/
theorem laneSum_level0NextData {level next : Level}
    (hmask : level.maskLen = 6) (haux : level.auxLen = 0) (hm : level.logDomain < 64)
    (hdim : level.laneLen ≤ 2 ^ level.logDomain)
    (hmainVars : level.mainVars = next.fold + next.mainVars)
    (hpad : level.seedMaskAuxLen + level.padLen = 2 ^ next.fold * next.auxLen)
    {data : List (List K)} {weights : List (List E)} {γ : List E} (hγ : γ.length = level.fold)
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars) {claim : E}
    (hclaim : laneSum weights (data.map (·.map ofK)) = claim) (epsilon : E) {z : List E}
    (hz : z.length = level.logLaneLen) {betas : List E} (hbetas : betas.length = level.padLen)
    (lam : E) (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 6 → K) × (Fin (2 ^ level.fold) → Fin level.seedLen → K) ×
      (Fin betas.length → E)) :
    laneSum (nextWeights level next weights epsilon γ z betas lam queries)
        (level0NextData level next data γ betas r) =
      level0NextClaim level claim epsilon lam
        (level0View level data (scaleLanes epsilon weights) γ (eqKernel z) betas queries r) := by
  rw [nextWeights, level0NextData]
  set L := level0Lanes level data r.1 r.2.1
  set sW := scaleLanes epsilon weights
  set D := data.map (·.map ofK)
  set M := (maskLanes γ.length (maskLists r.1)).map (·.map ofK)
  set S := (seedLists r.2.1).map (·.map ofK)
  have hR : L.map (·.map ofK) = packLanes level D S M := packLanes_map level ofK _ _ _
  have hsW : sW.length = 2 ^ level.fold := by simp [sW, scaleLanes, hweights]
  have hsWLen : ∀ lane ∈ sW, lane.length = 2 ^ level.mainVars + level.auxLen := fun lane h ↦ by
    rw [length_mem_scaleLanes epsilon hweightsLen lane h, haux, add_zero]
  have hD : D.length = 2 ^ level.fold := by simp [D, hdata]
  have hDLen : ∀ lane ∈ D, lane.length = 2 ^ level.mainVars + level.auxLen := fun lane h ↦ by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    rw [List.length_map, hdataLen l hl, haux, add_zero]
  have hM : M.length = 2 ^ level.fold := by simp [M, length_maskLanes, hγ]
  have hMLen : ∀ lane ∈ M, lane.length = level.maskLen := fun lane h ↦ by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    rw [List.length_map, length_mem_maskLanes r.1 l hl, hmask]
  have hS : S.length = 2 ^ level.fold := by simp [S, seedLists]
  have hSLen : ∀ lane ∈ S, lane.length = level.seedLen := fun lane h ↦ by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    rw [seedLists, List.mem_ofFn] at hl
    obtain ⟨u, rfl⟩ := hl
    rw [List.length_map, List.length_ofFn]
  have hRLen : ∀ lane ∈ L.map (·.map ofK), lane.length = level.laneLen := by
    rw [hR]; exact length_mem_packLanes level hDLen hSLen hMLen
  have hRc : (L.map (·.map ofK)).length = 2 ^ γ.length := by
    rw [hR]; simp [packLanes, hD, hS, hM, hγ]
  have hWLen : ∀ lane ∈ levelWeights level sW, lane.length = level.laneLen :=
    length_mem_levelWeights (.inr hmask) hsWLen
  have hWc : (levelWeights level sW).length = 2 ^ γ.length := by
    simp [levelWeights, packLanes, maskWeights, hsW, hγ]
  set weight := (foldAll γ (levelWeights level sW)).getD 0 []
  set lane := (foldAll γ (L.map (·.map ofK))).getD 0 [] with hlaneDef
  have hweight : weight.length = level.laneLen :=
    length_getD_of_forall (foldAll_length γ hWLen)
      (by rw [length_foldAll γ hWc]; exact Nat.one_pos)
  have hlane : lane.length = level.laneLen :=
    length_getD_of_forall (foldAll_length γ hRLen)
      (by rw [length_foldAll γ hRc]; exact Nat.one_pos)
  have hmsg : level.laneLen + level.padLen = (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold := by
    rw [Level.laneLen, add_assoc, hpad, hmainVars, pow_add]; ring
  have hround : roundClaim ((level0View level data sW γ (eqKernel z) betas queries
      r).1.1 + epsilon * claim) (List.ofFn (level0View level data sW γ (eqKernel z)
      betas queries r).1.2) γ = dot weight lane := by
    rw [← roundClaim_laneRounds γ hWLen hRLen hWc hRc]
    have hsum : laneSum (levelWeights level sW) (L.map (·.map ofK)) =
        (level0View level data sW γ (eqKernel z) betas queries r).1.1 +
          epsilon * claim := by
      rw [hR, laneSum_packLanes (half := 3) hmask (by decide) hD hDLen hsW hsWLen hS hSLen hM
        hMLen, laneSum_scaleLanes, hclaim]
      rfl
    rw [hsum]
    simp only [level0View, ofFn_getD_laneRounds]
    rfl
  rw [laneSum_cutLanes next (by
      simp only [Model.messageWeight, List.length_append, List.length_map, List.length_zipIdx,
        hweight, hbetas, hmsg]) (by
      rw [List.length_append, hlane, List.length_ofFn, hbetas, hmsg]),
    dot_messageWeight hm hdim hweight hlane hz lam queries]
  simp only [level0NextClaim]
  rw [hround]
  congr 1
  rw [dot_eq_sum_range (p := queries.length) (Sound.length_powersFrom _ _ _) (by simp)]
  refine sum_congr rfl fun q hq ↦ ?_
  have hq := mem_range.1 hq
  rw [List.getD_eq_getElem (List.ofFn _) _ (by simpa using hq), List.getElem_ofFn,
    List.getD_eq_getElem _ _ hq]
  congr 1
  rw [ofFn_eq_map_range ((level0View level data sW γ (eqKernel z) betas queries r).2.2
      ⟨q, hq⟩) (fun u ↦ laneValue level (L.getD u []) queries[q]) (n := 2 ^ γ.length) (by rw [hγ])
      fun u ↦ rfl,
    List.map_map, dot_eq_sum_range (p := 2 ^ γ.length) (eqKernel_length γ) (by simp), hlaneDef,
    laneValue_foldAll level γ hRLen hRc]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  congr 1
  rw [List.getD_eq_getElem ((List.range _).map _) _ (by simpa using hu), List.getElem_map,
    List.getElem_range]
  simp only [Function.comp_apply]
  rw [ofK_laneValue]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[u]? <;> rfl

/-! ## The challenges -/

/-- The positions of a level as `sampleQueries` draws them: `t` positions in the domain. -/
def QueriesOk (level : Level) (queries : List ℕ) : Prop :=
  queries.length = level.queries ∧ ∀ p ∈ queries, p < 2 ^ level.logDomain

/-- **The challenges of each level** have its lengths, `|γ| = k_i`, `|z| = ⌈log₂ dim_i⌉`,
`|β| = |r_ood,i|` and `QueriesOk`, and the pad weights of each code switch are not all zero. The
first record is that of level `0`. -/
def ChallengesOk : List Level → List SwitchChallenges → LastChallenges → Prop
  | [last], [], c => c.γ.length = last.fold ∧ QueriesOk last c.queries
  | level :: next :: more, ch :: cs, c => ch.γ.length = level.fold ∧
      ch.z.length = level.logLaneLen ∧ ch.betas.length = level.padLen ∧ (∃ β ∈ ch.betas, β ≠ 0) ∧
      QueriesOk level ch.queries ∧ ChallengesOk (next :: more) cs c
  | _, _, _ => False

private theorem positionsOk_of_queriesOk {level : Level} {queries : List ℕ}
    (h : QueriesOk level queries) : PositionsOk level queries := by
  have := (List.dedup_sublist queries).length_le
  have := h.1
  exact ⟨h.2, by simp only [Level.seedLen]; omega⟩

private theorem tailOk_of : ∀ (levels : List Level) (cs : List SwitchChallenges)
    (c : LastChallenges), (∀ level ∈ levels, level.maskLen = 2 ∧ level.logDomain < 64 ∧
      level.laneLen < 2 ^ level.logDomain) → ShapeChain levels →
    ChallengesOk levels cs c → TailOk levels cs c
  | [last], [], c, hall, _, ⟨hγ, hq⟩ => by
    obtain ⟨hmask, hdomain, hdim⟩ := hall last List.mem_cons_self
    exact ⟨hmask, hdomain, hdim, hγ, positionsOk_of_queriesOk hq⟩
  | level :: next :: more, ch :: cs, c, hall, ⟨hmainVars, hpad, hchain⟩,
      ⟨hγ, hz, hbetasLen, hbetas, hq, h⟩ => by
    obtain ⟨hmask, hdomain, hdim⟩ := hall level List.mem_cons_self
    exact ⟨hmask, hdomain, hdim, hmainVars, hpad, hγ, hz, hbetasLen, hbetas,
      positionsOk_of_queriesOk hq,
      tailOk_of (next :: more) cs c (fun l hl ↦ hall l (List.mem_cons_of_mem _ hl)) hchain h⟩
  | [], _, _, _, _, h | [_], _ :: _, _, _, _, h | _ :: _ :: _, [], _, _, _, h => h.elim

/-- **`TailOk` from the levels of a shape in scope** and conditions on the challenges only. -/
theorem tailOk_of_zkLevels {n logInvRate : ℕ} (hs : Shape.Valid ⟨n, logInvRate⟩) {first : Level}
    {levels : List Level} (hl : Model.zkLevels n logInvRate = first :: levels)
    {cs : List SwitchChallenges}
    {c : LastChallenges} (h : ChallengesOk levels cs c) : TailOk levels cs c := by
  have hchain := shapeChain_zkLevels hs
  rw [hl] at hchain
  refine tailOk_of levels cs c (fun level hlevel ↦ ?_) ?_ h
  · have hmem : level ∈ Model.zkLevels n logInvRate := by
      rw [hl]; exact List.mem_cons_of_mem _ hlevel
    exact ⟨(zkLevels_masks hl).2.2 level hlevel, logDomain_lt_of_zkLevels hs hmem,
      dimension_lt_of_zkLevels hs hmem⟩
  · match levels, hchain with
    | [], _ | [_], _ => trivial
    | _ :: _ :: _, ⟨_, _, hchain⟩ => exact hchain

/-! ## The opening -/

/-- The type of the view of the opening: the view of level `0` and the views of the levels after
it. -/
def OpenView : List Level → List SwitchChallenges → LastChallenges → Type
  | level :: next :: more, ch :: cs, c =>
    Level0View level ch.γ ch.queries × TailView (next :: more) cs c
  | _, _, _ => PUnit

/-- **The view of the opening** of the words with the claims `(z^(k), y_k)`. Level `0` draws its
masks, seeds and pad, with a seed for each lane, and passes its weights before `ε` (`nextWeights`)
and its next message (`level0NextData`) to the levels after it. -/
def openView (shape : Shape) (words : Vector K (2 ^ shape.n)) (claims : List (List E × E)) :
    (levels : List Level) → (cs : List SwitchChallenges) → (c : LastChallenges) →
    ProbComp (OpenView levels cs c)
  | level :: next :: more, ch :: cs, c => do
    let r ← $ᵗ ((Fin (ch.γ.length + 1) → Fin 6 → K) ×
      (Fin (2 ^ level.fold) → Fin level.seedLen → K) × (Fin ch.betas.length → E))
    (fun t ↦ (level0View level (firstData level words)
        (scaleLanes ch.epsilon (firstWeights level claims ch.epsilon))
        ch.γ (eqKernel ch.z) ch.betas ch.queries r, t)) <$>
      tailView (next :: more) cs c
        (nextWeights level next (firstWeights level claims ch.epsilon) ch.epsilon
          ch.γ ch.z ch.betas ch.lam ch.queries)
        (level0NextData level next (firstData level words) ch.γ ch.betas r)
  | [], _, _ | [_], _, _ | _ :: _ :: _, [], _ => pure PUnit.unit

/-- **The simulator of the opening**. Level `0` runs `level0Simulator`, and the levels after it
run `tailSimulator` on the public weights and on the claim `level0NextClaim` of the simulated view
at the batched value `Σ_k ε^k y_k` of the claims. -/
def openSimulator (claims : List (List E × E)) :
    (levels : List Level) → (cs : List SwitchChallenges) → (c : LastChallenges) →
    ProbComp (OpenView levels cs c)
  | level :: next :: more, ch :: cs, c => do
    let view ← level0Simulator level ch.γ ch.queries
    (fun t ↦ (view, t)) <$> tailSimulator (next :: more) cs c
      (nextWeights level next (firstWeights level claims ch.epsilon) ch.epsilon
        ch.γ ch.z ch.betas ch.lam ch.queries)
      (level0NextClaim level (dot (powers ch.epsilon claims.length) (claims.map (·.2)))
        ch.epsilon ch.lam view)
  | [], _, _ | [_], _, _ | _ :: _ :: _, [], _ => pure PUnit.unit

/-- **The opening is zero knowledge** ([CFW26] Theorem 4.7 with Lemma 6.5, Lemma 9.4, Lemma 9.10 and
Lemma 7.3 at fixed challenges). For a valid shape, any words, claims that hold of the words and
challenges that satisfy `ChallengesOk`, the view of the opening has the law of `openSimulator`,
which reads the claims and the challenges only. -/
theorem openView_evalDistEq {shape : Shape}
    (hvalid : shape.Valid) (words : Vector K (2 ^ shape.n)) {claims : List (List E × E)}
    (hclaims : ∀ p ∈ claims, p.1.length = shape.n ∧
      multilinearEval (words.toList.map ofK) p.1 = p.2)
    {cs : List SwitchChallenges} {c : LastChallenges}
    (hc : ChallengesOk (Model.zkLevels shape.n shape.logInvRate) cs c) :
    openView shape words claims (Model.zkLevels shape.n shape.logInvRate) cs c =ᵈ
      openSimulator claims (Model.zkLevels shape.n shape.logInvRate) cs c := by
  have hs := hvalid
  obtain ⟨level, next, more, hl⟩ := exists_zkLevels_cons hs
  have hmem : level ∈ Model.zkLevels shape.n shape.logInvRate := by
    rw [hl]; exact List.mem_cons_self
  obtain ⟨-, hmask, -⟩ := zkLevels_masks hl
  obtain ⟨hn, haux⟩ := zkLevels_head hs hl
  have hm := logDomain_lt_of_zkLevels hs hmem
  have hdim := dimension_lt_of_zkLevels hs hmem
  have hchain := shapeChain_zkLevels hs
  rw [hl] at hchain
  obtain ⟨hmainVars, hpad, -⟩ := hchain
  have htail : ChallengesOk (next :: more) cs.tail c → TailOk (next :: more) cs.tail c :=
    tailOk_of_zkLevels hs hl
  rw [hl] at hc ⊢
  obtain ⟨ch, cs, rfl⟩ : ∃ ch cs', cs = ch :: cs' := by
    cases cs with
    | nil => exact hc.elim
    | cons ch cs => exact ⟨ch, cs, rfl⟩
  obtain ⟨hγ, hz, hbetasLen, hbetas, hq, hc⟩ := hc
  obtain ⟨hpos, hcount⟩ := positionsOk_of_queriesOk hq
  have hdata : (firstData level words).length = 2 ^ level.fold := by simp [firstData]
  have hdataLen : ∀ lane ∈ firstData level words, lane.length = 2 ^ level.mainVars := by
    simp [firstData]
  have hW : (firstWeights level claims ch.epsilon).length = 2 ^ level.fold := by
    simp [firstWeights]
  have hWLen : ∀ lane ∈ firstWeights level claims ch.epsilon,
      lane.length = 2 ^ level.mainVars := by
    simp [firstWeights]
  refine bind_prod_evalDistEq _ _ _ (level0View_evalDistEq hmask haux hm
    hdim hdata hdataLen (by simp [scaleLanes, hW]) (length_mem_scaleLanes _ hWLen)
    hγ _ hbetas hpos hcount) _ _ fun r ↦
  tailView_evalDistEq (next :: more) cs c (htail hc) rfl
    (length_cutLanes _ _) (length_mem_cutLanes _ _) (length_cutLanes _ _)
    (length_mem_cutLanes _ _)
    (laneSum_level0NextData hmask haux hm hdim.le hmainVars hpad hγ hdata
      hdataLen hW hWLen (laneSum_firstWeights hn words hclaims
        ch.epsilon) ch.epsilon hz hbetasLen ch.lam ch.queries r)

end

end LeanPcs.Zk
