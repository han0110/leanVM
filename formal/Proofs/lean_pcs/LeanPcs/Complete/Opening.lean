/-
  LeanPcs.Complete.Opening

  The honest opening of leanPCS follows the verifier's program on every challenge sequence.
-/

module

public import LeanPcs.Complete.Levels
import LeanPcs.Parameters.Shape
import LeanVM.Protocol.Verifier.EqKernel

/-!
# The honest opening

Level `0` of the honest opening: its lanes satisfy the batch `inputClaim` of the claims of the
words, and each leaf of the commitment of `Model.Prover.commit` is its row of one word a lane and
folds by `eq(γ, ·)` to the value of the folded lanes. The levels after it follow by
`follows_levels`.

* `laneSum_inputClaim`: the lanes of level `0` satisfy the batched claim.
* `switchLeaves_first`: the leaves of the commitment of level `0`.
* `levelOk_of_zkLevels`: the facts of each level in scope.
* `follows_proveWhir`: the honest program follows `whirLevels` from the commitment of level `0`.
-/

namespace LeanPcs.Complete

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover LeanPcs.Zk Finset

@[expose] public section


/-! ## The claim of level `0` -/

/-- **The lanes of level `0` satisfy the batched claim** `Σ_u ⟨W_u, lane_u⟩ = Σ_k ε^k y_k` if each
claim holds of the words: the weights of `inputClaim` are zero on the seed and mask cells. -/
theorem laneSum_inputClaim {n : ℕ} {first : Level}
    (hn : first.fold + first.mainVars = n) (haux : first.auxLen = 0)
    (words : Vector K (2 ^ n)) (r : LaneRandomness K) {claims : List (List E × E)}
    (hclaims : ∀ p ∈ claims, p.1.length = n ∧
      multilinearEval (words.toList.map ofK) p.1 = p.2) (ε : E) :
    laneSum (Model.inputClaim first claims ε).weights
        ((Model.Prover.levelLanes first words.toArray r).map (·.map ofK)) =
      (Model.inputClaim first claims ε).value := by
  have h := laneSum_firstWeights hn words hclaims ε
  simp only [Model.inputClaim]
  rw [← h]
  simp only [laneSum, List.length_map, Model.Prover.levelLanes, firstData, firstWeights,
    List.length_range]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  simp only [Model.laneWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, Option.map_some, Option.getD_some, haux, List.range_zero, List.map_nil,
    List.append_nil, List.map_append, List.append_assoc]
  rw [dot_append_append _ _ (by simp), dot_replicate_zero, add_zero]

/-! ## The commitment of level `0` -/

/-- **Entry `u` of a leaf of level `0`** is the value of lane `u` at the leaf's position. -/
theorem getD_firstWord {shape : Shape} {first : Level}
    (hm : first.logDomain < 64) (hdim : first.laneLen ≤ 2 ^ first.logDomain)
    {lanes : List (List K)} (hlen : ∀ lane ∈ lanes, lane.length = first.laneLen)
    {q : ℕ} (hq : q < 2 ^ first.logDomain) {u : ℕ} (hu : u < lanes.length) :
    ((level0Commit shape first lanes).2.2 q).getD u 0 =
      laneValue first (lanes.getD u []) q := by
  simp only [level0Commit, Model.Prover.firstWord]
  rw [List.getD_eq_getElem _ _ (by simpa using hu)]
  simp only [List.getElem_map]
  rw [encode_getD hm hdim (by simp [hlen _ (List.getElem_mem hu)]) hq,
    ← ofK_laneValue, List.getD_eq_getElem _ _ hu]
  rfl

/-- Each lane of level `0` has `dim_0` cells if its coins fit. -/
theorem length_mem_levelLanes_of_lanesFit {n : ℕ} {first : Level}
    (words : Vector K (2 ^ n)) {r : LaneRandomness K} (hr : LanesFit first r) :
    ∀ lane ∈ Model.Prover.levelLanes first words.toArray r, lane.length = first.laneLen := by
  intro lane hlane
  simp only [Model.Prover.levelLanes, List.mem_map, List.mem_range] at hlane
  obtain ⟨u, hu, rfl⟩ := hlane
  simp only [List.length_append, List.length_map, List.length_range, hr.1 _ hu,
    length_laneMask u hr.2, Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

/-- **The facts of each level in scope.** -/
theorem levelOk_of_zkLevels {n logInvRate : ℕ} (hs : Shape.Valid ⟨n, logInvRate⟩) {level : Level}
    (hl : level ∈ Model.zkLevels n logInvRate) : LevelOk level :=
  ⟨logDomain_lt_of_zkLevels hs hl, (dimension_lt_of_zkLevels hs hl).le,
    Nat.one_le_iff_ne_zero.mp (queries_pos_of_zkLevels hs hl), length_maskWeight_of_zkLevels hs hl⟩

/-- **The leaves of the commitment of level `0`**: each is its own row and folds by `eq(γ, ·)` to
the value of the folded lanes at its position. -/
theorem switchLeaves_first {shape : Shape}
    (hvalid : shape.Valid) {first : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = first :: rest) (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) (hr : LanesFit first r) :
    SwitchLeaves 0 first ((Model.Prover.levelLanes first words.toArray r).map (·.map ofK))
      [level0Commit shape first (Model.Prover.levelLanes first words.toArray r)] := by
  have hs := hvalid
  obtain ⟨hfold, -, -⟩ := zkLevels_masks hl
  have hmem : first ∈ Model.zkLevels shape.n shape.logInvRate := by
    rw [hl]; exact List.mem_cons_self
  obtain ⟨hm, hdim, -, -⟩ := levelOk_of_zkLevels hs hmem
  have hlanes : shape.lanes = 2 ^ first.fold := by rw [hfold]; rfl
  have hLc : (Model.Prover.levelLanes first words.toArray r).length = shape.lanes := by
    simp [Model.Prover.levelLanes, hlanes]
  have hLlen := length_mem_levelLanes_of_lanesFit words hr
  refine ⟨_, rfl, rfl, fun q hq ↦ ?_⟩
  have hlenW : ((level0Commit shape first (Model.Prover.levelLanes first words.toArray r)).2.2
      q).length = shape.lanes := by
    simp only [level0Commit, Model.Prover.firstWord, List.length_map, hLc]
  refine ⟨hlenW.ge, List.take_of_length_le hlenW.le, fun γ hγ ↦ ?_⟩
  have hLE : ∀ lane ∈ (Model.Prover.levelLanes first words.toArray r).map (·.map ofK),
      lane.length = first.laneLen := by
    simp only [List.mem_map]
    rintro _ ⟨lane, hlane, rfl⟩
    rw [List.length_map, hLlen lane hlane]
  simp only [Model.leafLanes, ↓reduceIte]
  rw [laneValue_foldAll first γ hLE (by rw [List.length_map, hLc, hlanes, hγ]) q,
    dot_eq_sum_range (p := 2 ^ γ.length) (LeanVM.Protocol.Verifier.eqKernel_length γ)
      (by rw [List.length_map, hlenW, hlanes, hγ])]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu : u < (Model.Prover.levelLanes first words.toArray r).length := by
    rw [hLc, hlanes, ← hγ]; exact mem_range.1 hu
  rw [show (0 : E) = ofK 0 from ofKHom.map_zero.symm, List.getD_map,
    getD_firstWord hm hdim hLlen hq hu, ofK_laneValue,
    ← List.getD_map (f := List.map ofK)]
  rfl

/-! ## The opening -/

/-- **The honest opening follows the verifier's program** from the commitment of level `0`, on
every challenge sequence: the prover's program of the lanes of level `0` of the words, with the
claims `(z, y)` that hold of the words batched, against `whirLevels` from level `0`. -/
theorem follows_proveWhir {shape : Shape}
    (hvalid : shape.Valid) {first : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = first :: rest) (words : Vector K (2 ^ shape.n))
    (r : LaneRandomness K) (hr : LanesFit first r) {claims : List (List E × E)}
    (hclaims : ∀ p ∈ claims, p.1.length = shape.n ∧
      multilinearEval (words.toList.map ofK) p.1 = p.2)
    (coins : List SwitchRandomness) (hcoins : CoinsFit (first :: rest) coins) :
    PcsFollows (fun _ _ _ ↦ True)
      (Model.Prover.proveWhir (first :: rest) (Model.Prover.levelLanes first words.toArray r) claims
        coins)
      (Model.whirLevels 0 (first :: rest) (Model.inputClaim first claims))
      [level0Commit shape first (Model.Prover.levelLanes first words.toArray r)] := by
  have hs := hvalid
  obtain ⟨hn, haux⟩ := zkLevels_head hs hl
  have hrest : rest ≠ [] := by
    obtain ⟨_, _, _, hl'⟩ := exists_zkLevels_cons hs
    rw [hl] at hl'
    rw [(List.cons.inj hl').2]
    exact List.cons_ne_nil _ _
  have hLlen := length_mem_levelLanes_of_lanesFit words hr
  have hLE : ∀ lane ∈ (Model.Prover.levelLanes first words.toArray r).map (·.map ofK),
      lane.length = first.laneLen := by
    simp only [List.mem_map]
    rintro _ ⟨lane, hlane, rfl⟩
    rw [List.length_map, hLlen lane hlane]
  have hW : ∀ ε, ∀ w ∈ (Model.inputClaim first claims ε).weights,
      w.length = first.laneLen := by
    intro ε w hw
    simp only [Model.inputClaim, Model.laneWeights, List.mem_map, List.mem_range] at hw
    obtain ⟨u, -, rfl⟩ := hw
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
      Level.laneLen, Level.seedMaskAuxLen]
    omega
  simp only [Model.Prover.proveWhir]
  exact follows_levels first rest 0 (Model.inputClaim first claims) _
    coins _ [] (fun l hl' ↦ levelOk_of_zkLevels hs (hl ▸ hl')) (hl ▸ shapeChain_zkLevels hs)
    hcoins hLE (by simp [Model.Prover.levelLanes]) hW
    (fun ε ↦ by simp [Model.inputClaim, Model.laneWeights])
    (laneSum_inputClaim hn haux words r hclaims) rfl (fun h ↦ absurd h hrest)
    fun _ ↦ switchLeaves_first hvalid hl words r hr

end

end LeanPcs.Complete
