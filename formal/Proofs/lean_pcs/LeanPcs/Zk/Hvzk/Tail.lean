/-
  LeanPcs.Zk.Hvzk.Tail

  Honest-verifier zero knowledge of the opening over the levels after `0`: the code switch passes a
  claim that the next message satisfies, and the views of the levels compose.
-/

module

public import LeanPcs.Zk.Hvzk.Codes
public import LeanPcs.Zk.Hvzk.Last
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.EndToEnd.Front.KeccakVirtual
import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Facts.Layout
import LeanVM.Protocol.Whir.Complete.Tables

/-!
# The opening of the levels after `0`

[CFW26] Theorem 4.7 and Lemma 9.10 at fixed challenges, over the levels after `0`. A code switch
sends the next message `[f̄ | r̄ | s̄ | v̄ | r_ood]`, the folded lane and the pad, cut into the
lanes of the next level, cell `c` of lane `u` at `c 2^k + u` (`cutLanes`, `nextData`). The weights
of the next level are the verifier's `messageWeight` of the folded weight, cut the same way
(`nextWeights`). The claim of the next level is a function of the view (`levelNextClaim`), and the
next message satisfies it if the lanes of the level satisfy theirs (`laneSum_nextData`).

* `dot_messageWeight`: the weight of the next message against the next message is
  `⟨w̄, F⟩ + λ (⟨eq(z, ·), F⟩ + ⟨β, r_ood⟩) + Σ_q λ^(q+2) P_F(x_q)`.
* `cutLanes`, `laneSum_cutLanes`: the lanes of the next level, and their claim as the product of
  the message and its weight.
* `nextWeights`, `nextData`, `laneSum_nextData`: the weights and the data of the next level, and
  the completeness of a switch.
* `TailView`, `tailView`, `tailSimulator`, `TailOk`, `tailView_evalDistEq`: the view of the levels
  after `0`, its simulator, the shape and the challenges that it needs, and their law. The
  simulator of a level runs the simulator of the next level on the claim of its own view
  (`bind_prod_evalDistEq`).
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover OracleComp Finset
open LeanVM.Protocol.Whir.Complete (dot_cons sumE_eq)

@[expose] public section

/-! ## The weight of the next message -/

/-- `eq(z, e)` of the verifier is entry `e` of the kernel of `z`, for `e < 2^|z|`. -/
theorem eqAt_eq_getD (z : List E) {e : ℕ} (he : e < 2 ^ z.length) :
    LeanPcs.Model.eqAt z e = (eqKernel z).getD e 0 := by
  rw [LeanVM.Protocol.KeccakGkr.eqKernel_getD, ite_eq_left he, LeanPcs.Model.eqAt,
    LeanVM.Protocol.EndToEnd.Front.selectorPoint_eq_boolPoint,
    LeanVM.Protocol.EndToEnd.Front.eqAt_eq_eqEval]

private theorem dot_take (m : List E) : ∀ l : List E, dot l m = dot (l.take m.length) m := by
  induction m with
  | nil => simp [dot]
  | cons b m ih =>
    intro l
    cases l with
    | nil => simp [dot]
    | cons a l => rw [List.length_cons, List.take_succ_cons, dot_cons, dot_cons, ih]

/-- `dot` of a list against a shorter list is the sum over the shorter one. -/
theorem dot_eq_sum_of_le {l m : List E} (h : m.length ≤ l.length) :
    dot l m = ∑ c ∈ range m.length, l.getD c 0 * m.getD c 0 := by
  rw [dot_take m l, dot_eq_sum_range (by simp [h]) rfl]
  refine sum_congr rfl fun c hc ↦ ?_
  simp [List.getD_eq_getElem?_getD, mem_range.1 hc]

private theorem dot_map_mul_left (c : E) : ∀ l m : List E, dot (l.map (c * ·)) m = c * dot l m
  | [], m => by simp [dot]
  | a :: l, [] => by simp
  | a :: l, b :: m => by
    rw [List.map_cons, dot_cons, dot_cons, dot_map_mul_left c l m]
    ring

private theorem sumE_zipWith_map {α : Type} (f : E → α → E) (h : ℕ → α) :
    ∀ (P : List E) (queries : List ℕ), P.length = queries.length →
      sumE (List.zipWith f P (queries.map h)) =
        ∑ q ∈ range queries.length, f (P.getD q 0) (h (queries.getD q 0))
  | [], [], _ => by simp [sumE]
  | a :: P, p :: queries, hlen => by
    rw [sumE_eq] at *
    rw [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ← sumE_eq,
      sumE_zipWith_map f h P queries (by simpa using hlen), List.length_cons, sum_range_succ']
    simp [add_comm]

private theorem sum_zipIdx_map (f : E → ℕ → E) (m : List E) : ∀ (l : List E) (k : ℕ),
    l.length ≤ m.length →
    dot ((l.zipIdx k).map fun p ↦ f p.1 p.2) m =
      ∑ c ∈ range l.length, f (l.getD c 0) (k + c) * m.getD c 0
  | [], _, _ => by simp [dot]
  | a :: l, k, hlen => by
    cases m with
    | nil => simp at hlen
    | cons b m =>
      rw [List.zipIdx_cons, List.map_cons, dot_cons,
        show (l.zipIdx (k + 1)).map (fun p ↦ f p.1 p.2) = (l.zipIdx (k + 1)).map
          (fun p ↦ f p.1 p.2) from rfl, sum_zipIdx_map f m l (k + 1) (by simpa using hlen),
        List.length_cons, sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero, add_comm]
      exact congrArg _ (sum_congr rfl fun x _ ↦ by rw [show x + (k + 1) = k + (x + 1) by omega])

variable {level : Level}

/-- **The weight of the next message against the next message** ([CFW26] Construction 9.9). On
the folded lane `F` and the pad `r_ood`, the verifier's `messageWeight` gives
`⟨w̄, F⟩ + λ (⟨eq(z, ·), F⟩ + ⟨β, r_ood⟩) + Σ_q λ^(q+2) P_F(x_q)`. -/
theorem dot_messageWeight (hm : level.logDomain < 64)
    (hdim : level.laneLen ≤ 2 ^ level.logDomain) {weight lane : List E}
    (hw : weight.length = level.laneLen) (hlane : lane.length = level.laneLen)
    {z : List E} (hz : z.length = level.logLaneLen) {betas θ : List E} (lam : E)
    (queries : List ℕ) :
    dot (Model.messageWeight level weight z betas lam queries) (lane ++ θ) =
      dot weight lane + lam * (dot (eqKernel z) lane + dot betas θ) +
        ∑ q ∈ range queries.length, (powersFrom (lam * lam) lam queries.length).getD q 0 *
          laneValue level lane (queries.getD q 0) := by
  have hzlen : level.laneLen ≤ 2 ^ z.length := by
    rw [hz]; exact LeanVM.Protocol.Verifier.le_two_pow_log2Ceil _
  let P : ℕ → E := fun q ↦ (powersFrom (lam * lam) lam queries.length).getD q 0
  let N : ℕ → ℕ → E := fun j q ↦
    algebraMap K E (novelAt j (K.ofBits (queries.getD q 0)))
  have hq : ∀ e < level.laneLen, sumE (List.zipWith (fun l what ↦
      l * ofK (LeanPcs.Model.novel (Model.position level e) what))
      (powersFrom (lam * lam) lam queries.length) (queries.map (Model.whatAt level))) =
        ∑ q ∈ range queries.length, P q * N (Model.position level e) q := fun e he ↦ by
    have hpos := (LeanPcs.position_lt level he).trans_le hdim
    rw [sumE_zipWith_map _ _ _ _ (Sound.length_powersFrom _ _ _)]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [Model.whatAt, ofK_novel_eq (hpos.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      (hpos.trans (Nat.pow_lt_pow_right (by norm_num) hm))]
  let F : E → ℕ → E := fun w e ↦ w + lam * LeanPcs.Model.eqAt z e +
    sumE (List.zipWith (fun l what ↦ l * ofK (LeanPcs.Model.novel (Model.position level e) what))
      (powersFrom (lam * lam) lam queries.length) (queries.map (Model.whatAt level)))
  have hmw : Model.messageWeight level weight z betas lam queries =
      ((weight.zipIdx 0).map fun p ↦ F p.1 p.2) ++ betas.map (lam * ·) := rfl
  have hmain : dot ((weight.zipIdx 0).map fun p ↦ F p.1 p.2) lane =
      ∑ e ∈ range level.laneLen, (weight.getD e 0 + lam * (eqKernel z).getD e 0 +
        ∑ q ∈ range queries.length, P q * N (Model.position level e) q) * lane.getD e 0 := by
    rw [sum_zipIdx_map F lane weight 0 (by rw [hw, hlane]), hw]
    refine sum_congr rfl fun e he ↦ ?_
    have he := mem_range.1 he
    simp only [F]
    rw [zero_add, eqAt_eq_getD z (he.trans_le hzlen), hq e he]
  have hv : ∀ q, laneValue level lane (queries.getD q 0) =
      ∑ e ∈ range level.laneLen, lane.getD e 0 * N (Model.position level e) q := fun q ↦ by
    rw [laneValue, hlane]
  have hle : lane.length ≤ (eqKernel z).length := by
    rw [hlane, eqKernel_length]; exact hzlen
  rw [hmw, dot_append_append _ _ (by rw [List.length_map, List.length_zipIdx, hw,
    hlane]), dot_map_mul_left, hmain, dot_eq_sum_range hw hlane, dot_eq_sum_of_le hle, hlane]
  simp only [hv, add_mul, sum_add_distrib, mul_sum, sum_mul]
  rw [sum_comm (s := range level.laneLen) (t := range queries.length)]
  simp only [P, mul_assoc, ← mul_sum, mul_comm (N _ _) (lane.getD _ 0)]
  ring

/-! ## The next message -/

/-- **The lanes of the next level** cut from the cells of the next message
`[f̄ | r̄ | s̄ | v̄ | r_ood]`, or from their weights: lane `u` holds the cells `c 2^k_(i+1) + u` for
its `2^μ_(i+1)` main cells and its `a_(i+1)` aux cells. -/
def cutLanes (next : Level) (message : List E) : List (List E) :=
  (List.range (2 ^ next.fold)).map fun u ↦
    (List.range (2 ^ next.mainVars + next.auxLen)).map fun c ↦
      message.getD (c * 2 ^ next.fold + u) 0

/-- A sum over `p h` indices is the sum over `p` blocks of `h` indices. -/
theorem sum_range_blocks (f : ℕ → E) (h : ℕ) :
    ∀ p, ∑ i ∈ range (p * h), f i = ∑ u ∈ range p, ∑ c ∈ range h, f (u * h + c)
  | 0 => by simp
  | p + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_blocks f h p, sum_range_succ]

private theorem dot_map_range (n : ℕ) (f g : ℕ → E) :
    dot ((List.range n).map f) ((List.range n).map g) = ∑ c ∈ range n, f c * g c := by
  rw [dot_eq_sum_range (p := n) (by simp) (by simp)]
  refine sum_congr rfl fun c hc ↦ ?_
  simp [List.getD_eq_getElem?_getD, mem_range.1 hc]

/-- **The claim of the next lanes** is the product of the message and its weight, for both of
`(2^μ_(i+1) + a_(i+1)) 2^k_(i+1)` cells. -/
theorem laneSum_cutLanes (next : Level) {W M : List E}
    (hW : W.length = (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold)
    (hM : M.length = (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold) :
    laneSum (cutLanes next W) (cutLanes next M) = dot W M := by
  simp only [laneSum, cutLanes, List.length_map, List.length_range]
  rw [sum_congr rfl fun u hu ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, List.getElem_range,
      dot_map_range]]
  rw [dot_eq_sum_range hW hM, sum_range_blocks, sum_comm]

/-- Each lane of the next level has `2^μ_(i+1) + a_(i+1)` cells. -/
theorem length_mem_cutLanes (next : Level) (message : List E) :
    ∀ lane ∈ cutLanes next message, lane.length = 2 ^ next.mainVars + next.auxLen := by
  simp only [cutLanes, List.mem_map, List.mem_range]
  rintro _ ⟨u, -, rfl⟩
  simp

/-- The `2^k_(i+1)` lanes of the next level. -/
theorem length_cutLanes (next : Level) (message : List E) :
    (cutLanes next message).length = 2 ^ next.fold := by
  simp [cutLanes]

/-! ## The claim of the next level -/

/-- The weights `ε w_u` of the lanes of a level from `w_u` and its `ε`. -/
def scaleLanes (epsilon : E) (weights : List (List E)) : List (List E) :=
  weights.map (·.map (epsilon * ·))

variable (level) in
/-- **The weights of the next level** from the weights `w_u` of a level and its challenges: the
verifier's `messageWeight` of the folded weight `w̄` of the level, cut into lanes. -/
def nextWeights (next : Level) (weights : List (List E)) (epsilon : E) (γ z betas : List E)
    (lam : E) (queries : List ℕ) : List (List E) :=
  cutLanes next (Model.messageWeight level
    ((foldAll γ (levelWeights level (scaleLanes epsilon weights))).getD 0 []) z betas lam queries)

variable (level) in
/-- **The data of the next level**: the next message `[f̄ | r̄ | s̄ | v̄ | r_ood]`, the folded lane
of the level and its pad, cut into lanes. -/
def nextData (next : Level) (data : List (List E)) (γ betas : List E)
    (r : (Fin (γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin betas.length → E)) : List (List E) :=
  cutLanes next ((foldAll γ (levelLanes level data r.1 r.2.1)).getD 0 [] ++ List.ofFn r.2.2)

/-- Weights scaled by `ε` scale the claim by `ε`. -/
theorem laneSum_scaleLanes (epsilon : E) (weights data : List (List E)) :
    laneSum (scaleLanes epsilon weights) data = epsilon * laneSum weights data := by
  simp only [laneSum, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← dot_map_mul_left]
  congr 1
  simp only [scaleLanes, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases weights[u]? <;> rfl

/-- Scaled weights keep the number and the length of the lanes. -/
theorem length_mem_scaleLanes (epsilon : E) {weights : List (List E)} {p : ℕ}
    (h : ∀ lane ∈ weights, lane.length = p) : ∀ lane ∈ scaleLanes epsilon weights,
      lane.length = p := by
  simp only [scaleLanes, List.mem_map]
  rintro _ ⟨lane, hlane, rfl⟩
  rw [List.length_map, h lane hlane]

/-- **The next message satisfies the next claim** ([CFW26] Construction 9.9, completeness of a
code switch). If the data cells of a level satisfy the claim `Σ_u ⟨w_u, data_u⟩ = μ`, the lanes of
the next level from the next message satisfy the claim `levelNextClaim` of the view with the next
weights. -/
theorem laneSum_nextData {next : Level} (hmask : level.maskLen = 2)
    (hm : level.logDomain < 64) (hdim : level.laneLen ≤ 2 ^ level.logDomain)
    (hmainVars : level.mainVars = next.fold + next.mainVars)
    (hpad : level.seedMaskAuxLen + level.padLen = 2 ^ next.fold * next.auxLen)
    {data weights : List (List E)} {γ : List E} (hγ : γ.length = level.fold)
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen)
    (hweights : weights.length = 2 ^ level.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) {claim : E}
    (hclaim : laneSum weights data = claim) (epsilon : E) {z : List E}
    (hz : z.length = level.logLaneLen) {betas : List E} (hbetas : betas.length = level.padLen)
    (lam : E) (queries : List ℕ)
    (r : (Fin (γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
      (Fin betas.length → E)) :
    laneSum (nextWeights level next weights epsilon γ z betas lam queries)
        (nextData level next data γ betas r) =
      levelNextClaim level claim epsilon lam
        (levelView level data (scaleLanes epsilon weights) γ (eqKernel z) betas queries
          r) := by
  have hsW : (scaleLanes epsilon weights).length = 2 ^ level.fold := by simp [scaleLanes, hweights]
  have hsWLen := length_mem_scaleLanes epsilon hweightsLen
  have hWc : (levelWeights level (scaleLanes epsilon weights)).length = 2 ^ γ.length := by
    simp [levelWeights, packLanes, maskWeights, hsW, hγ]
  have hRc : (levelLanes level data r.1 r.2.1).length = 2 ^ γ.length := by
    simp [levelLanes, packLanes, hdata, length_maskLanes, hγ]
  rw [nextWeights, nextData]
  set weight := (foldAll γ (levelWeights level (scaleLanes epsilon weights))).getD 0 []
  set lane := (foldAll γ (levelLanes level data r.1 r.2.1)).getD 0 []
  have hweight : weight.length = level.laneLen :=
    length_getD_of_forall (foldAll_length γ (length_mem_levelWeights (.inl hmask) hsWLen))
      (by rw [length_foldAll γ hWc]; exact Nat.one_pos)
  have hlane : lane.length = level.laneLen :=
    length_getD_of_forall (foldAll_length γ (length_mem_levelLanes hmask hdataLen r.1 r.2.1))
      (by rw [length_foldAll γ hRc]; exact Nat.one_pos)
  have hmsg : level.laneLen + level.padLen = (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold := by
    rw [Level.laneLen, add_assoc, hpad, hmainVars, pow_add]; ring
  rw [laneSum_cutLanes next (by
      simp only [Model.messageWeight, List.length_append, List.length_map, List.length_zipIdx,
        hweight, hbetas, hmsg]) (by
      rw [List.length_append, hlane, List.length_ofFn, hbetas, hmsg]),
    dot_messageWeight hm hdim hweight hlane hz lam queries]
  simp only [levelNextClaim]
  rw [roundClaim_levelView hmask hγ hdata hdataLen hsW hsWLen
    ((laneSum_scaleLanes epsilon weights data).trans (by rw [hclaim]))]
  congr 1
  rw [dot_eq_sum_range (p := queries.length) (Sound.length_powersFrom _ _ _) (by simp)]
  refine sum_congr rfl fun q hq ↦ ?_
  have hq := mem_range.1 hq
  rw [List.getD_eq_getElem (List.ofFn _) _ (by simpa using hq), List.getElem_ofFn,
    dot_eqKernel_levelView hmask hγ hdata hdataLen _ _ _ queries r ⟨q, hq⟩,
    List.getD_eq_getElem _ _ hq]
  rfl

/-! ## The chain -/

/-- The challenges of a level after `0` that switches its code: `ε`, the fold challenges `γ`, the
out-of-domain point `z`, the pad weights `β`, the positions in sample order and `ρ`. -/
structure SwitchChallenges where
  epsilon : E
  γ : List E
  z : List E
  betas : List E
  queries : List ℕ
  lam : E

/-- The challenges of the last level: `ε`, the fold challenges `γ`, `γ*` and the positions. -/
structure LastChallenges where
  epsilon : E
  γ : List E
  combination : E
  queries : List ℕ

/-- The type of the view of the levels after `0`, one view per level, the last one of
`LastView`. -/
def TailView : List Level → List SwitchChallenges → LastChallenges → Type
  | [last], [], c => LastView last c.γ c.queries
  | level :: next :: more, ch :: cs, c =>
    LevelView level ch.γ ch.queries × TailView (next :: more) cs c
  | _, _, _ => PUnit

/-- **The view of the levels after `0`** from the weights and the data cells of the first of
them. Each level draws its masks, seeds and pad, and passes the next weights (`nextWeights`) and
the next message (`nextData`) to the next level. -/
def tailView : (levels : List Level) → (cs : List SwitchChallenges) → (c : LastChallenges) →
    List (List E) → List (List E) → ProbComp (TailView levels cs c)
  | [last], [], c, weights, data =>
    lastView last data (scaleLanes c.epsilon weights) c.γ c.combination c.queries <$>
      ($ᵗ _)
  | level :: next :: more, ch :: cs, c, weights, data => do
    let r ← $ᵗ ((Fin (ch.γ.length + 1) → Fin 2 → E) ×
      (Fin (2 ^ level.fold) → Fin level.seedLen → E) × (Fin ch.betas.length → E))
    (fun t ↦ (levelView level data (scaleLanes ch.epsilon weights) ch.γ (eqKernel ch.z)
        ch.betas ch.queries r, t)) <$>
      tailView (next :: more) cs c
        (nextWeights level next weights ch.epsilon ch.γ ch.z ch.betas ch.lam ch.queries)
        (nextData level next data ch.γ ch.betas r)
  | [], _, _, _, _ | [_], _ :: _, _, _, _ | _ :: _ :: _, [], _, _, _ => pure PUnit.unit

/-- **The simulator of the levels after `0`** from the weights and the claim of the first of them.
Each level runs `levelSimulator` and passes the next weights and the next claim
(`levelNextClaim`) of its simulated view, the last level runs `lastSimulator`. -/
def tailSimulator : (levels : List Level) → (cs : List SwitchChallenges) →
    (c : LastChallenges) → List (List E) → E → ProbComp (TailView levels cs c)
  | [last], [], c, weights, claim =>
    lastSimulator last (scaleLanes c.epsilon weights) c.γ (c.epsilon * claim) c.combination
      c.queries
  | level :: next :: more, ch :: cs, c, weights, claim => do
    let view ← levelSimulator level ch.γ ch.queries
    (fun t ↦ (view, t)) <$> tailSimulator (next :: more) cs c
      (nextWeights level next weights ch.epsilon ch.γ ch.z ch.betas ch.lam ch.queries)
      (levelNextClaim level claim ch.epsilon ch.lam view)
  | [], _, _, _, _ | [_], _ :: _, _, _, _ | _ :: _ :: _, [], _, _, _ => pure PUnit.unit

/-- The leaves of a level are in its domain, with at most `t + 1` distinct ones. -/
def PositionsOk (level : Level) (queries : List ℕ) : Prop :=
  (∀ p ∈ queries, p < 2 ^ level.logDomain) ∧ queries.dedup.length ≤ level.seedLen

/-- **The shape and the challenges of the levels after `0`**: two mask cells of `E` per level, a
domain in `K` longer than a lane, the shape relations of consecutive levels, challenges of the
lengths of the level, pad weights not all zero and `PositionsOk`. -/
def TailOk : List Level → List SwitchChallenges → LastChallenges → Prop
  | [last], [], c => last.maskLen = 2 ∧ last.logDomain < 64 ∧
      last.laneLen < 2 ^ last.logDomain ∧ c.γ.length = last.fold ∧ PositionsOk last c.queries
  | level :: next :: more, ch :: cs, c => level.maskLen = 2 ∧ level.logDomain < 64 ∧
      level.laneLen < 2 ^ level.logDomain ∧ level.mainVars = next.fold + next.mainVars ∧
      level.seedMaskAuxLen + level.padLen = 2 ^ next.fold * next.auxLen ∧ ch.γ.length = level.fold ∧
      ch.z.length = level.logLaneLen ∧ ch.betas.length = level.padLen ∧ (∃ β ∈ ch.betas, β ≠ 0) ∧
      PositionsOk level ch.queries ∧ TailOk (next :: more) cs c
  | _, _, _ => False

/-- **The levels after `0` are zero knowledge** ([CFW26] Theorem 4.7 with Lemma 6.5, Lemma 9.10
and Lemma 7.3 at fixed challenges). For data cells and weights of the first level after `0` that
satisfy its claim `Σ_u ⟨w_u, data_u⟩ = claim`, the views of all the levels after it have the law
of `tailSimulator`, which reads the weights, the claim and the challenges only. -/
theorem tailView_evalDistEq :
    ∀ (levels : List Level) (cs : List SwitchChallenges)
    (c : LastChallenges), TailOk levels cs c → ∀ {level : Level} {data weights : List (List E)},
    levels.head? = some level → data.length = 2 ^ level.fold →
    (∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) →
    weights.length = 2 ^ level.fold →
    (∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) → ∀ {claim : E},
    laneSum weights data = claim →
    tailView levels cs c weights data =ᵈ tailSimulator levels cs c weights claim
  | [last], [], c, ⟨hmask, hm, hdim, hγ, hpos, hcount⟩, _, data, weights, hhead, hdata, hdataLen,
      hweights, hweightsLen, claim, hclaim => by
    cases Option.some.inj hhead
    exact lastView_evalDistEq hmask hm hdim hγ hdata hdataLen
      (by simp [scaleLanes, hweights]) (length_mem_scaleLanes _ hweightsLen)
      ((laneSum_scaleLanes _ _ _).trans (by rw [hclaim])) c.combination hpos hcount
  | level :: next :: more, ch :: cs, c, ⟨hmask, hm, hdim, hmainVars, hpad, hγ, hz, hbetasLen,
      hbetas, ⟨hpos, hcount⟩, hok⟩, _, data, weights, hhead, hdata, hdataLen, hweights,
      hweightsLen, claim, hclaim => by
    cases Option.some.inj hhead
    have hsW : (scaleLanes ch.epsilon weights).length = 2 ^ level.fold := by
      simp [scaleLanes, hweights]
    have hsWLen := length_mem_scaleLanes ch.epsilon hweightsLen
    refine bind_prod_evalDistEq _ _ _ (levelView_evalDistEq hmask hm hdim hγ hdata
      hdataLen hsW hsWLen _ hbetas hpos hcount) _ _ fun r ↦ ?_
    refine tailView_evalDistEq (next :: more) cs c hok rfl (length_cutLanes _ _)
      (length_mem_cutLanes _ _) (length_cutLanes _ _) (length_mem_cutLanes _ _)
      (laneSum_nextData hmask hm hdim.le hmainVars hpad hγ hdata hdataLen hweights
        hweightsLen hclaim ch.epsilon hz hbetasLen ch.lam ch.queries r)

end

end LeanPcs.Zk
