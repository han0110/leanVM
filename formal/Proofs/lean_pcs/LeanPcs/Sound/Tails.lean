/-
  LeanPcs.Sound.Tails

  The specifications of the levels of the leanPCS opening on the stock program of the bridge: the
  rounds of a level, the code switch and the base case, and the specification of the opening.
-/

module

public import LeanPcs.Sound.Chain
public import LeanPcs.Parameters.Shape
public import LeanPcs.Bridge.Steps
public import LeanPcs.Parameters.Deployed
import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Whir.Complete.Levels
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.Whir.Sound.Prob

/-!
# The tails of the levels

The round-by-round analysis of the stock program of the opening (the bridge `LeanPcs.Bridge`,
`PcsProgram.toStock`), in the form of leanVM's `midTailSpec`, `finalTailSpec`, `levelsSpec` and
`whirSpec` (`LeanVM.Protocol.Whir.Sound.Spec`). The chain starts with the predicate that always
holds, and every pull-back of it holds (`predFrom_true`), so no extractor predicate goes through the
levels.

* `zkLaneO` reads lane `j` of commitment `i` (`leafLanes`): one word a lane at level `0`, three
  after. At the last level, the lane after the last is `g(x)`, which the stock program commits.
* `ZkLevelPre` is the doom at the start of a level. It bounds the batching challenges that leave
  the fold invariant, for every mask sum.
* `zkHead`, `zkBaseTail`, `zkSwitchTail` are the stock programs of the rounds of a level, the base
  case and a code switch (`toStock_rounds_eq`, `toStock_codeSwitch_eq`); `zkHeadSpec`,
  `zkBaseTailSpec`, `zkSwitchTailSpec` their specifications. The base case keeps the argument of
  the spot checks: the check of `g(x)` that `toStock` adds fails at a position where the answer's
  lane polynomial differs from `g + γ* C` (`not_completes_base`).
* `zkLevelsSpec` is the specification of `toStock` of `whirLevels`, `ZkWhirPre` the starting
  relation, `ZkWhirSpec` the specification of the opening, `zkWhirSpec` and `zkWhirSpecOf` its
  terms, at any codes of a shape in scope and at the deployed codes.
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial Finset
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile VerifierProgram

@[expose] public section

/-! ## The predicate that always holds -/

variable (C : ZkCode)

/-- **Every pull-back of a predicate that always holds** holds. -/
theorem predFrom_true {B : TPred} (hB : ∀ m U, B m U) :
    ∀ (γs : List E) (O : ℕ → Fin C.n → E) (m : ℕ) U, predFrom C.dom C.deg C.A O γs B m U
  | [], _, m, U => hB m U
  | _ :: γs, _, m, U => predFrom_true (fun _ _ _ _ _ _ ↦ hB _ _) γs _ m U

/-- The fold invariant with no round is the invariant of the word. -/
theorem foldInv_nil {O : ℕ → Fin C.n → E} {Φ : List E → E} {B : TPred} {σ : E} :
    FoldInv C O Φ B [] σ ↔
      TViol C.level.logDomain C.dom (rowsOf C.level.fold O) Φ σ C.A C.deg (B C.level.fold) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.zero_le _, h⟩⟩

/-- **The fold invariant after all the rounds** of a level is the invariant of the folded word
`C = O(γ, ·)` at the running weight `Φ(γ, ·)`. -/
theorem tviol_of_foldInv {O : ℕ → Fin C.n → E} {Φ : List E → E} {γ : List E} {σ : E}
    (h : FoldInv C O Φ (fun _ _ ↦ True) γ σ) (hγ : γ.length = C.level.fold) :
    TViol C.level.logDomain C.dom (fun _ : Fin 0 → Bool ↦ foldsA γ O 0) (fun r ↦ Φ (γ ++ r)) σ
      C.A C.deg fun _ ↦ True := by
  have hv := h.2
  rw [tviol_rowsOf_congr (B := predFrom C.dom C.deg C.A O γ fun _ _ ↦ True)
    (show C.level.fold - γ.length = 0 by omega)] at hv
  exact hv.mono le_rfl le_rfl fun U _ ↦ predFrom_true C (fun _ _ ↦ trivial) γ O 0 U

/-! ## The doom at the start of a level -/

/-! ## The doom at the start of a level -/

/-- The lane oracle of commitment `i`, lane `j` of column `v` (`leafLanes`). -/
def zkLaneO (i : ℕ) (cs : List (ℕ × ℕ × Word)) (n : ℕ) : ℕ → Fin n → E :=
  fun j v ↦ (Model.leafLanes i (wordOf cs i v)).getD j 0

/-- Commitment `i` has the height `log2 N_i` of the level and at least `2^k_i` lanes in a row. -/
def ZkShapeAt (i : ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∃ wd W, cs[i]? = some (C.level.logDomain, wd, W) ∧
    ∀ v, 2 ^ C.level.fold ≤ (Model.leafLanes i (W v)).length

open Classical in
/-- **The doom at the start of level `i`** with the claims `claimOf ε`. Each claim has a weight
for each cell, commitment `i` is the last and has the level's height, and for every mask sum at
most `3 L_0` (level `0`) or `L_i` challenges `ε` leave the fold invariant with no round. -/
def ZkLevelPre (i : ℕ) (claimOf : E → Model.Claim) (cs : List (ℕ × ℕ × Word)) : Prop :=
  (∀ ε, C.ClaimOk (claimOf ε)) ∧ ZkShapeAt C i cs ∧ cs.length = i + 1 ∧
    ∀ maskSum, (univ.filter fun ε ↦ ¬ FoldInv C (zkLaneO i cs C.n)
      (C.weight (C.levelW (claimOf ε) ε)) (fun _ _ ↦ True) []
        (maskSum + ε * (claimOf ε).value)).card ≤ (if i = 0 then 3 else 1) * C.listMax

open Classical in
/-- **The batching challenge of a later level** (ZOOK Theorem 6.3, specification section 8, row
`eps_i`). If every member of the list violates the claim, then for every mask sum at most `L_i`
challenges `ε` leave the fold invariant with no round. -/
theorem ZkCode.card_succEsc_le {claim : Model.Claim} {Q : (Fin C.level.fold → Bool) → Fin C.n → E}
    (hv : TViol C.level.logDomain C.dom Q (C.weight (C.claimW claim)) claim.value C.A C.deg
      fun _ ↦ True)
    (maskSum : E) :
    (univ.filter fun ε : E ↦ ¬ TViol C.level.logDomain C.dom Q (C.weight (C.levelW claim ε))
      (maskSum + ε * claim.value) C.A C.deg fun _ ↦ True).card ≤ C.listMax := by
  refine (card_le_card fun ε hε ↦ ?_).trans (card_batchEsc_succ_le C Q (C.weight C.maskW)
    (C.weight (C.claimW claim)) maskSum claim.value fun U ↦ U ∈ tlist C.dom Q C.A C.deg)
  simp only [mem_filter, mem_univ, true_and, TViol, not_forall, not_not] at hε ⊢
  obtain ⟨U, hdeg, hag, -, hc⟩ := hε
  have hU := (mem_tlist _ _ _ _ U).mpr ⟨hdeg, hag⟩
  refine ⟨U, hdeg, hag, ⟨hU, Or.inr (hv U hdeg hag trivial)⟩, ?_⟩
  have hw : C.weight (C.levelW claim ε) =
      fun r ↦ C.weight C.maskW r + ε * C.weight (C.claimW claim) r := by
    funext r
    simp only [ZkCode.weight, ZkCode.levelW, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]
  rwa [hw] at hc

/-! ## The rounds of a level -/

/-- A challenge adds no commitment. -/
theorem commits_sample (h : List Ev) (c : E) : commits (h ++ [Ev.sample c]) = commits h := by
  rw [commits_append]
  simp [commits]

/-- **The stock program of the rounds of a level**, the mask sum, `ε` and the fold rounds, then
`tail` of the claim, `ε`, the lane point `γ` and the output `τ`. -/
def zkHead {α : Type} (level : Level) (claimOf : E → Model.Claim)
    (tail : Model.Claim → E → List E → E → VerifierProgram α) : VerifierProgram α :=
  readScalar >>= fun maskSum ↦ sampleChallenge >>= fun ε ↦
    sumcheck (maskSum + ε * (claimOf ε).value) 3 (List.replicate level.fold none) >>= fun r ↦
      tail (claimOf ε) ε r.1 r.2

/-- `toStock` of the rounds of a level, then more, is `zkHead`. -/
theorem toStock_rounds_eq {β : Type} (count roots row : ℕ) (level : Level)
    (claimOf : E → Model.Claim) (f : Model.Folded → PcsProgram β) :
    PcsProgram.toStock count roots row ((Model.rounds level claimOf).bind f) =
      zkHead level claimOf fun claim ε γ τ ↦
        PcsProgram.toStock count roots row (f ⟨γ, τ, Model.foldedWeight level claim ε γ⟩) := by
  rw [PcsProgram.toStock_rounds]
  rfl

/-- **The doom after the fold rounds** of level `i` with the lane point `γ`. The folded word
violates the running claim `(Φ(γ, ·), τ)`, and commitment `i` is the last, of the level's
height. -/
def ZkTailPre (i : ℕ) (Φ : List E → E) (γ : List E) (τ : E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol C.level.logDomain C.dom (fun _ : Fin 0 → Bool ↦ foldsA γ (zkLaneO i cs C.n) 0)
    (fun r ↦ Φ (γ ++ r)) τ C.A C.deg (fun _ ↦ True) ∧ ZkShapeAt C i cs ∧ cs.length = i + 1

/-- The static facts and the commitments at the start of level `i`. -/
def HeadInv (i : ℕ) (claimOf : E → Model.Claim) (cs : List (ℕ × ℕ × Word)) : Prop :=
  (∀ ε, C.ClaimOk (claimOf ε)) ∧ ZkShapeAt C i cs ∧ cs.length = i + 1

open Classical in
/-- **The head of a level**, the mask sum, `ε` (row `eps_i`) and the fold rounds (rows
`gamma_{i,j}`). From the level's doom, they escape within `εmax` and the tail starts in its
doom. -/
noncomputable def zkHeadSpec {α : Type} {Post : α → List Ev → Prop} {εmax T : ENNReal} {i : ℕ}
    {level : Level} (hlev : C.level = level) {Bexc : ℝ}
    (hline : ReedSolomon.LineExactAgreementBound C.dom (C.deg + 1) C.A Bexc)
    (eE : (if i = 0 then eBatchZero C else eBatch C) ≤ εmax)
    (eF : ∀ j < C.level.fold, eFold C Bexc (j + 1) ≤ εmax) (claimOf : E → Model.Claim)
    (tail : Model.Claim → E → List E → E → VerifierProgram α)
    (htail : ∀ ε γ τ, C.ClaimOk (claimOf ε) → γ.length = C.level.fold →
      Spec (tail (claimOf ε) ε γ τ)
        (fun h ↦ ZkTailPre C i (C.weight (C.levelW (claimOf ε) ε)) γ τ (commits h)) Post εmax 0 T) :
    Spec (zkHead level claimOf tail) (fun h ↦ ZkLevelPre C i claimOf (commits h)) Post εmax 0 T :=
  (readInv (ZkLevelPre C i claimOf) (T := (if i = 0 then eBatchZero C else eBatch C) + 0)
    (by simpa using eE)).bind' fun maskSum ↦
  (Spec.sampleE (Pre := fun h ↦ ZkLevelPre C i claimOf (commits h))
    (Post := fun ε h ↦ FoldInv C (zkLaneO i (commits h) C.n)
      (C.weight (C.levelW (claimOf ε) ε)) (fun _ _ ↦ True) [] (maskSum + ε * (claimOf ε).value) ∧
        HeadInv C i claimOf (commits h))
    (T := 0) (if i = 0 then eBatchZero C else eBatch C) fun h₀ hp ↦ by
      obtain ⟨hst, hS, hlen, hcount⟩ := hp
      split_ifs with hi <;>
        simp only [eBatchZero, eBatch, ENNReal.div_eq_inv_mul] <;>
        gcongr <;>
        refine (card_le_card fun ε hε ↦ ?_).trans ((hcount maskSum).trans (by simp [hi])) <;>
        simp only [mem_filter, mem_univ, true_and, commits_sample] at hε ⊢ <;>
        exact fun h ↦ hε ⟨h, hst, hS, hlen⟩).bind' fun ε ↦
  ((zkFoldRoundsSpec (Ocs := fun cs ↦ zkLaneO i cs C.n) (C.weight (C.levelW (claimOf ε) ε))
      (fun _ _ _ ↦ True) (HeadInv C i claimOf) (C.isMultiaffine_weight _)
      hline eF level.fold []
      (maskSum + ε * (claimOf ε).value) (by simp [hlev])).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.1.length = C.level.fold ∧ C.ClaimOk (claimOf ε) then
    (htail ε r.1 r.2 hr.2 hr.1).mono (fun _ hp ↦ ⟨tviol_of_foldInv C
      (by simpa using hp.1.1) hr.1, hp.1.2.2.1, hp.1.2.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hr ⟨by rw [hp.2, hlev], hp.1.2.1 ε⟩) (fun _ _ h ↦ h) le_rfl
    zero_le le_rfl

/-! ## The base case -/

/-- **The stock program of the base case** of level `i` after its fold rounds, from the claim, its
`ε`, the lane point `γ` and the output `τ`; the opening ends there. -/
def zkBaseTail (count roots row i : ℕ)
    (level : Level) (claim : Model.Claim) (ε : E) (γ : List E) (τ : E) :
    VerifierProgram (List (List E)) :=
  PcsProgram.toStock count roots row
    ((Model.baseCase i level ⟨γ, τ, Model.foldedWeight level claim ε γ⟩).bind fun _ ↦ .ret [])

/-- The word of the base case, the mask word `g` plus `γ*` times the folded word. -/
def baseWord (i : ℕ) (γ : List E) (c : E) (cs : List (ℕ × ℕ × Word)) : Fin C.n → E :=
  fun v ↦ zkLaneO i cs C.n (2 ^ C.level.fold) v + c * foldsA γ (zkLaneO i cs C.n) 0 v

/-- The doom after `γ*`. The word `g + γ* C` violates `(Φ(γ, ·), μ* + γ* τ)`. -/
def BaseInv (i : ℕ) (Φ : List E → E) (γ : List E) (mask c τ : E) (cs : List (ℕ × ℕ × Word)) :
    Prop :=
  TViol C.level.logDomain C.dom (fun _ : Fin 0 → Bool ↦ baseWord C i γ c cs)
    (fun r ↦ Φ (γ ++ r)) (mask + c * τ) C.A C.deg (fun _ ↦ True) ∧ ZkShapeAt C i cs

/-- The lane polynomial of the answer differs from the word of the base case at a position. -/
def SpotBad (i : ℕ) (γ : List E) (c : E) (answer : List E) (qs : List ℕ)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∃ v : Fin C.n, (v : ℕ) ∈ qs ∧
    (C.lanePoly fun e ↦ answer.getD e 0).eval (C.dom v) ≠ baseWord C i γ c cs v

/-- The doom after the positions. An answer that meets the target differs from the word of the
base case at a position. -/
def SpotInv (i : ℕ) (claim : Model.Claim) (ε : E) (γ : List E) (mask c τ : E) (answer : List E)
    (qs : List ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  answer.length = C.level.laneLen ∧ ZkShapeAt C i cs ∧ (∀ q ∈ qs, q < C.n) ∧
    (dot (Model.foldedWeight C.level claim ε γ) answer = mask + c * τ →
      SpotBad C i γ c answer qs cs)

theorem zkShapeAt_lt {i : ℕ} {cs : List (ℕ × ℕ × Word)} (h : ZkShapeAt C i cs) : i < cs.length := by
  obtain ⟨wd, W, hW, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hW).1

theorem zkShapeAt_append {i : ℕ} {cs : List (ℕ × ℕ × Word)} (h : ZkShapeAt C i cs)
    (l : List (ℕ × ℕ × Word)) : ZkShapeAt C i (cs ++ l) := by
  obtain ⟨wd, W, hW, hl⟩ := h
  exact ⟨wd, W, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hW).1]; exact hW, hl⟩

theorem zkLaneO_append (cs : List (ℕ × ℕ × Word)) (l : List (ℕ × ℕ × Word)) {i : ℕ}
    (h : i < cs.length) (n : ℕ) : zkLaneO i (cs ++ l) n = zkLaneO i cs n := by
  funext j v
  simp only [zkLaneO, Sound.wordOf, List.getElem?_append_left h]

theorem spotBad_append {i : ℕ} {γ : List E} {c : E} {answer : List E} {qs : List ℕ}
    {cs : List (ℕ × ℕ × Word)} (hi : i < cs.length) (h : SpotBad C i γ c answer qs cs)
    (l : List (ℕ × ℕ × Word)) : SpotBad C i γ c answer qs (cs ++ l) := by
  obtain ⟨v, hv, hne⟩ := h
  refine ⟨v, hv, ?_⟩
  unfold baseWord
  rw [zkLaneO_append cs l hi]
  exact hne

/-- **The verifier's lane polynomial** of the answer at the point of leaf `v` is the lane
polynomial of the code there. -/
theorem ZkCode.lanePoly_whatAt {answer : List E} (ha : answer.length = C.level.laneLen)
    (v : Fin C.n) :
    LeanPcs.Model.lanePoly C.level answer (Model.whatAt C.level v) =
      (C.lanePoly fun e ↦ answer.getD e 0).eval (C.dom v) := by
  have hsum : ∀ (l : List E) (k : ℕ) (f : ℕ → E), sumE ((l.zipIdx k).map fun x ↦ x.1 * f x.2) =
      ∑ e ∈ range l.length, l.getD e 0 * f (k + e) := by
    intro l
    induction l with
    | nil => intro k f; simp [sumE]
    | cons x l ih =>
      intro k f
      have ih' := ih (k + 1) f
      rw [Complete.sumE_eq] at ih' ⊢
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih', List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      rw [add_comm]
      exact congrArg₂ _ (sum_congr rfl fun e _ ↦ by rw [show k + 1 + e = k + (e + 1) by omega]) rfl
  have h := hsum answer 0 fun c ↦ ofK (LeanPcs.Model.novel (C.position c) (Model.whatAt C.level v))
  simp only [zero_add] at h
  rw [LeanPcs.Model.lanePoly,
    show (fun x : E × ℕ ↦ x.1 * ofK (LeanPcs.Model.novel (LeanPcs.Model.position C.level x.2)
      (Model.whatAt C.level v))) = fun x ↦ x.1 * ofK (LeanPcs.Model.novel (C.position x.2)
      (Model.whatAt C.level v)) from rfl, h, ha, ZkCode.lanePoly, eval_finsetSum]
  refine sum_congr rfl fun e he ↦ ?_
  have hpos := (position_lt C.level (mem_range.mp he)).trans C.hD
  rw [Polynomial.eval_smul, smul_eq_mul, Model.whatAt, ofK_novel_subspaceAt (hpos.trans
    (Nat.pow_lt_pow_right (by norm_num) (by omega))) (hpos.trans (Nat.pow_lt_pow_right
      (by norm_num) C.h64)), ZkCode.dom_apply]

/-- The rows that commitment `i` of the level's height opens at positions of the domain. -/
theorem answer_eq_map {i : ℕ} {h₀ : List Ev} (hS : ZkShapeAt C i (commits h₀)) {qs : List ℕ}
    (hq : ∀ q ∈ qs, q < C.n) {rows : List (List K)} (hans : answer h₀ i qs = some rows) :
    rows = qs.map (wordOf (commits h₀) i) := by
  obtain ⟨wd, W, hW, -⟩ := hS
  simp only [answer, hW, Option.map_some, Option.some.injEq] at hans
  rw [← hans, wordOf_eq hW]
  exact List.map_congr_left fun q hqm ↦ by rw [Nat.mod_eq_of_lt (hq q hqm)]

/-- `dot` of two blocks against two blocks of the same lengths. -/
private theorem dot_append_append {a c : List E} (b d : List E) (h : a.length = c.length) :
    dot (a ++ b) (c ++ d) = dot a c + dot b d := by
  induction a generalizing c with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero h.symm
    simp [dot]
  | cons x a ih =>
    obtain ⟨y, c, rfl⟩ := List.exists_cons_of_length_eq_add_one h.symm
    rw [List.cons_append, List.cons_append, Complete.dot_cons, Complete.dot_cons,
      ih (by simpa using h), add_assoc]

/-- **The claim of the answer's lane polynomial** at the running weight of the last level is the
dot product of the verifier's folded weight with the answer. -/
theorem ZkCode.tclaim_lanePoly_answer {claim : Model.Claim} (hc : C.ClaimOk claim) (ε : E)
    {γ : List E} (hγ : γ.length = C.level.fold) {answer : List E}
    (ha : answer.length = C.level.laneLen) :
    tclaim C.level.logDomain (fun r ↦ C.weight (C.levelW claim ε) (γ ++ r))
        (fun _ : Fin 0 → Bool ↦ C.lanePoly fun e ↦ answer.getD e 0) =
      dot (Model.foldedWeight C.level claim ε γ) answer := by
  have hlen := C.length_foldedWeight hc ε γ
  rw [C.tclaim_lanePoly, Complete.dot_eq_sum _ _ (by rw [hlen, ha]), hlen]
  exact sum_congr rfl fun e he ↦ by rw [C.weight_levelW_position hc hγ ε (mem_range.mp he)]

/-- The extension of a table of `2^m` entries is multiaffine. -/
theorem isMultiaffine_multilinearEval {m : ℕ} {t : List E} (ht : t.length = 2 ^ m) :
    IsMultiaffine m (multilinearEval t) := by
  have hΨ : IsMultiaffine m fun l ↦ ∑ j ∈ range (2 ^ m), t.getD j 0 * eqEval (boolPoint m j) l :=
    IsMultiaffine.sum _ _ fun j _ ↦ by
      have := isMultiaffine_eqEval (boolPoint m j)
      rw [Complete.length_boolPoint] at this
      exact this.const_mul _
  intro l hl k hk X
  rw [Complete.multilinearEval_eq_sum m t _ ht (by simp [hl]),
    Complete.multilinearEval_eq_sum m t _ ht (by simp [hl]),
    Complete.multilinearEval_eq_sum m t _ ht (by simp [hl])]
  exact hΨ l hl k hk X

/-- **The main sumcheck of the base case**: its claim on the main cells, then the dot product of
the other cells, is the dot product of the weight with the answer. -/
theorem claimSum_main_add_dot {M : ℕ} {w answer : List E} (hw : 2 ^ M ≤ w.length)
    (hlen : w.length = answer.length) :
    claimSum (fun r ↦ multilinearEval (w.take (2 ^ M)) ([] ++ r))
        (tailMsg [] (answer.take (2 ^ M)) M) + dot (w.drop (2 ^ M)) (answer.drop (2 ^ M)) =
      dot w answer := by
  have htw : (w.take (2 ^ M)).length = 2 ^ M := by simp; omega
  have hta : (answer.take (2 ^ M)).length = 2 ^ M := by simp; omega
  conv_rhs => rw [← List.take_append_drop (2 ^ M) w, ← List.take_append_drop (2 ^ M) answer]
  rw [dot_append_append _ _ (by rw [htw, hta])]
  congr 1
  rw [Complete.dot_eq_sum _ _ (by rw [htw, hta]), claimSum_msg0, htw, ← sum_cube_eq_range]
  refine sum_congr rfl fun u _ ↦ ?_
  have hu := bitsToNat_lt u
  rw [List.nil_append, ← boolPoint_bitsToNat,
    LeanVM.Protocol.EndToEnd.Complete.multilinearEval_boolPoint htw hu]
  simp [tailMsg, foldsN, resO]

/-- Three words after a row of whole lanes are one more lane. -/
theorem extRow_append_three : ∀ (l : List K) (a b c : K), l.length % 3 = 0 →
    extRow (l ++ [a, b, c]) = extRow l ++ [E.ofLimbs a b c]
  | [], a, b, c, _ => rfl
  | [_], _, _, _, h => by simp at h
  | [_, _], _, _, _, h => by simp at h
  | x :: y :: z :: l, a, b, c, h => by
    simp only [List.cons_append, extRow, List.cons.injEq, true_and]
    exact extRow_append_three l a b c (by simp at h; omega)

/-- **An opened leaf that fails the base case** fails the check of `g(x)`: with `g(x)` the last
lane of the leaf, the leaf is completed by `P_answer(x) + γ* f̄(x)` only where the lane polynomial
of the answer is the word of the base case. -/
theorem not_completes_base {i : ℕ} (hi : i ≠ 0) {γ : List E} (hγ : γ.length = C.level.fold)
    {c : E} {answer : List E} (ha : answer.length = C.level.laneLen) {qs : List ℕ}
    {cs : List (ℕ × ℕ × Word)} (hbad : SpotBad C i γ c answer qs cs) :
    ¬ PcsProgram.Completes (fun v row ↦
        let mask := LeanPcs.Model.lanePoly C.level answer (Model.whatAt C.level v) +
          c * dot (eqKernel γ) (extRow row)
        row ++ [mask.c0, mask.c1, mask.c2])
      (3 * 2 ^ C.level.fold) qs (qs.map (wordOf cs i)) := by
  intro hcomp
  obtain ⟨v, hv, hne⟩ := hbad
  have hx := hcomp _ (mem_zip_map_self (wordOf cs i) hv)
  set leaf := wordOf cs i v
  set w := 3 * 2 ^ C.level.fold
  dsimp only at hx
  set mask := LeanPcs.Model.lanePoly C.level answer (Model.whatAt C.level v) +
    c * dot (eqKernel γ) (extRow (leaf.take w))
  have hlen : (leaf.take w).length = w := by
    by_contra hlt
    have : leaf.take w = leaf := List.take_of_length_le (by simp at hlt; omega)
    have h3 := congrArg List.length hx
    rw [this] at h3
    simp at h3
  have hrow : extRow leaf = extRow (leaf.take w) ++ [mask] := by
    conv_lhs => rw [← hx]
    rw [extRow_append_three _ _ _ _ (by rw [hlen]; simp [w])]
  have hlanes : (extRow (leaf.take w)).length = 2 ^ C.level.fold :=
    length_extRow _ _ hlen
  have hlane : ∀ j, zkLaneO i cs C.n j v = (extRow leaf).getD j 0 := fun j ↦ by
    simp [zkLaneO, Model.leafLanes, hi, leaf]
  have hg : zkLaneO i cs C.n (2 ^ C.level.fold) v = mask := by
    rw [hlane, hrow, List.getD_append_right _ _ _ _ (by rw [hlanes]), hlanes, Nat.sub_self]
    rfl
  have hfold : foldsA γ (zkLaneO i cs C.n) 0 v = dot (eqKernel γ) (extRow (leaf.take w)) := by
    rw [foldsA_eq, ← List.take_of_length_le (show (extRow (leaf.take w)).length ≤
      (eqKernel γ).length by rw [eqKernel_length, hlanes, hγ]), dot_eqKernel_take]
    refine sum_congr rfl fun u _ ↦ ?_
    have hu : bitsToNat u < 2 ^ C.level.fold := hγ ▸ bitsToNat_lt u
    rw [zero_mul, zero_add, hlane, hrow, List.getD_append _ _ _ _ (by rw [hlanes]; exact hu)]
  apply hne
  rw [← C.lanePoly_whatAt ha, baseWord, hg, hfold]
  simp only [mask, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- A domain has at least two points. -/
theorem ZkCode.one_le_logDomain : 1 ≤ C.level.logDomain :=
  Nat.pos_of_ne_zero fun h ↦ by
    have hD := C.hD
    have hp := C.dimension_pos
    rw [h, pow_zero] at hD
    omega

open Classical in
/-- **The base case** (ZOOK Construction 7.2, specification section 8, rows `gamma*`,
`spot queries` and the rounds of the main sumcheck), on the stock program of the bridge. From the
doom after the fold rounds of the last level, `γ*`, the positions and the rounds of the main
sumcheck escape within `εmax` after their grinds, and the verifier never accepts in doom: the
check of `g(x)` in the opened leaves fails. -/
noncomputable def zkBaseTailSpec {i : ℕ} {level : Level}
    (hlev : C.level = level) (hi : i ≠ 0) {Bexc : ℝ}
    (hline : ReedSolomon.LineExactAgreementBound C.dom (C.deg + 1) C.A Bexc) {εmax : ENNReal}
    (eB : eBaseCombination C Bexc ≤ εmax) (eS : eSpot C ≤ εmax) (eT : eTail ≤ εmax)
    (eS1 : (((C.A - 1 : ℕ) : ENNReal) / (C.n : ENNReal)) ^ C.level.queries < 1)
    {count roots row : ℕ} (hcount : i + 1 = count) (hrow : row = 3 * 2 ^ C.level.fold)
    {claim : Model.Claim} (hc : C.ClaimOk claim) (ε : E) {γ : List E} (hγ : γ.length = C.level.fold)
    (τ : E) :
    Spec (zkBaseTail count roots row i level claim ε γ τ)
      (fun h ↦ ZkTailPre C i (C.weight (C.levelW claim ε)) γ τ (commits h)) (fun _ _ ↦ False)
      εmax 0 0 :=
  let w := Model.foldedWeight C.level claim ε γ
  let M := 2 ^ C.level.mainVars
  let Φ := C.weight (C.levelW claim ε)
  Spec.congr (p := readScalar >>= fun mask ↦ sampleChallenge >>= fun c ↦
      readScalars C.level.laneLen >>= fun answer ↦
      grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
      sampleQueries C.level.logDomain C.level.queries >>= fun qs ↦
      sumcheck (mask + c * τ + dot (w.drop M) (answer.drop M)) 3
        (List.replicate C.level.mainVars none) >>= fun x ↦
      require (multilinearEval (w.take M) x.1 * multilinearEval (answer.take M) x.1 = x.2) >>=
        fun _ ↦
      queryOpenings i qs >>= fun lanes ↦
      require (PcsProgram.Completes (fun v row ↦
          let mask := LeanPcs.Model.lanePoly C.level answer (Model.whatAt C.level v) +
            c * dot (eqKernel γ) (extRow row)
          row ++ [mask.c0, mask.c1, mask.c2])
        row qs lanes) >>= fun _ ↦
      VerifierProgram.ret [])
    (by subst hlev; rw [zkBaseTail, PcsProgram.toStock_baseCase _ _ _ _ _ _ _ hcount]; rfl) <|
  (readInv (ZkTailPre C i Φ γ τ) (T := eBaseCombination C Bexc + 0)
    (by simpa using eB)).bind' fun mask ↦
  (Spec.sampleE (Pre := fun h ↦ ZkTailPre C i Φ γ τ (commits h))
    (Post := fun c h ↦ BaseInv C i Φ γ mask c τ (commits h)) (T := 0)
    (eBaseCombination C Bexc) fun h₀ hp ↦ by
      rw [eBaseCombination, ENNReal.div_eq_inv_mul]
      gcongr
      refine Nat.cast_le.mpr ((card_le_card fun c hc ↦ ?_).trans
        (card_baseEsc_le C hline hp.1 (fun v ↦ zkLaneO i (commits h₀) C.n (2 ^ C.level.fold) v)
          mask))
      simp only [mem_filter, mem_univ, true_and, commits_sample] at hc ⊢
      exact fun hT ↦ hc ⟨hT.mono le_rfl le_rfl fun _ _ _ _ _ _ _ ↦ trivial, hp.2.1⟩).bind' fun c ↦
  (readNInv (BaseInv C i Φ γ mask c τ) (T := 0) zero_le C.level.laneLen).bind' fun answer ↦
  (grindInv (fun cs ↦ answer.length = C.level.laneLen ∧ BaseInv C i Φ γ mask c τ cs)
    (b := Whir.queryGrindingBits) (by decide)
    (T := (((C.A - 1 : ℕ) : ENNReal) / (C.n : ENNReal)) ^ C.level.queries + 0)
    (by simpa [eSpot] using eS)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ answer.length = C.level.laneLen ∧
      BaseInv C i Φ γ mask c τ (commits h))
    (Post := fun qs h ↦ SpotInv C i claim ε γ mask c τ answer qs (commits h)) (T := 0)
    (noMoves_sampleQueriesAux _ _ _).noMove eS1 fun h₀ hp ↦ by
      obtain ⟨ha, hv, hS⟩ := hp
      refine (escRet_queries_le (fun qs cs ↦ SpotInv C i claim ε γ mask c τ answer qs cs)
        C.level.logDomain C.level.queries C.one_le_logDomain (by have := C.h64; omega) h₀
        (fun j ↦ dot w answer = mask + c * τ ∧ ∃ h : j < C.n, (⟨j, h⟩ : Fin C.n) ∈ agreeT C.dom
          (fun _ : Fin 0 → Bool ↦ C.lanePoly fun e ↦ answer.getD e 0)
            fun _ ↦ baseWord C i γ c (commits h₀))
        fun qs hqs _ hQ q hq ↦ ?_).trans ?_
      · have h3 : ¬ (dot w answer = mask + c * τ → SpotBad C i γ c answer qs (commits h₀)) :=
          fun h ↦ hQ ⟨ha, hS, hqs, h⟩
        simp only [SpotBad] at h3
        push Not at h3
        exact ⟨h3.1, hqs q hq, (mem_agreeT _ _ _ _).mpr fun _ ↦ h3.2 ⟨q, hqs q hq⟩ hq⟩
      · have hcard : (univ.filter fun j : Fin (2 ^ C.level.logDomain) ↦
            dot w answer = mask + c * τ ∧ ∃ h : (j : ℕ) < C.n, (⟨j, h⟩ : Fin C.n) ∈ agreeT C.dom
              (fun _ : Fin 0 → Bool ↦ C.lanePoly fun e ↦ answer.getD e 0)
                fun _ ↦ baseWord C i γ c (commits h₀)).card ≤ C.A - 1 := by
          by_cases ht : dot w answer = mask + c * τ
          · refine (card_le_card fun j hj ↦ ?_).trans (show (agreeT C.dom
                (fun _ : Fin 0 → Bool ↦ C.lanePoly fun e ↦ answer.getD e 0)
                  fun _ ↦ baseWord C i γ c (commits h₀)).card ≤ C.A - 1 by
              by_contra hA
              refine hv (fun _ ↦ C.lanePoly fun e ↦ answer.getD e 0)
                (fun _ ↦ C.natDegree_lanePoly_le _) (by omega) trivial ?_
              rw [C.tclaim_lanePoly_answer hc ε hγ ha]
              exact ht)
            obtain ⟨-, h, hj⟩ := (mem_filter.mp hj).2
            exact hj
          · simp [ht]
        rw [show ((C.n : ℕ) : ENNReal) = 2 ^ C.level.logDomain by simp]
        gcongr).bind' fun qs ↦
  ((orInvSpec (tailSpec (fun r ↦ multilinearEval (w.take M) r) (answer.take M) eT
      C.level.mainVars [] (mask + c * τ + dot (w.drop M) (answer.drop M)))
    (fun h ↦ ZkShapeAt C i (commits h) ∧ (∀ q ∈ qs, q < C.n) ∧
      answer.length = C.level.laneLen ∧ SpotBad C i γ c answer qs (commits h))
    fun h l hX ↦ by
      rw [commits_append]
      exact ⟨zkShapeAt_append C hX.1 _, hX.2.1, hX.2.2.1,
        spotBad_append C (zkShapeAt_lt C hX.1) hX.2.2.2 _⟩).mono
    (fun h hp ↦ by
      obtain ⟨ha, hS, hq, himp⟩ := hp
      have hw : w.length = C.level.laneLen := C.length_foldedWeight hc ε γ
      have hM : M ≤ C.level.laneLen := by
        simp only [M, Level.laneLen]; omega
      by_cases ht : dot w answer = mask + c * τ
      · exact Or.inr ⟨hS, hq, ha, himp ht⟩
      · refine Or.inl ⟨?_, ?_, fun heq ↦ ht ?_⟩
        · simp only [List.length_take, List.length_nil, zero_add, ha, M]; omega
        · have := isMultiaffine_multilinearEval (m := C.level.mainVars) (t := w.take M)
            (by simp only [List.length_take, hw, M]; omega)
          simpa using this
        · rw [← claimSum_main_add_dot (M := C.level.mainVars) (by omega) (by rw [hw, ha]), heq,
            add_assoc, CharTwo.add_self_eq_zero, add_zero])
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun x ↦
  (Spec.require (Post := fun _ h ↦ ZkShapeAt C i (commits h) ∧ (∀ q ∈ qs, q < C.n) ∧
      answer.length = C.level.laneLen ∧ SpotBad C i γ c answer qs (commits h))
    fun _ hp hc ↦ hp.elim (fun hd ↦ absurd hc (by simpa using tailDone_ne _ _ hd)) id).bind'
    fun _ ↦
  (Spec.queryP (Pre := fun h ↦ ZkShapeAt C i (commits h) ∧ (∀ q ∈ qs, q < C.n) ∧
      answer.length = C.level.laneLen ∧ SpotBad C i γ c answer qs (commits h))
    (Post := fun lanes _ ↦ ¬ PcsProgram.Completes (fun v row ↦
          let mask := LeanPcs.Model.lanePoly C.level answer (Model.whatAt C.level v) +
            c * dot (eqKernel γ) (extRow row)
          row ++ [mask.c0, mask.c1, mask.c2])
        row qs lanes) (T := 0) i qs
    fun h₀ lanes hp hans ↦ by
      obtain ⟨hS, hq, ha, hbad⟩ := hp
      rw [answer_eq_map C hS hq hans, hrow]
      exact not_completes_base C hi hγ ha hbad).bind' fun _ ↦
  (Spec.require (Post := fun _ _ ↦ False) fun _ hp hc ↦ hp hc).bind' fun _ ↦
  Spec.ret (Post := fun _ _ ↦ False) []

/-! ## The code switch -/

variable (C' : ZkCode)

/-- The weight of a sum of lifted weights is the sum of their weights. -/
theorem weight_liftW_sum {J : ℕ} (c : Fin J → E) (w : Fin J → ℕ → E) (r : List E) :
    C'.weight (liftW C C' fun j ↦ ∑ k, c k * w k j) r =
      ∑ k, c k * C'.weight (liftW C C' (w k)) r := by
  have hl : ∀ u e, liftW C C' (fun j ↦ ∑ k, c k * w k j) u e = ∑ k, c k * liftW C C' (w k) u e :=
    fun u e ↦ by unfold liftW; split_ifs <;> simp
  simp only [ZkCode.weight, hl, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun e _ ↦ by ring

/-- The dot product of the powers from `a` with the values `g`. -/
theorem dot_powersFrom_ofFn (ξ : E) : ∀ {t : ℕ} (a : E) (g : Fin t → E),
    dot (powersFrom a ξ t) (List.ofFn g) = ∑ q : Fin t, a * ξ ^ (q : ℕ) * g q
  | 0, _, _ => by simp [dot, powersFrom]
  | t + 1, a, g => by
    have ih := dot_powersFrom_ofFn ξ (a * ξ) (fun q : Fin t ↦ g q.succ)
    rw [dot, ← List.sum_eq_foldl] at ih ⊢
    rw [powersFrom, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (sum_congr rfl fun q _ ↦ by ring)

/-- The value of the switch claims batched by `ρ`. -/
theorem sum_switchV (τ y : E) (Cw : Fin C.n → E) {t : ℕ} (qs : Fin t → Fin C.n) (ξ : E) :
    ∑ k : Fin (t + 2), ξ ^ (k : ℕ) * switchV C τ y Cw qs k =
      τ + ξ * y + dot (powersFrom (ξ * ξ) ξ t) (List.ofFn fun q ↦ Cw (qs q)) := by
  rw [dot_powersFrom_ofFn]
  simp only [Fin.sum_univ_succ, switchV, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, pow_zero, one_mul, zero_add, add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (by ring) (sum_congr rfl fun q _ ↦ by ring))

open Classical in
/-- **Two groups of challenges' escape.** A predicate of the pair and the commitments breaks at
most on the pairs of `bad`. -/
theorem escRet_sampleTwo_le {a b : ℕ} (Post : List E × List E → List (ℕ × ℕ × Word) → Prop)
    (h₀ : List Ev) (bad : Finset ((Fin a → E) × (Fin b → E)))
    (hbad : ∀ f g, ¬ Post (List.ofFn f, List.ofFn g) (commits h₀) → (f, g) ∈ bad) :
    escRet (fun p h ↦ Post p (commits h)) h₀ [] (sampleChallenges a >>= fun z ↦
        sampleChallenges b >>= fun β ↦ VerifierProgram.ret (z, β)) ≤
      (Fintype.card E : ENNReal)⁻¹ ^ (a + b) * bad.card := by
  unfold escRet
  rw [retExp_commits (fun p cs ↦ if Post p cs then (0 : ENNReal) else 1), List.append_nil]
  simp only [bind_eq, retExp_bind, retExp, retExp_sampleN]
  rw [← Finset.mul_sum, ← mul_assoc, ← pow_add]
  gcongr
  calc ∑ f : Fin a → E, ∑ g : Fin b → E,
        (if Post (List.ofFn f, List.ofFn g) (commits h₀) then (0 : ENNReal) else 1)
      ≤ ∑ f : Fin a → E, ∑ g : Fin b → E, (if (f, g) ∈ bad then (1 : ENNReal) else 0) :=
        sum_le_sum fun f _ ↦ sum_le_sum fun g _ ↦ by
          by_cases hq : Post (List.ofFn f, List.ofFn g) (commits h₀)
          · simp [hq]
          · simp [hq, hbad f g hq]
    _ = bad.card := by rw [← Fintype.sum_prod_type', Finset.sum_boole]; simp


/-- The out-of-domain point and the pad weights of lists, as the arguments of `switchOod`. -/
def oodOf (z betas : List E) : Vector E C.level.logLaneLen × (Fin C.level.padLen → E) :=
  (Vector.ofFn fun k ↦ z.getD k 0, fun q ↦ betas.getD q 0)

theorem oodOf_ofFn (f : Fin C.level.logLaneLen → E) (g : Fin C.level.padLen → E) :
    oodOf C (List.ofFn f) (List.ofFn g) = (Vector.ofFn f, g) := by
  simp only [oodOf, Prod.mk.injEq]
  exact ⟨congrArg Vector.ofFn (funext fun k ↦ by simp [List.getD_eq_getElem?_getD]),
    funext fun q ↦ by simp [List.getD_eq_getElem?_getD]⟩

/-- The out-of-domain point of a code switch has a coordinate. -/
theorem one_le_logDimension : 1 ≤ C.level.logLaneLen :=
  Nat.pos_of_ne_zero fun h ↦ by
    have hk := dimension_le_logDimension C
    have hp := Nat.one_le_two_pow (n := C.level.mainVars)
    rw [h] at hk
    simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen, Level.seedLen,
      pow_zero] at hk
    omega

/-- A row of at least `3 m` words has at least `m` lanes. -/
theorem le_length_extRow : ∀ (m : ℕ) (l : List K), 3 * m ≤ l.length → m ≤ (extRow l).length
  | 0, _, _ => Nat.zero_le _
  | m + 1, a :: b :: c :: l, h => by
    simp only [extRow, List.length_cons]
    exact Nat.succ_le_succ (le_length_extRow m l (by simp at h; omega))
  | _ + 1, [], h => by simp at h
  | _ + 1, [_], h => absurd h (by simp; omega)
  | _ + 1, [_, _], h => absurd h (by simp; omega)

/-- **The doom after the next commitment** of a code switch from level `i`. -/
def SwitchInv (i : ℕ) (Φ : List E → E) (γ : List E) (τ : E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol C.level.logDomain C.dom (fun _ : Fin 0 → Bool ↦ foldsA γ (zkLaneO i cs C.n) 0)
    (fun r ↦ Φ (γ ++ r)) τ C.A C.deg (fun _ ↦ True) ∧ ZkShapeAt C i cs ∧
      ZkShapeAt C' (i + 1) cs ∧ cs.length = i + 2

/-- **The doom after the out-of-domain point and the pad weights.** They separate the next
list. -/
def OodInv (i : ℕ) (Φ : List E → E) (γ : List E) (τ : E) (z betas : List E)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  SwitchInv C C' i Φ γ τ cs ∧ z.length = C.level.logLaneLen ∧ betas.length = C.level.padLen ∧
    SwitchSep C C' (rowsOf C'.level.fold (zkLaneO (i + 1) cs C'.n)) (oodOf C z betas)

open Classical in
/-- **The out-of-domain point and the pad weights' escape** is at most `eSwitchOod`. -/
theorem escRet_switchOod_le {i : ℕ} {Φ : List E → E} {γ : List E} {τ : E} {h₀ : List Ev}
    (hI : SwitchInv C C' i Φ γ τ (commits h₀)) :
    escRet (fun p h ↦ OodInv C C' i Φ γ τ p.1 p.2 (commits h)) h₀ []
      (sampleChallenges C.level.logLaneLen >>= fun z ↦ sampleChallenges C.level.padLen >>= fun β ↦
        VerifierProgram.ret (z, β)) ≤ eSwitchOod C C' := by
  set Q' := rowsOf C'.level.fold (zkLaneO (i + 1) (commits h₀) C'.n)
  refine (escRet_sampleTwo_le _ h₀ (univ.filter fun fg ↦ ¬ SwitchSep C C' Q'
    (Vector.ofFn fg.1, fg.2)) fun f g hf ↦ ?_).trans ?_
  · simp only [mem_filter, mem_univ, true_and]
    intro hsep
    exact hf ⟨hI, by simp, by simp, by rw [oodOf_ofFn]; exact hsep⟩
  · have hcard : (univ.filter fun fg : (Fin C.level.logLaneLen → E) × (Fin C.level.padLen → E) ↦
        ¬ SwitchSep C C' Q' (Vector.ofFn fg.1, fg.2)).card ≤ C'.listMax.choose 2 *
          ((C.level.logLaneLen + 1) *
            Fintype.card E ^ (C.level.logLaneLen - 1 + C.level.padLen)) := by
      refine (card_le_card_of_injOn (fun fg ↦ (Vector.ofFn fg.1, fg.2)) (fun fg hfg ↦ ?_)
        fun fg _ fg' _ h ↦ ?_).trans (card_switchSep_le C C' Q')
      · simpa using hfg
      · simp only [Prod.mk.injEq] at h
        refine Prod.ext (funext fun k ↦ ?_) h.2
        simpa using congrArg (·[k]) h.1
    have hk := one_le_logDimension C
    set M := C.level.logLaneLen - 1 + C.level.padLen
    have hM : C.level.logLaneLen + C.level.padLen = M + 1 := by omega
    have hN0 : (Fintype.card E : ENNReal) ≠ 0 := by simp
    have hNt : (Fintype.card E : ENNReal) ≠ ⊤ := by simp
    refine (mul_le_mul' le_rfl (Nat.cast_le.mpr hcard)).trans (le_of_eq ?_)
    rw [eSwitchOod, hM]
    calc (Fintype.card E : ENNReal)⁻¹ ^ (M + 1) * ((C'.listMax.choose 2 *
          ((C.level.logLaneLen + 1) * Fintype.card E ^ M) : ℕ) : ENNReal)
        = ((Fintype.card E : ENNReal) * (Fintype.card E : ENNReal)⁻¹) ^ M *
          (((C'.listMax.choose 2 * (C.level.logLaneLen + 1) : ℕ) : ENNReal) *
            (Fintype.card E : ENNReal)⁻¹) := by push_cast; ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hN0 hNt, one_pow, one_mul, ENNReal.div_eq_inv_mul,
          mul_comm]


theorem toList_oodOf {z : List E} (hz : z.length = C.level.logLaneLen) (betas : List E) :
    (oodOf C z betas).1.toList = z := by
  refine List.ext_getElem (by simp [hz]) fun k h₁ h₂ ↦ ?_
  simp [oodOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

theorem ofFn_oodOf (z : List E) {betas : List E} (hb : betas.length = C.level.padLen) :
    List.ofFn (oodOf C z betas).2 = betas := by
  refine List.ext_getElem (by simp [hb]) fun k h₁ h₂ ↦ ?_
  simp [oodOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- The next level's claim of a code switch at `ρ` and the positions `f` violates the list of the
next word. -/
def NextViol (i : ℕ) (Φ : List E → E) (γ : List E) (τ : E) (z betas : List E) (y ξ : E) {t : ℕ}
    (f : Fin t → Fin C.n) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol C'.level.logDomain C'.dom (rowsOf C'.level.fold (zkLaneO (i + 1) cs C'.n))
    (fun r ↦ ∑ k : Fin (t + 2), ξ ^ (k : ℕ) *
      C'.weight (liftW C C' (switchW C (fun r ↦ Φ (γ ++ r)) (oodOf C z betas) f k)) r)
    (∑ k : Fin (t + 2), ξ ^ (k : ℕ) * switchV C τ y (foldsA γ (zkLaneO i cs C.n) 0) f k)
    C'.A C'.deg fun _ ↦ True

open Classical in
/-- **The doom after the positions** of a code switch. At most `(t + 1) L_(i+1)` challenges `ρ`
leave `NextViol`. -/
def XiInv (i : ℕ) (Φ : List E → E) (γ : List E) (τ : E) (z betas : List E) (y : E)
    (qs : List ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  OodInv C C' i Φ γ τ z betas cs ∧ qs.length = C.level.queries ∧ (∀ q ∈ qs, q < C.n) ∧
    ∀ f : Fin C.level.queries → Fin C.n, qs = List.ofFn (fun k ↦ (f k : ℕ)) →
      (univ.filter fun ξ ↦ ¬ NextViol C C' i Φ γ τ z betas y ξ f cs).card ≤
        (C.level.queries + 1) * C'.listMax

open Classical in
/-- **The positions' escape** of a code switch is at most `((A_i − 1)/N_i)^t`. -/
theorem escRet_switchQueries_le (hκ : C.level.mainVars = C'.level.fold + C'.level.mainVars)
    (hpad : C.level.seedMaskAuxLen + C.level.padLen = 2 ^ C'.level.fold * C'.level.auxLen) {i : ℕ}
    {Φ : List E → E} {γ : List E} {τ : E} {z betas : List E} (y : E) {h₀ : List Ev}
    (hI : OodInv C C' i Φ γ τ z betas (commits h₀)) :
    escRet (fun qs h ↦ XiInv C C' i Φ γ τ z betas y qs (commits h)) h₀ []
      (sampleQueries C.level.logDomain C.level.queries) ≤
        (((C.A - 1 : ℕ) : ENNReal) / (C.n : ENNReal)) ^ C.level.queries := by
  obtain ⟨⟨hv, -⟩, -, -, hsep⟩ := id hI
  obtain ⟨S, hScard, hmem⟩ := exists_switchAgreeSet C C' hv hsep y
  refine (escRet_queries_le (fun qs cs ↦ XiInv C C' i Φ γ τ z betas y qs cs) C.level.logDomain
    C.level.queries C.one_le_logDomain (by have := C.h64; omega) h₀
    (fun j ↦ ∃ h : j < C.n, (⟨j, h⟩ : Fin C.n) ∈ S) fun qs hqs hl hQ q hq ↦ ?_).trans ?_
  · have h3 : ¬ ∀ f : Fin C.level.queries → Fin C.n, qs = List.ofFn (fun k ↦ (f k : ℕ)) →
        (univ.filter fun ξ ↦ ¬ NextViol C C' i Φ γ τ z betas y ξ f (commits h₀)).card ≤
          (C.level.queries + 1) * C'.listMax := fun h ↦ hQ ⟨hI, hl, hqs, h⟩
    push Not at h3
    obtain ⟨f, rfl, hf⟩ := h3
    have hall : ∀ k, f k ∈ S := fun k ↦ by
      by_contra hk
      exact absurd (card_switchLamEsc_le C C' hκ hpad (B := fun _ ↦ True) hmem f ⟨k, hk⟩)
        (not_le.mpr hf)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨(f k).isLt, hall k⟩
  · rw [show ((C.n : ℕ) : ENNReal) = 2 ^ C.level.logDomain by simp]
    have hcard : (univ.filter fun j : Fin (2 ^ C.level.logDomain) ↦
        ∃ h : (j : ℕ) < C.n, (⟨j, h⟩ : Fin C.n) ∈ S).card ≤ C.A - 1 :=
      (card_le_card fun j hj ↦ by
        obtain ⟨h, hj⟩ := (mem_filter.mp hj).2
        exact hj).trans (by omega)
    gcongr


private theorem zipWith_take_length : ∀ a b : List E,
    List.zipWith (· * ·) a (b.take a.length) = List.zipWith (· * ·) a b
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: a, y :: b => by simp [zipWith_take_length a b]

/-- The products of two lists, the second cut to the length of the first. -/
theorem dot_take_length (a b : List E) : dot a (b.take a.length) = dot a b := by
  simp only [dot, zipWith_take_length]

/-- **The verifier's fold of an opened leaf** of commitment `i` is the folded oracle there. -/
theorem dot_eqKernel_leafLanes (γ : List E) (i : ℕ) (cs : List (ℕ × ℕ × Word)) (v : Fin C.n) :
    dot (eqKernel γ) (Model.leafLanes i (wordOf cs i v)) = foldsA γ (zkLaneO i cs C.n) 0 v := by
  rw [← dot_take_length, dot_eqKernel_take, foldsA_eq]
  refine sum_congr rfl fun u _ ↦ ?_
  simp [zkLaneO]

/-- **The verifier's claim after the code switch** of level `i` (`codeSwitch`), from the claim, its
`ε`, the lane point `γ`, the output `τ`, the out-of-domain point `z`, the pad weights, `λ`, the
positions, the answer `y` and the opened leaves. -/
def zkNextClaim (i : ℕ) (level next : Level) (claim : Model.Claim) (ε : E)
    (γ z betas : List E) (lam : E) (qs : List ℕ) (τ y : E) (leaves : List (List K)) : Model.Claim :=
  ⟨τ + lam * y + dot (powersFrom (lam * lam) lam qs.length)
      (leaves.map fun leaf ↦ dot (eqKernel γ) (Model.leafLanes i leaf)),
    Model.laneWeights next
      (Model.messageWeight level (Model.foldedWeight level claim ε γ) z betas lam qs)⟩

/-- **The stock program of a code switch** of level `i` after its fold rounds, then `k` of the
next claim and the pad weights. The next commitment is declared with leaves of
`3 · 2^k` words and `levelExtra` more, and the leaves are opened. -/
def zkSwitchTail {α : Type} (count roots i : ℕ)
    (level next : Level) (k : Model.Claim → List E → VerifierProgram α)
    (claim : Model.Claim) (ε : E) (γ : List E) (τ : E) : VerifierProgram α :=
  readCommitment next.logDomain (3 * 2 ^ next.fold + PcsProgram.levelExtra count roots)
      (3 * 2 ^ next.fold + PcsProgram.levelExtra count roots) >>= fun _ ↦
    (sampleChallenges level.logLaneLen >>= fun z ↦ sampleChallenges level.padLen >>= fun β ↦
      VerifierProgram.ret (z, β)) >>= fun p ↦ readScalar >>= fun y ↦
    grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
    sampleQueries level.logDomain level.queries >>= fun qs ↦ sampleChallenge >>= fun ξ ↦
    queryOpenings i qs >>= fun leaves ↦
    k (zkNextClaim i level next claim ε γ p.1 p.2 ξ qs τ y leaves) p.2

/-- `toStock` of a code switch, then more, is `zkSwitchTail`. -/
theorem toStock_codeSwitch_eq {β : Type} (count roots row i : ℕ) (level next : Level)
    (claim : Model.Claim) (ε : E) (γ : List E) (τ : E) (f : Model.Claim × List E → PcsProgram β)
    (h : i + 1 ≠ count) :
    PcsProgram.toStock count roots row
        ((Model.codeSwitch i level next ⟨γ, τ, Model.foldedWeight level claim ε γ⟩).bind f) =
      zkSwitchTail count roots i level next (fun c betas ↦
        PcsProgram.toStock count (roots + 1) (3 * 2 ^ next.fold) (f (c, betas))) claim ε γ τ := by
  rw [PcsProgram.toStock_codeSwitch _ _ _ _ _ _ _ _ h]
  simp only [zkSwitchTail, bind_eq, bind_assoc, ret_bind]
  rfl

/-- **The doom after `ρ`** of a code switch. The next level starts in its doom with the claim
from the leaves of commitment `i` at the positions. -/
def NextPre (i : ℕ) (claim : Model.Claim) (ε : E) (γ : List E) (τ : E) (z betas : List E) (y ξ : E)
    (qs : List ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ZkShapeAt C i cs ∧ (∀ q ∈ qs, q < C.n) ∧ ZkLevelPre C' (i + 1)
    (fun _ ↦ zkNextClaim i C.level C'.level claim ε γ z betas ξ qs τ y
      (qs.map (wordOf cs i))) cs

open Classical in
/-- **`ρ` of a code switch** (ZOOK Theorem 9.12, specification section 8, row `positions, rho_i`).
From the doom after the positions, at most `(t + 1) L_(i+1)` challenges `ρ` leave the next
level's doom. -/
theorem card_switchLam_le (hκ : C.level.mainVars = C'.level.fold + C'.level.mainVars)
    (hpad : C.level.seedMaskAuxLen + C.level.padLen = 2 ^ C'.level.fold * C'.level.auxLen) {i : ℕ}
    {claim : Model.Claim} (hc : C.ClaimOk claim) (ε : E) {γ : List E} (hγ : γ.length = C.level.fold)
    {τ : E} {z betas : List E} {y : E} {qs : List ℕ} {cs : List (ℕ × ℕ × Word)}
    (hI : XiInv C C' i (C.weight (C.levelW claim ε)) γ τ z betas y qs cs) :
    (univ.filter fun ξ ↦ ¬ NextPre C C' i claim ε γ τ z betas y ξ qs cs).card ≤
      (C.level.queries + 1) * C'.listMax := by
  obtain ⟨⟨⟨-, hS, hS', hlen⟩, hz, hb, -⟩, hql, hq, hcount⟩ := hI
  let f : Fin C.level.queries → Fin C.n := fun k ↦ ⟨qs[k], hq _ (List.getElem_mem _)⟩
  have hqf : qs = List.ofFn fun k ↦ (f k : ℕ) :=
    List.ext_getElem (by simp [hql]) fun k h₁ h₂ ↦ by simp [f]
  refine (card_le_card fun ξ hξ ↦ ?_).trans (hcount f hqf)
  simp only [mem_filter, mem_univ, true_and] at hξ ⊢
  intro hnv
  refine hξ ⟨hS, hq, fun _ ↦ claimOk_laneWeights C' _ _, hS', hlen, fun maskSum ↦ ?_⟩
  simp only [Nat.add_one_ne_zero, ite_false, one_mul]
  set c := zkNextClaim i C.level C'.level claim ε γ z betas ξ qs τ y
    (qs.map (wordOf cs i))
  have hW : C'.weight (C'.claimW c) = fun r ↦ ∑ k : Fin (C.level.queries + 2), ξ ^ (k : ℕ) *
      C'.weight (liftW C C' (switchW C (fun r ↦ C.weight (C.levelW claim ε) (γ ++ r))
        (oodOf C z betas) f k)) r := by
    have hc' : C'.claimW c = liftW C C' fun j ↦ ∑ k : Fin (C.level.queries + 2), ξ ^ (k : ℕ) *
        switchW C (fun r ↦ C.weight (C.levelW claim ε) (γ ++ r)) (oodOf C z betas) f k j :=
      funext fun u ↦ funext fun e ↦ by
        have := claimW_codeSwitch C C' hκ hpad hc hγ ε ξ c.value (oodOf C z betas) f u e
        rw [toList_oodOf C hz, ofFn_oodOf C z hb, ← hqf] at this
        exact this
    funext r
    rw [hc', weight_liftW_sum]
  have hrow : (qs.map (wordOf cs i)).map (fun leaf ↦ dot (eqKernel γ) (Model.leafLanes i leaf)) =
      List.ofFn fun q ↦ foldsA γ (zkLaneO i cs C.n) 0 (f q) := by
    rw [hqf, List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext fun q ↦ dot_eqKernel_leafLanes C γ i cs (f q))
  have hV : c.value = ∑ k : Fin (C.level.queries + 2), ξ ^ (k : ℕ) *
      switchV C τ y (foldsA γ (zkLaneO i cs C.n) 0) f k := by
    rw [sum_switchV]
    simp only [c, zkNextClaim, hrow, hql]
  refine (card_le_card fun ε' hε' ↦ ?_).trans (C'.card_succEsc_le (claim := c)
    (by rw [hW, hV]; exact hnv) maskSum)
  simp only [mem_filter, mem_univ, true_and] at hε' ⊢
  exact fun h ↦ hε' ((foldInv_nil C').mpr h)

theorem noMoves_sampleTwo (a b : ℕ) :
    NoMoves (sampleChallenges a >>= fun z ↦ sampleChallenges b >>= fun β ↦
      VerifierProgram.ret (z, β)) :=
  (noMoves_sampleN a).bind fun _ ↦ (noMoves_sampleN b).bind fun _ ↦ NoMoves.ret _

open Classical in
/-- **The code switch** (ZOOK Construction 9.9, specification section 8, rows `z_i, beta_i` and
`positions, rho_i`), on the stock program of the bridge. From the doom after the fold rounds of
level `i`, the out-of-domain point with the pad weights, the positions and `ρ` escape within
`εmax` after their grinds, and the next level starts in its doom. -/
noncomputable def zkSwitchTailSpec {α : Type} {Post : α → List Ev → Prop} {εmax T : ENNReal}
    {i : ℕ} (hκ : C.level.mainVars = C'.level.fold + C'.level.mainVars)
    (hpad : C.level.seedMaskAuxLen + C.level.padLen = 2 ^ C'.level.fold * C'.level.auxLen)
    (eO : eSwitchOod C C' ≤ εmax) (eO1 : eSwitchOod C C' < 1) (eQ : eSwitchQuery C C' ≤ εmax)
    (eQ1 : (((C.A - 1 : ℕ) : ENNReal) / (C.n : ENNReal)) ^ C.level.queries < 1)
    (count roots : ℕ) {claim : Model.Claim}
    (hc : C.ClaimOk claim) (ε : E) {γ : List E} (hγ : γ.length = C.level.fold) (τ : E)
    (k : Model.Claim → List E → VerifierProgram α)
    (cont : ∀ c betas, Spec (k c betas) (fun h ↦ ZkLevelPre C' (i + 1) (fun _ ↦ c) (commits h))
      Post εmax 0 T) :
    Spec (zkSwitchTail count roots i C.level C'.level k claim ε γ τ)
      (fun h ↦ ZkTailPre C i (C.weight (C.levelW claim ε)) γ τ (commits h)) Post εmax 0 T :=
  let Φ := C.weight (C.levelW claim ε)
  let W := 3 * 2 ^ C'.level.fold + PcsProgram.levelExtra count roots
  (commitInv (ZkTailPre C i Φ γ τ) (SwitchInv C C' i Φ γ τ) _ _ _ (fun cs Wd hP hWS ↦ by
      obtain ⟨hv, ⟨wd, W₀, hW₀, hl₀⟩, hlen⟩ := hP
      have hi : i < cs.length := by omega
      refine ⟨by rw [zkLaneO_append _ [_] hi]; exact hv,
        ⟨wd, W₀, by rw [List.getElem?_append_left hi]; exact hW₀, hl₀⟩,
        ⟨W, Wd, ?_, fun v ↦ ?_⟩, by simp [hlen]⟩
      · rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      · simp only [Model.leafLanes, Nat.add_one_ne_zero, ↓reduceIte]
        exact le_length_extRow _ _ (by rw [hWS v]; omega)) (T := eSwitchOod C C' + 0)
    (by simpa using eO)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ SwitchInv C C' i Φ γ τ (commits h))
    (Post := fun p h ↦ OodInv C C' i Φ γ τ p.1 p.2 (commits h)) (T := 0)
    (noMoves_sampleTwo _ _).noMove eO1 fun h₀ hp ↦ escRet_switchOod_le C C' hp).bind' fun p ↦
  (readInv (OodInv C C' i Φ γ τ p.1 p.2) (T := 0) zero_le).bind' fun y ↦
  (grindInv (OodInv C C' i Φ γ τ p.1 p.2) (b := Whir.queryGrindingBits)
    (by decide) (T := (((C.A - 1 : ℕ) : ENNReal) / (C.n : ENNReal)) ^ C.level.queries +
      ((((C.level.queries + 1) * C'.listMax : ℕ) : ENNReal) / (Fintype.card E : ENNReal) + 0))
    (by simpa [eSwitchQuery] using eQ)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ OodInv C C' i Φ γ τ p.1 p.2 (commits h))
    (Post := fun qs h ↦ XiInv C C' i Φ γ τ p.1 p.2 y qs (commits h))
    (T := (((C.level.queries + 1) * C'.listMax : ℕ) : ENNReal) / (Fintype.card E : ENNReal) + 0)
    (noMoves_sampleQueriesAux _ _ _).noMove eQ1 fun h₀ hp ↦
      escRet_switchQueries_le C C' hκ hpad y hp).bind' fun qs ↦
  (Spec.sampleE (Pre := fun h ↦ XiInv C C' i Φ γ τ p.1 p.2 y qs (commits h))
    (Post := fun ξ h ↦ NextPre C C' i claim ε γ τ p.1 p.2 y ξ qs (commits h)) (T := 0)
    ((((C.level.queries + 1) * C'.listMax : ℕ) : ENNReal) / (Fintype.card E : ENNReal))
    fun h₀ hp ↦ by
      rw [ENNReal.div_eq_inv_mul]
      gcongr
      refine Nat.cast_le.mpr ((card_le_card fun ξ hξ ↦ ?_).trans
        (card_switchLam_le C C' hκ hpad hc ε hγ hp))
      simpa only [mem_filter, mem_univ, true_and, commits_sample] using hξ).bind' fun ξ ↦
  (Spec.queryP (Pre := fun h ↦ NextPre C C' i claim ε γ τ p.1 p.2 y ξ qs (commits h))
    (Post := fun lanes h ↦ ZkLevelPre C' (i + 1)
      (fun _ ↦ zkNextClaim i C.level C'.level claim ε γ p.1 p.2 ξ qs τ y lanes)
        (commits h)) (T := 0) i qs
    fun h₀ lanes hp hans ↦ by
      rw [answer_eq_map C hp.1 hp.2.1 hans, commits_append_query]
      exact hp.2.2).bind' fun _ ↦
  cont _ p.2

/-! ## The levels -/

/-- `toStock` of a program, then a value of its result: the stock program, then the value. -/
theorem toStock_bind_ret {α β : Type} (count : ℕ) (g : α → β) :
    ∀ (roots row : ℕ) (p : PcsProgram α),
      PcsProgram.toStock count roots row (p.bind fun a ↦ .ret (g a)) =
        (PcsProgram.toStock count roots row p).bind fun a ↦ VerifierProgram.ret (g a)
  | _, _, .ret _ => rfl
  | _, _, .fail => rfl
  | roots, row, .read k => by
    simp only [PcsProgram.bind, PcsProgram.toStock, VerifierProgram.bind]
    exact congrArg _ (funext fun x ↦ toStock_bind_ret count g roots row (k x))
  | roots, row, .sample k => by
    simp only [PcsProgram.bind, PcsProgram.toStock, VerifierProgram.bind]
    exact congrArg _ (funext fun x ↦ toStock_bind_ret count g roots row (k x))
  | roots, row, .grind _ k => by
    simp only [PcsProgram.bind, PcsProgram.toStock, VerifierProgram.bind]
    exact congrArg _ (toStock_bind_ret count g roots row k)
  | roots, _, .commit _ w r k => by
    simp only [PcsProgram.bind, PcsProgram.toStock, VerifierProgram.bind]
    exact congrArg _ (toStock_bind_ret count g (roots + 1) r k)
  | roots, row, .query i _ _ k => by
    simp only [PcsProgram.bind, PcsProgram.toStock, VerifierProgram.bind]
    refine congrArg _ (funext fun leaves ↦ ?_)
    by_cases hc : i + 1 = count <;> simp only [hc, ↓reduceIte]
    · rw [VerifierProgram.bind_assoc, toStock_bind_ret count g roots row (k leaves)]
    · exact toStock_bind_ret count g roots row (k leaves)

/-- The positions of a level with a threshold at most its block length and a query escape with
probability below one before their grind. -/
theorem ZkCode.eQuery_lt_one (hA : C.A ≤ C.n) (ht : 1 ≤ C.level.queries) :
    (((C.A - 1 : ℕ) : ENNReal) / (C.n : ENNReal)) ^ C.level.queries < 1 := by
  have hn : 0 < C.n := Nat.two_pow_pos _
  refine pow_lt_one₀ zero_le ?_ (by omega)
  rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  exact_mod_cast (by omega : C.A - 1 < C.n)

/-- A member of a list is at most its largest member. -/
theorem le_foldr_max {e : ENNReal} : ∀ {l : List ENNReal}, e ∈ l → e ≤ l.foldr max 0
  | _ :: _, List.Mem.head _ => le_max_left _ _
  | _ :: _, List.Mem.tail _ h => (le_foldr_max h).trans (le_max_right _ _)

open Classical in
/-- **The levels' specification**, on the stock program of the bridge. From level `i`'s doom,
every message escapes within `εmax` after its grind and the verifier never accepts in doom.
The opening has `count` levels, the last of them is level `i + l.length - 1` and not level `0`,
and the newest commitment has rows of `3 · 2^k_i` words if `i ≠ 0`. -/
noncomputable def zkLevelsSpec (count : ℕ)
    (codes : ℕ → ZkCode) (Bexc : ℕ → ℝ)
    {εmax : ENNReal} (hε1 : εmax < 1) :
    (l : List Level) → (i roots row : ℕ) → ZkLadderOk codes Bexc i l →
      ShapeChain l → (∀ e ∈ zkErrors codes Bexc i l, e ≤ εmax) →
      (∀ j < l.length, (codes (i + j)).A ≤ (codes (i + j)).n ∧
        1 ≤ (codes (i + j)).level.queries) → (i ≠ 0 ∨ 1 < l.length) → i + l.length = count →
      (∀ level ∈ l.head?, i ≠ 0 → row = 3 * 2 ^ level.fold) →
      (claimOf : E → Model.Claim) →
      Spec (PcsProgram.toStock count roots row (Model.whirLevels i l claimOf))
        (fun h ↦ ZkLevelPre (codes i) i claimOf (commits h)) (fun _ _ ↦ False) εmax 0 0
  | [], _, _, _, _, _, _, _, _, _, _, _ => Spec.congr (p := VerifierProgram.fail)
      (by rw [Model.whirLevels]; rfl) Spec.fail
  | [level], i, roots, row, hA, _, hlane, hnum, hbase, hcount, hrow, claimOf =>
    have hi : i ≠ 0 := hbase.resolve_right (by simp)
    Spec.congr (p := zkHead level claimOf fun claim ε γ τ ↦
        zkBaseTail count roots row i level claim ε γ τ)
      (by rw [PcsProgram.whirLevels_base, toStock_rounds_eq]; rfl) <|
    zkHeadSpec (codes i) hA.1 hA.2.1 (hlane _ (by simp [zkErrors]))
      (fun j hj ↦ hlane _ (by
      simp only [zkErrors]
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))) claimOf _ fun ε γ τ hc hγ ↦
    zkBaseTailSpec (codes i) hA.1 hi hA.2.1
      (hlane _ (by simp [zkErrors])) (hlane _ (by simp [zkErrors])) (hlane _ (by simp [zkErrors]))
      ((codes i).eQuery_lt_one (hnum 0 (by simp)).1 (hnum 0 (by simp)).2)
      (by simpa using hcount) (by rw [hA.1]; exact hrow level (by simp) hi) hc ε hγ τ
  | level :: next :: more, i, roots, row, hA, hchain, hlane, hnum, _, hcount, _, claimOf =>
    have hlast : i + 1 ≠ count := by simp at hcount; omega
    Spec.congr (p := zkHead level claimOf fun claim ε γ τ ↦
        zkSwitchTail count roots i level next
          (fun c betas ↦ (PcsProgram.toStock count (roots + 1) (3 * 2 ^ next.fold)
              (Model.whirLevels (i + 1) (next :: more) fun _ ↦ c)).bind fun r ↦
            VerifierProgram.ret (betas :: r)) claim ε γ τ)
      (by
        rw [PcsProgram.whirLevels_codeSwitch, toStock_rounds_eq]
        refine congrArg _ (funext fun claim ↦ funext fun ε ↦ funext fun γ ↦ funext fun τ ↦ ?_)
        rw [toStock_codeSwitch_eq _ _ _ _ _ _ _ _ _ _ _ hlast]
        refine congrArg (fun k ↦ zkSwitchTail count roots i level next k claim ε γ τ)
          (funext fun c ↦ funext fun betas ↦ ?_)
        exact (toStock_bind_ret count (fun r ↦ betas :: r) _ _ _).symm) <|
    zkHeadSpec (codes i) hA.1 hA.2.1 (hlane _ (by simp [zkErrors]))
      (fun j hj ↦ hlane _ (by
      simp only [zkErrors]
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))) claimOf _ fun ε γ τ hc hγ ↦
    Spec.congr (p := zkSwitchTail count roots i (codes i).level (codes (i + 1)).level
        (fun c betas ↦ (PcsProgram.toStock count (roots + 1) (3 * 2 ^ next.fold)
            (Model.whirLevels (i + 1) (next :: more) fun _ ↦ c)).bind fun r ↦
          VerifierProgram.ret (betas :: r)) (claimOf ε) ε γ τ)
      (by rw [hA.1, hA.2.2.1]) <|
    zkSwitchTailSpec (codes i) (codes (i + 1))
      (by rw [hA.1, hA.2.2.1]; exact hchain.1) (by rw [hA.1, hA.2.2.1]; exact hchain.2.1)
      (hlane _ (by simp [zkErrors])) ((hlane _ (by simp [zkErrors])).trans_lt hε1)
      (hlane _ (by simp [zkErrors]))
      ((codes i).eQuery_lt_one (hnum 0 (by simp)).1 (hnum 0 (by simp)).2) count roots hc ε hγ
      τ _ fun c betas ↦
    (zkLevelsSpec count codes Bexc hε1 (next :: more) (i + 1) _ _ hA.2.2
      hchain.2.2
      (fun e he ↦ hlane e (by
        rw [zkErrors]
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))))
      (fun j hj ↦ by
        have := hnum (j + 1) (by simp at hj ⊢; omega)
        rwa [show i + (j + 1) = i + 1 + j by omega] at this)
      (Or.inl (Nat.succ_ne_zero i)) (by simp at hcount ⊢; omega)
      (fun level' hl' _ ↦ by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl'
        rw [hl']) fun _ ↦ c).bind' fun r ↦
    Spec.ret (Post := fun _ _ ↦ False) (betas :: r)

/-! ## The opening -/

/-- **The starting relation of the opening.** The level-0 commitment is the history's only one,
of level 0's height with leaves of `2^k_0` words, and every member of the list of its word whose
commitment values at `(z^(0), z^(1))` are `(y_0, y_1)` has a table whose extension at `z` is not
`y`. -/
def ZkWhirPre (C : ZkCode) (z z0 z1 : Vector E (C.level.fold + C.level.mainVars))
    (value ood0 ood1 : E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  (∃ W, cs[0]? = some (C.level.logDomain, 2 ^ C.level.fold, W) ∧
    ∀ v, (W v).length = 2 ^ C.level.fold) ∧ cs.length = 1 ∧
    ∀ U ∈ tlist C.dom (rowsOf C.level.fold (zkLaneO 0 cs C.n)) C.A C.deg,
      C.oodValues U (z0, z1) = (ood0, ood1) →
        CompPoly.CMlPolynomialEval.evalMle (C.tableOf U) z ≠ value

/-- **Level `0` starts in its doom** from the starting relation of the opening. -/
theorem zkLevelPre_zero (haux : C.level.auxLen = 0)
    {z z0 z1 : Vector E (C.level.fold + C.level.mainVars)} {value ood0 ood1 : E}
    {cs : List (ℕ × ℕ × Word)} (h : ZkWhirPre C z z0 z1 value ood0 ood1 cs) :
    ZkLevelPre C 0 (fun ε ↦ Model.inputClaim C.level
      [(z.toList, value), (z0.toList, ood0), (z1.toList, ood1)] ε) cs := by
  obtain ⟨⟨W, hW, hWl⟩, hlen, hpre⟩ := h
  refine ⟨fun _ ↦ claimOk_laneWeights C _ _, ⟨_, W, hW, fun v ↦ by simp [Model.leafLanes, hWl v]⟩,
    hlen, fun maskSum ↦ ?_⟩
  simp only [↓reduceIte]
  refine (card_le_card fun ε hε ↦ ?_).trans
    (C.card_startEsc_le haux _ z z0 z1 value ood0 ood1 maskSum hpre)
  simp only [mem_filter, mem_univ, true_and] at hε ⊢
  exact fun h ↦ hε ((foldInv_nil C).mpr h)

/-- **The specification of the opening** on the stock program of the bridge: from `ZkWhirPre`,
every verifier message escapes the violation within the largest row of section 8 after its grind,
and the verifier never accepts in doom. -/
abbrev ZkWhirSpec (codes : ℕ → ZkCode) (Bexc : ℕ → ℝ) (shape : Shape) (levels : List Level)
    (z z0 z1 : Vector E ((codes 0).level.fold + (codes 0).level.mainVars)) (value ood0 ood1 : E) :
    Type :=
  Spec (PcsProgram.toStock levels.length 1 shape.lanes
      (Model.whirLevels 0 levels fun ε ↦ Model.inputClaim (codes 0).level
        [(z.toList, value), (z0.toList, ood0), (z1.toList, ood1)] ε))
    (fun h ↦ ZkWhirPre (codes 0) z z0 z1 value ood0 ood1 (commits h)) (fun _ _ ↦ False)
    (zkErrMax codes Bexc levels) 0 0

open Classical in
/-- **The term of the specification of the opening** (`ZkWhirSpec`), at the levels of a shape in
scope. Its hypotheses are the facts of the certificates (`ZkLadderOk`) and the numerical facts
(`ZkNumOk`). -/
noncomputable def zkWhirSpec {codes : ℕ → ZkCode} {Bexc : ℕ → ℝ}
    {shape : Shape}
    (hscope : shape.Valid) (hok : ZkLadderOk codes Bexc 0 (Model.zkLevels shape.n shape.logInvRate))
    (hnum : ZkNumOk codes Bexc (Model.zkLevels shape.n shape.logInvRate))
    (z z0 z1 : Vector E ((codes 0).level.fold + (codes 0).level.mainVars)) (value ood0 ood1 : E) :
    ZkWhirSpec codes Bexc shape (Model.zkLevels shape.n shape.logInvRate) z z0 z1 value ood0 ood1 :=
  (zkLevelsSpec _ codes Bexc hnum.1 _ 0 1 _ hok
    (shapeChain_zkLevels hscope) (fun _ he ↦ le_foldr_max he)
    (fun j hj ↦ by simpa using hnum.2 j hj)
    (Or.inr (by
      obtain ⟨first, next, rest, hl⟩ := exists_zkLevels_cons hscope
      rw [hl]
      simp)) (by simp) (fun _ _ h ↦ absurd rfl h) _).mono
    (fun _ hp ↦ zkLevelPre_zero (codes 0) (by
      obtain ⟨first, next, rest, hl⟩ := exists_zkLevels_cons hscope
      have h1 := hok
      rw [hl] at h1
      rw [h1.1]
      exact (zkLevels_head hscope hl).2) hp)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The specification of the opening** at the deployed codes of a shape in scope. -/
noncomputable def zkWhirSpecOf {shape : Shape} (h : shape.Valid)
    (z z0 z1 : Vector E ((Params.zkCodes shape.n shape.logInvRate 0).level.fold +
      (Params.zkCodes shape.n shape.logInvRate 0).level.mainVars))
    (value ood0 ood1 : E) :
    ZkWhirSpec (Params.zkCodes shape.n shape.logInvRate)
      (Params.zkExc shape.n shape.logInvRate) shape (Model.zkLevels shape.n shape.logInvRate)
      z z0 z1 value ood0 ood1 :=
  zkWhirSpec h (Params.zkLadderOK h) (Params.zkNumOK h) z z0 z1 value ood0 ood1

end

end LeanPcs.Sound
