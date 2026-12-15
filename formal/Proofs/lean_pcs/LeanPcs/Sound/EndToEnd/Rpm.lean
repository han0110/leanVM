/-
  LeanPcs.Sound.EndToEnd.Rpm

  The leanPCS verifier in the random-permutation model: its queries, its duplex discipline, its
  permutation calls, and the quadratic term of the transfer.
-/

module

public import LeanPcs.Sound.EndToEnd.FirstTouch
public import LeanPcs.Sound.EndToEnd.Staged
public import LeanPcs.Sound.EndToEnd.Extractor
public import LeanVM.Protocol.ExperimentBridge
import LeanVM.Protocol.Compile.Cost
import LeanVM.Protocol.Compile.Rom.Prover
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.Rpm.Duplex
import LeanVM.Protocol.Rpm.Cost

namespace LeanPcs.Sound

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanPcs.Params
open LeanVM.Protocol (Digest256)
open Common (PermutationEdges forwardLookup inverseLookup lazyRandomPermutation uniformAvoiding
  lazyRandomPermutationOracles)
open OracleComp OracleSpec
open scoped ENNReal

/-!
# The verifier in the random-permutation model

* **The duplex discipline** (`duplexVm_romVerifier`, leanVM's `duplexVm_verifier`). The
  out-of-domain points and the openings only hash (`hOnly_oodPointsWithHash`,
  `hOnly_pcsOpenWithHash`), the seed's input has zero capacity, and the run of a program permutes
  only an earlier answer (`duplexP_pcsRun`, leanVM's `duplexP_run`).
* **The permutation calls** (`isWeightBound_romVerifier`, leanVM's `isWeightBound_verifier`).
  Every hash input is short (`allQ_romVerifier`): a commitment of the program has at most `2^34`
  words, as its cost bounds its rows (`widthsLE_toStock_of_costs`), and a leaf of an opening has
  the words of its commitment (`allQ_pcsRun`, leanVM's `allQ_run`). So the verifier makes at
  most `(128 + zkQueryBound) 2^30` permutation calls.
* **The edges of the lazy permutation** are a partial bijection that only grows along a run
  (`edges_of_mem_support`), and a forward call that the edges answer changes nothing.
* **The out-of-domain points over a permutation** make one permutation call per coordinate, on
  the label padded in one block (`oodPointsWith_eq`).
* **The quadratic term** (`quadratic_le`). The failure of the log with the two watched offsets,
  `3 N (N + 1) / 2^256`, and the sponge term of the transfer, `P^2 / 2^508`, are together at most
  `5 (Q + 2^14)^2 / 2^256` for `N < Q + 2^14` queries and `P ≤ 2^31 (Q + 2^14)` permutation calls.
-/

@[expose] public section

/-! ## The duplex discipline -/

section Duplex

open LeanVM.RpmVcv

theorem hOnly_climbLevelsWithHash :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes),
      HOnly (climbLevelsWithHash callKeccak256 height nodes bytes)
  | 0, _, _ => trivial
  | height + 1, nodes, bytes => by
    rw [climbLevelsWithHash]
    rcases pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · trivial
    · dsimp only
      refine (hOnly_mapM _ (fun ⟨_, _, _⟩ ↦ (hOnly_queryH _).bind fun _ ↦ trivial) pairs).bind
        fun up ↦ (hOnly_climbLevelsWithHash height up b0).bind fun r ↦ ?_
      split <;> trivial

theorem hOnly_afterLeaves (root : Digest256) (height : ℕ) (ps : List ℕ)
    (leaves : List (ℕ × List K)) (bytes : Bytes) :
    HOnly (PcsProgram.afterLeaves callKeccak256 root height ps leaves bytes) := by
  unfold PcsProgram.afterLeaves
  refine (hOnly_mapM _ (fun ⟨_, _⟩ ↦ (hOnly_queryH _).bind fun _ ↦ trivial) leaves).bind
    fun nodes ↦ (hOnly_climbLevelsWithHash _ _ _).bind fun r ↦ ?_
  split
  · trivial
  · split <;> trivial

/-- An opening only hashes (leanVM's `hOnly_open`). -/
theorem hOnly_pcsOpenWithHash (root : Digest256) (ht w row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    HOnly (PcsProgram.openWithHash callKeccak256 root ht w row complete ps bytes) := by
  unfold PcsProgram.openWithHash
  split
  · trivial
  · exact hOnly_afterLeaves _ _ _ _ _

/-- **The run of a program keeps the discipline**, from a sponge whose state is an earlier answer
(leanVM's `duplexP_run`). -/
theorem duplexP_pcsRun {α : Type} (P : PcsProgram α) :
    ∀ (s : VerifierProgramState) (h : List KeccakState), s.sponge.state ∈ h →
      DuplexP (PcsProgram.runWithHash callKeccak256 callKeccakF1600 P s) h fun _ _ ↦ True := by
  induction P with
  | ret a => intro s h _; trivial
  | fail => intro s h _; trivial
  | read k ih =>
    intro s h hs
    simp only [PcsProgram.runWithHash]
    split
    · exact (duplexP_absorb hs _ _).bind fun sp h' hsp ↦ ih _ _ _ hsp
    · trivial
  | sample k ih =>
    intro s h hs
    simp only [PcsProgram.runWithHash]
    exact (duplexP_squeeze hs).bind fun r h' hr ↦ ih _ _ _ hr
  | grind bits k ih =>
    intro s h hs
    simp only [PcsProgram.runWithHash]
    split
    · refine (duplexP_absorbNonce hs _).bind fun r h' hr ↦ ?_
      split
      · exact ih _ _ hr
      · trivial
    · trivial
  | commit height width row k ih =>
    intro s h hs
    simp only [PcsProgram.runWithHash]
    split
    · refine (duplexP_absorb hs _ _).bind fun sp h' hsp ↦ ?_
      exact (duplexP_absorb hsp _ _).bind fun sp' h'' hsp' ↦ ih _ _ hsp'
    · trivial
  | query i ps complete k ih =>
    intro s h hs
    simp only [PcsProgram.runWithHash]
    split
    · refine ((hOnly_pcsOpenWithHash _ _ _ _ _ _ _).duplexP h).bind fun r h' hh ↦ ?_
      subst hh
      split
      · exact ih _ _ _ hs
      · trivial
    · trivial

theorem hOnly_oodPointsWithHash (shape : Shape) (root : Digest256) :
    HOnly (oodPointsWithHash callKeccak256 shape root) := by
  unfold oodPointsWithHash
  exact (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ trivial) _).bind fun _ ↦
    (hOnly_mapM _ (fun _ ↦ (hOnly_queryH _).bind fun _ ↦ trivial) _).bind fun _ ↦ trivial

/-- **The verifier follows the duplex discipline** (leanVM's `duplexVm_verifier`). The
out-of-domain points only hash, the seed's input has zero capacity, and the run permutes only
earlier answers. -/
theorem duplexVm_romVerifier {logInvRate : ℕ} (z : Statement logInvRate × Proof) :
    DuplexVm (romVerifier z) [] := by
  rw [duplexVm_iff_duplexP, romVerifier]
  refine ((hOnly_oodPointsWithHash _ _).duplexP []).bind fun c h hh ↦ ?_
  subst hh
  refine DuplexP.bind (Q := fun _ _ ↦ True) ?_ fun _ _ _ ↦ trivial
  obtain ⟨next, rest, hl⟩ := zkLevels_eq_cons z.1
  unfold verifyWithHash
  simp only [z.1.2.1, ↓reduceIte, hl]
  refine ((hOnly_oodPointsWithHash _ _).duplexP []).bind fun p h hh ↦ ?_
  subst hh
  refine DuplexP.bind (Q := fun seed h' ↦ seed ∈ h') ?_ fun seed h' hs ↦ ?_
  · simp only [claimSeedWithHash]
    refine ((hOnly_queryH _).duplexP []).bind fun iv h' hh ↦ ?_
    subst hh
    exact (duplexP_queryF_bind _ _ _ _).mpr
      ⟨admissibleVm_seedInput _ _ _, fun y ↦ List.mem_cons_self⟩
  · exact (duplexP_pcsRun _ _ h' hs).bind fun r h'' _ ↦ by split <;> trivial

end Duplex

/-! ## The permutation calls of the verifier -/

section Widths

open LeanVM.Protocol.EndToEnd.Sound (length_flatMap_kBytes)
open LeanVM.Protocol.EndToEnd.Sound LeanVM.RpmVcv

/-- **The stock program of a `PcsProgram` with a cost has commitments of at most `2^34` words**:
its rows are its widths, and a cost bounds a row by `64`. -/
theorem widthsLE_toStock_of_costs {α : Type} (count : ℕ) :
    ∀ (p : PcsProgram α) (roots row : ℕ) {height n : ℕ} {Q : α → Prop},
      VerifierProgram.Costs height (PcsProgram.toStock count roots row p) n Q →
        WidthsLE (2 ^ 34) (PcsProgram.toStock count roots row p)
  | .ret _, _, _, _, _, _, _ => trivial
  | .fail, _, _, _, _, _, _ => trivial
  | .read k, roots, row, _, _, _, hc => fun x ↦
    widthsLE_toStock_of_costs count (k x) roots row (hc.2 x)
  | .sample k, roots, row, _, _, _, hc => fun x ↦
    widthsLE_toStock_of_costs count (k x) roots row (hc.2 x)
  | .grind _ k, roots, row, _, _, _, hc => widthsLE_toStock_of_costs count k roots row hc.2
  | .commit _ _ _ k, _, _, _, _, _, hc =>
    ⟨hc.2.1.trans (by norm_num), widthsLE_toStock_of_costs count k _ _ hc.2.2.2⟩
  | .query i ps complete k, roots, row, _, _, _, hc => fun leaves ↦ by
    have h := hc.2 leaves
    by_cases hlast : i + 1 = count
    · simp only [hlast, ↓reduceIte] at h ⊢
      by_cases hC : PcsProgram.Completes complete row ps leaves
      · simp only [VerifierProgram.require, hC, ↓reduceIte] at h ⊢
        exact widthsLE_toStock_of_costs count (k leaves) roots row h
      · simp only [VerifierProgram.require, hC, ↓reduceIte]
        trivial
    · simp only [hlast, ↓reduceIte] at h ⊢
      exact widthsLE_toStock_of_costs count (k leaves) roots row h

variable {logInvRate : ℕ}

theorem firstFold_le (x : Statement logInvRate) : firstFold x.1.1.n ≤ 32 := by
  have := x.2.1.2.1
  unfold firstFold maxVariables at *
  omega

open Classical in
theorem allQ_bind_of_mem_support {α β : Type} {oa : OracleComp KeccakCalls α}
    {ob : α → OracleComp KeccakCalls β} (h1 : AllQueriesSatisfy oa Short)
    (h2 : ∀ x ∈ support oa, AllQueriesSatisfy (ob x) Short) :
    AllQueriesSatisfy (oa >>= ob) Short := by
  rw [allQueriesSatisfy_iff_isChargeBound] at h1 ⊢
  simpa using h1.bind_support fun x hx ↦ (allQueriesSatisfy_iff_isChargeBound _ _).1 (h2 x hx)

theorem allQ_climbLevelsWithHash :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes),
      AllQueriesSatisfy (climbLevelsWithHash callKeccak256 height nodes bytes) Short
  | 0, _, _ => by rw [climbLevelsWithHash]; exact allQ_pure _
  | height + 1, nodes, bytes => by
    rw [climbLevelsWithHash]
    rcases pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · exact allQ_pure _
    · dsimp only
      refine allQueriesSatisfy_bind (allQ_mapM _ pairs fun _ _ ↦ allQueriesSatisfy_bind
        (allQ_queryH₀ (by simp [digestBytes_length])) fun _ ↦ allQ_pure _) fun up ↦
          allQueriesSatisfy_bind (allQ_climbLevelsWithHash height up b0) fun r ↦ ?_
      split <;> exact allQ_pure _

theorem allQ_afterLeaves (root : Digest256) (height : ℕ) (ps : List ℕ)
    (leaves : List (ℕ × List K)) (bytes : Bytes) (hl : ∀ x ∈ leaves, x.2.length ≤ 2 ^ 34) :
    AllQueriesSatisfy (PcsProgram.afterLeaves callKeccak256 root height ps leaves bytes) Short := by
  unfold PcsProgram.afterLeaves
  refine allQueriesSatisfy_bind (allQ_mapM _ leaves fun x hx ↦ allQueriesSatisfy_bind
    (allQ_queryH₀ ?_) fun _ ↦ allQ_pure _) fun nodes ↦
      allQueriesSatisfy_bind (allQ_climbLevelsWithHash _ _ _) fun r ↦ ?_
  · have := hl x hx
    rw [length_flatMap_kBytes]
    simp only [Nat.reducePow] at this ⊢
    omega
  · split
    · exact allQ_pure _
    · split <;> exact allQ_pure _

/-- **An opening's hash inputs are short**: its leaves have at most `row + e` words. -/
theorem allQ_pcsOpenWithHash (root : Digest256) (ht row : ℕ) (complete : ℕ → List K → List K)
    (ps : List ℕ) (bytes : Bytes) {e : ℕ}
    (hlen : ∀ q (words : List K), (complete q words).length ≤ words.length + e)
    (hw : row + e ≤ 2 ^ 34) :
    AllQueriesSatisfy (PcsProgram.openWithHash callKeccak256 root ht row row complete ps bytes)
      Short := by
  unfold PcsProgram.openWithHash
  split
  · exact allQ_pure _
  · rename_i leaves b hcl
    refine allQ_afterLeaves _ _ _ _ _ fun x hx ↦ ?_
    obtain ⟨words, hwl, hx2⟩ := (PcsProgram.completedLeaves_some hcl).2 x hx
    have := hlen x.1 (List.replicate (row - row) 0 ++ words)
    rw [hx2]
    simp only [List.length_append, List.length_replicate, hwl] at this
    omega

/-- **The run of a program makes only short queries** (leanVM's `allQ_run`), when every
commitment `i` has at most `2^34` words with its `levelExtra`. -/
theorem allQ_pcsRun {α : Type} (count : ℕ) :
    ∀ (P : PcsProgram α) (s : VerifierProgramState) (row : ℕ),
      WidthsLE (2 ^ 34) (PcsProgram.toStock count s.roots.length row P) →
      PcsProgram.Fits count s.roots.length P → PcsProgram.RootsFit row s.roots →
      (∀ i r, s.roots[i]? = some r → r.2.2.1 + PcsProgram.levelExtra count i ≤ 2 ^ 34) →
      AllQueriesSatisfy (PcsProgram.runWithHash callKeccak256 callKeccakF1600 P s) Short
  | .ret _, _, _, _, _, _, _ => allQ_pure _
  | .fail, _, _, _, _, _, _ => allQ_pure _
  | .read k, s, row, hw, hfit, hroots, hr => by
    simp only [PcsProgram.runWithHash]
    split
    · exact allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp ↦
        allQ_pcsRun count (k _) _ row (hw _) (hfit _) hroots hr
    · exact allQ_pure _
  | .sample k, s, row, hw, hfit, hroots, hr => by
    simp only [PcsProgram.runWithHash]
    refine allQueriesSatisfy_bind (allQ_squeeze _) fun r ↦ ?_
    obtain ⟨c, sp⟩ := r
    exact allQ_pcsRun count (k c) _ row (hw c) (hfit c) hroots hr
  | .grind bits k, s, row, hw, hfit, hroots, hr => by
    simp only [PcsProgram.runWithHash]
    split
    · refine allQueriesSatisfy_bind (allQ_absorbNonce _ _) fun r ↦ ?_
      obtain ⟨c, sp'⟩ := r
      split
      · exact allQ_pcsRun count k _ row hw hfit hroots hr
      · exact allQ_pure _
    · exact allQ_pure _
  | .commit ht w row' k, s, row, hw, hfit, hroots, hr => by
    simp only [PcsProgram.runWithHash]
    split
    · rename_i root rest _ _
      obtain ⟨rfl, hfit⟩ := hfit
      refine allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp ↦
        allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp' ↦ ?_
      have hw1 : w + PcsProgram.levelExtra count s.roots.length ≤ 2 ^ 34 := hw.1
      refine allQ_pcsRun count k _ w (by simpa using hw.2) (by simpa using hfit)
        (hroots.append root ht w) fun i r hi ↦ ?_
      rcases lt_or_ge i s.roots.length with h | h
      · rw [List.getElem?_append_left h] at hi
        exact hr i r hi
      · rw [List.getElem?_append_right h, List.getElem?_singleton] at hi
        split_ifs at hi with h0
        obtain rfl := Option.some.inj hi
        rwa [show i = s.roots.length by omega]
    · exact allQ_pure _
  | .query i ps complete k, s, row, hw, hfit, hroots, hr => by
    simp only [PcsProgram.runWithHash]
    split
    · next root ht w row' hroot =>
      obtain rfl : w = row' := hroots.1 _ (List.mem_of_getElem? hroot)
      have hfit1 := hfit.1
      refine allQ_bind_of_mem_support (allQ_pcsOpenWithHash _ _ _ _ _ _
        (fun q words ↦ (PcsProgram.length_complete hfit1 q words).le) (hr i _ hroot))
        fun o ho ↦ ?_
      rcases o with _ | ⟨openings, rest⟩
      · exact allQ_pure _
      · have hw' := hw (openings.map (·.leaf))
        by_cases hlast : i + 1 = count
        · simp only [hlast, ↓reduceIte] at hfit1 hw'
          obtain rfl := hroots.last hroot (hlast.trans hfit1.1)
          simp only [VerifierProgram.require, completes_of_mem_support hfit1.2 ho,
            ↓reduceIte] at hw'
          exact allQ_pcsRun count _ _ _ hw' (hfit.2 _) hroots hr
        · simp only [hlast, ↓reduceIte] at hw'
          exact allQ_pcsRun count _ _ _ hw' (hfit.2 _) hroots hr
    · exact allQ_pure _

theorem allQ_oodPointsWithHash (shape : Shape) (root : Digest256) :
    AllQueriesSatisfy (oodPointsWithHash callKeccak256 shape root) Short := by
  have hlab : ∀ k j : ℕ, (oodLabel shape root k j).length ≤ 2 ^ 37 := fun k j ↦ by
    rw [length_oodLabel]
    unfold oodLabelLength
    simp only [Nat.reducePow]
    omega
  unfold oodPointsWithHash
  exact allQueriesSatisfy_bind (allQ_mapM _ _ fun j _ ↦ allQueriesSatisfy_bind
    (allQ_queryH₀ (hlab 0 j)) fun _ ↦ allQ_pure _) fun _ ↦ allQueriesSatisfy_bind
      (allQ_mapM _ _ fun j _ ↦ allQueriesSatisfy_bind (allQ_queryH₀ (hlab 1 j)) fun _ ↦
        allQ_pure _) fun _ ↦ allQ_pure _

/-- **Every query of the verifier is short.** -/
theorem allQ_romVerifier (z : Statement logInvRate × Proof) :
    AllQueriesSatisfy (romVerifier z) Short := by
  obtain ⟨next, rest, hl⟩ := zkLevels_eq_cons z.1
  have hn := z.1.2.1.2.1
  have hb : (claimBytes z.1.1.1 z.1.1.2.1 z.1.1.2.2).length ≤ 2 ^ 37 := by
    simp only [claimBytes, Commitment.bytes, List.length_append,
      digestBytes_length, length_elementBytes, length_flatMap_elementBytes,
      Vector.length_toList, List.length_cons, List.length_nil, Nat.reducePow]
    unfold maxVariables at hn
    omega
  have hr0 : z.1.1.1.lanes +
      PcsProgram.levelExtra (Model.zkLevels z.1.1.1.n z.1.1.1.logInvRate).length 0 ≤ 2 ^ 34 := by
    have h := Nat.pow_le_pow_right two_pos (firstFold_le z.1)
    unfold PcsProgram.levelExtra Shape.lanes
    simp only [Nat.reducePow] at h ⊢
    split_ifs <;> omega
  unfold romVerifier
  refine allQueriesSatisfy_bind (allQ_oodPointsWithHash _ _) fun _ ↦
    allQueriesSatisfy_bind ?_ fun _ ↦ allQ_pure _
  unfold verifyWithHash
  simp only [z.1.2.1, ↓reduceIte, hl]
  refine allQueriesSatisfy_bind (allQ_oodPointsWithHash _ _) fun p ↦
    allQueriesSatisfy_bind (allQueriesSatisfy_bind (allQ_queryH₀ hb) fun _ ↦ allQ_queryF _)
      fun seed ↦ allQueriesSatisfy_bind (allQ_pcsRun _ _ _ _
        (widthsLE_toStock_of_costs _ _ _ _ (costs_stockClaimProgram z.1 hl p))
        (PcsProgram.fits_verifyWhir _ _ _ _) ⟨by simp, by simp⟩ fun i r hi ↦ ?_) fun o ↦ ?_
  · cases i with
    | zero => obtain rfl := Option.some.inj hi; exact hr0
    | succ i => simp at hi
  · split <;> exact allQ_pure _

/-- **The verifier makes at most `(128 + zkQueryBound) 2^30` permutation calls** (leanVM's
`isWeightBound_verifier`). -/
theorem isWeightBound_romVerifier (z : Statement logInvRate × Proof) :
    Common.QueryCostAtMost (romVerifier z) hashBlocks ((128 + zkQueryBound) * 2 ^ 30) :=
  isWeightBound_of_isTotalQueryBound hashBlocks (2 ^ 30) (isTotalQueryBound_romVerifier z)
    ((allQ_romVerifier z).mono fun _ h ↦ hashBlocks_le_of_short h)

end Widths

/-! ## The edges of the lazy permutation -/

/-- The edges are a partial bijection. -/
def EdgesBij (E : PermutationEdges KeccakState) : Prop :=
  (E.map Prod.fst).Nodup ∧ (E.map Prod.snd).Nodup

theorem not_mem_of_mem_support_uniformAvoiding {l : List KeccakState} {y : KeccakState}
    (hy : y ∈ support (uniformAvoiding l)) (h : ∃ y, y ∉ l) : y ∉ l := by
  rw [uniformAvoiding, dite_eq_left_of_eq_true (eq_true h), support_map] at hy
  obtain ⟨y', -, rfl⟩ := hy
  exact y'.2

/-- A partial bijection whose domain misses a point misses a point of its range. -/
theorem exists_not_mem_of_edgesBij {E : PermutationEdges KeccakState} (hE : EdgesBij E)
    {x : KeccakState} (hx : x ∉ E.map Prod.fst ∨ x ∉ E.map Prod.snd) :
    (∃ y, y ∉ E.map Prod.fst) ∧ ∃ y, y ∉ E.map Prod.snd := by
  have hcard : ∀ l : List KeccakState, l.Nodup → l.length = E.length → x ∉ l →
      ∀ l' : List KeccakState, l'.length = E.length → ∃ y, y ∉ l' := by
    intro l hl hlen hxl l' hlen'
    by_contra h
    push Not at h
    have h1 : (Finset.univ : Finset KeccakState).card ≤ l'.length :=
      (Finset.card_le_card fun y _ ↦ List.mem_toFinset.2 (h y)).trans (List.toFinset_card_le _)
    rw [Finset.card_univ] at h1
    have h2 := Finset.card_le_univ (x :: l).toFinset
    rw [List.toFinset_card_of_nodup (List.nodup_cons.2 ⟨hxl, hl⟩), List.length_cons] at h2
    omega
  rcases hx with hx | hx
  · exact ⟨⟨x, hx⟩, hcard _ hE.1 (by simp) hx _ (by simp)⟩
  · exact ⟨hcard _ hE.2 (by simp) hx _ (by simp), ⟨x, hx⟩⟩

theorem forwardLookup_of_mem {E : PermutationEdges KeccakState} (hE : (E.map Prod.fst).Nodup)
    {x y : KeccakState} (h : (x, y) ∈ E) : forwardLookup E x = some y := by
  induction E with
  | nil => cases h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_cons, List.nodup_cons] at hE
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [forwardLookup]
    · have hax : a ≠ x := by
        rintro rfl
        exact hE.1 (List.mem_map.2 ⟨(a, y), h, rfl⟩)
      simp only [forwardLookup, hax, ↓reduceIte]
      exact ih hE.2 h

/-- **A step of the lazy permutation** keeps a partial bijection and its edges, and records the
answer of a forward query. -/
theorem lazyRandomPermutation_step {q : Common.PermutationQuery KeccakState}
    {E : PermutationEdges KeccakState} (hE : EdgesBij E)
    {z : KeccakState × PermutationEdges KeccakState}
    (hz : z ∈ support ((lazyRandomPermutation q).run E)) :
    EdgesBij z.2 ∧ E <:+ z.2 ∧ ∀ x, q = .forward x → (x, z.1) ∈ z.2 := by
  rcases q with x | y
  · simp only [lazyRandomPermutation, StateT.run_mk] at hz
    rcases hl : forwardLookup E x with _ | y
    · rw [hl, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hx : x ∉ E.map Prod.fst := Common.fwdLookup_eq_none_iff.mp hl
      have hy' := not_mem_of_mem_support_uniformAvoiding hy
        (exists_not_mem_of_edgesBij hE (.inl hx)).2
      refine ⟨⟨?_, ?_⟩, List.suffix_cons _ _, fun x' hx' ↦ ?_⟩
      · rw [List.map_cons]; exact List.nodup_cons.2 ⟨hx, hE.1⟩
      · rw [List.map_cons]; exact List.nodup_cons.2 ⟨hy', hE.2⟩
      · cases hx'
        exact List.mem_cons_self
    · rw [hl, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨hE, List.suffix_refl _, fun x' hx' ↦ ?_⟩
      cases hx'
      exact Common.mem_of_fwdLookup_eq_some hl
  · simp only [lazyRandomPermutation, StateT.run_mk] at hz
    rcases hl : inverseLookup E y with _ | x
    · rw [hl, support_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hy : y ∉ E.map Prod.snd := Common.invLookup_eq_none_iff.mp hl
      have hx' := not_mem_of_mem_support_uniformAvoiding hx
        (exists_not_mem_of_edgesBij hE (.inr hy)).1
      refine ⟨⟨?_, ?_⟩, List.suffix_cons _ _, fun x' hx' ↦ by cases hx'⟩
      · rw [List.map_cons]; exact List.nodup_cons.2 ⟨hx', hE.1⟩
      · rw [List.map_cons]; exact List.nodup_cons.2 ⟨hy, hE.2⟩
    · rw [hl, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hE, List.suffix_refl _, fun x' hx' ↦ by cases hx'⟩

/-- **The edges only grow** along a run against the lazy permutation, and stay a partial
bijection. -/
theorem edges_of_mem_support {α : Type} (X : OracleComp Common.RandomPermutationOracles α) :
    ∀ {E : PermutationEdges KeccakState}, EdgesBij E →
      ∀ z ∈ support ((simulateQ lazyRandomPermutationOracles X).run E),
        EdgesBij z.2 ∧ E <:+ z.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro E hE z hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hE, List.suffix_refl _⟩
  | query_bind t k ih =>
    intro E hE z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hw' : EdgesBij w.2 ∧ E <:+ w.2 := by
      rcases t with n | q
      · simp only [lazyRandomPermutationOracles, liftM, monadLift, MonadLift.monadLift,
          StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hw
        obtain ⟨u, -, rfl⟩ := hw
        exact ⟨hE, List.suffix_refl _⟩
      · obtain ⟨h1, h2, -⟩ := lazyRandomPermutation_step hE hw
        exact ⟨h1, h2⟩
    obtain ⟨h1, h2⟩ := ih w.1 hw'.1 z hz
    exact ⟨h1, hw'.2.trans h2⟩

/-- **The edges only grow** along a run with the queries recorded, which only grow too. -/
theorem logged_of_mem_support {α : Type} (X : OracleComp Common.RandomPermutationOracles α) :
    ∀ {s : PermutationEdges KeccakState × PermutationTranscript}, EdgesBij s.1 →
      ∀ z ∈ support ((simulateQ loggedRandomPermutationOracles X).run s),
        EdgesBij z.2.1 ∧ s.1 <:+ z.2.1 ∧ s.2 <+: z.2.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro s hE z hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hE, List.suffix_refl _, List.prefix_refl _⟩
  | query_bind t k ih =>
    intro s hE z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hw' : EdgesBij w.2.1 ∧ s.1 <:+ w.2.1 ∧ s.2 <+: w.2.2 := by
      rcases t with n | q
      · simp only [loggedRandomPermutationOracles, liftM, monadLift, MonadLift.monadLift,
          StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hw
        obtain ⟨u, -, rfl⟩ := hw
        exact ⟨hE, List.suffix_refl _, List.prefix_refl _⟩
      · simp only [loggedRandomPermutationOracles, StateT.run_mk, support_map] at hw
        obtain ⟨r, hr, rfl⟩ := hw
        obtain ⟨h1, h2, -⟩ := lazyRandomPermutation_step hE hr
        exact ⟨h1, h2, List.prefix_append _ _⟩
    obtain ⟨h1, h2, h3⟩ := ih w.1 hw'.1 z hz
    exact ⟨h1, hw'.2.1.trans h2, hw'.2.2.trans h3⟩

/-! ## The out-of-domain points over a permutation -/

/-- **The permutation input of an out-of-domain coordinate**, its label padded in one block. -/
def oodState (shape : Shape) (root : Digest256) (k j : ℕ) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then
    Keccak.lane (Vector.replicate 25 0) i ^^^
      littleEndianLane (padBlock (oodLabel shape root k j)) i
  else Keccak.lane (Vector.replicate 25 0) i

/-- The out-of-domain coordinate of a permutation output. -/
def oodOfState (y : KeccakState) : E :=
  oodElement #v[Keccak.lane y 0, Keccak.lane y 1, Keccak.lane y 2, Keccak.lane y 3]

/-- **The out-of-domain points make one permutation call per coordinate.** -/
theorem oodPointsWith_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (shape : Shape) (root : Digest256) :
    oodPointsWith π shape root = (do
      let ys0 ← ((List.range shape.n).map (oodState shape root 0)).mapM π
      let ys1 ← ((List.range shape.n).map (oodState shape root 1)).mapM π
      pure (ys0.map oodOfState, ys1.map oodOfState)) := by
  have hk : ∀ k j : ℕ, (keccak256With π ("leanPCS-ood".toUTF8.toList ++
      [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [k.toUInt8, j.toUInt8]) >>=
        fun digest ↦ pure (elementOfBytes ((digestBytes digest).drop (32 - 24)))) =
      oodOfState <$> π (oodState shape root k j) := fun k j ↦ by
    have h0 : (oodLabel shape root k j).length / rate = 0 := by
      rw [length_oodLabel]
      exact Nat.div_eq_of_lt (by unfold oodLabelLength rate; omega)
    change keccak256With π (oodLabel shape root k j) >>= _ = _
    rw [keccak256With, h0]
    simp [absorbWith, absorbBlockWith, oodState, map_eq_bind_pure_comp]
    rfl
  have hm : ∀ (k : ℕ) (l : List ℕ),
      l.mapM (fun j ↦ oodOfState <$> π (oodState shape root k j)) =
      List.map oodOfState <$> (l.map (oodState shape root k)).mapM π := fun k l ↦ by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.mapM_cons, List.map_cons, ih, bind_map_left, map_bind, map_pure]
  simp only [oodPointsWith, hk]
  rw [hm, hm]
  simp only [bind_map_left, bind_pure_comp, Functor.map_map]

/-- The answer of the edges at a forward query, `default` if they give none. -/
def edgeAnswer (E : PermutationEdges KeccakState) (x : KeccakState) : KeccakState :=
  (forwardLookup E x).getD default

/-- **Forward calls that the edges answer** change nothing. -/
theorem run_mapM_lazyPermutationForward {E : PermutationEdges KeccakState}
    (φ : KeccakState → KeccakState) :
    ∀ xs : List KeccakState, (∀ x ∈ xs, forwardLookup E x = some (φ x)) →
      (xs.mapM lazyPermutationForward).run E = pure (xs.map φ, E)
  | [], _ => rfl
  | x :: xs, h => by
    have hx : (lazyPermutationForward x).run E = pure (φ x, E) := by
      simp [lazyPermutationForward, lazyRandomPermutation, h x List.mem_cons_self]
    simp only [List.mapM_cons, StateT.run_bind, hx, pure_bind,
      run_mapM_lazyPermutationForward φ xs fun y hy ↦ h y (List.mem_cons_of_mem _ hy),
      StateT.run_pure, List.map_cons]

/-- **Forward calls with their queries recorded.** The answers are the final edges' and the calls
are appended to the transcript. -/
theorem logged_mapM_queryPermutation :
    ∀ (xs : List KeccakState) {s : PermutationEdges KeccakState × PermutationTranscript},
      EdgesBij s.1 → ∀ z ∈ support ((simulateQ loggedRandomPermutationOracles
        (xs.mapM Common.queryPermutation)).run s),
        z.1 = xs.map (edgeAnswer z.2.1) ∧
          z.2.2 = s.2 ++ xs.map (fun x ↦ (.forward x, edgeAnswer z.2.1 x)) ∧
          ∀ x ∈ xs, forwardLookup z.2.1 x = some (edgeAnswer z.2.1 x)
  | [], s, _, z, hz => by
    simp only [List.mapM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp
  | x :: xs, s, hE, z, hz => by
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, u, hu, rfl⟩ := hz
    simp only [Common.queryPermutation, simulateQ_spec_query, loggedRandomPermutationOracles,
      StateT.run_mk, support_map] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    obtain ⟨hE', -, hxr⟩ := lazyRandomPermutation_step hE hr
    obtain ⟨h1, h2, h3⟩ := logged_mapM_queryPermutation xs hE' u hu
    obtain ⟨hEu, hsu, -⟩ := logged_of_mem_support _ hE' u hu
    have hx : forwardLookup u.2.1 x = some r.1 :=
      forwardLookup_of_mem hEu.1 (hsu.subset (hxr x rfl))
    have hxa : edgeAnswer u.2.1 x = r.1 := by simp [edgeAnswer, hx]
    refine ⟨by simp [h1, hxa], by simp [h2, hxa], fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hxa]; exact hx
    · exact h3 y hy

/-- **The replay of recorded forward calls** gives their answers and consumes them. -/
theorem run_mapM_replayCalls (φ : KeccakState → KeccakState)
    (rest : List (Rpm.PermutationQuery × KeccakState)) :
    ∀ xs : List KeccakState, StateT.run (xs.mapM replayCalls)
      (xs.map (fun x ↦ (Rpm.PermutationQuery.forward x, φ x)) ++ rest) = some (xs.map φ, rest)
  | [] => rfl
  | x :: xs => by
    simp [List.mapM_cons, replayCalls, run_mapM_replayCalls φ rest xs]


/-! ## The quadratic term -/

section Quadratic

variable {logInvRate : ℕ}

/-- **The quadratic term.** For at most `N < Q + 2^14` queries in the random-oracle model and at
most `P ≤ 2^31 (Q + 2^14)` permutation calls in the transfer, the failure of the log with the two
watched offsets and the sponge term of the transfer are at most `5 (Q + 2^14)^2 / 2^256`. -/
theorem quadratic_le (Q N P : ℕ) (hN : N + 1 ≤ Q + 2 ^ 14) (hP : P ≤ 2 ^ 31 * (Q + 2 ^ 14)) :
    failBound (leanPcsSeedsOod (logInvRate := logInvRate)) N + rpmError P ≤
      5 * ((Q : ℝ≥0∞) + 2 ^ 14) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hn : 2 ^ 251 * (6 * (N * (N + 1))) + P ^ 2 ≤ 2 ^ 252 * (5 * (Q + 2 ^ 14) ^ 2) := by
    have h1 : N * (N + 1) ≤ (Q + 2 ^ 14) ^ 2 := by nlinarith
    have h2 : P ^ 2 ≤ 2 ^ 62 * (Q + 2 ^ 14) ^ 2 := by
      calc P ^ 2 ≤ (2 ^ 31 * (Q + 2 ^ 14)) ^ 2 := Nat.pow_le_pow_left hP 2
        _ = 2 ^ 62 * (Q + 2 ^ 14) ^ 2 := by ring
    nlinarith
  have h2 : (2 : ℝ≥0∞) ^ 251 ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ 252 ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : (2 : ℝ≥0∞) ^ 251 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have ht' : (2 : ℝ≥0∞) ^ 252 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hf : failBound (leanPcsSeedsOod (logInvRate := logInvRate)) N =
      ((2 ^ 251 * (6 * (N * (N + 1))) : ℕ) : ℝ≥0∞) / 2 ^ 508 := by
    rw [show (2 : ℝ≥0∞) ^ 508 = 2 ^ 251 * 2 ^ 257 by rw [← pow_add], Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ h2 ht]
    rfl
  have hr : rpmError P = ((P ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 508 := by
    rw [rpmError, Nat.cast_pow]
  have he : ((2 ^ 252 * (5 * (Q + 2 ^ 14) ^ 2) : ℕ) : ℝ≥0∞) / 2 ^ 508 =
      5 * ((Q : ℝ≥0∞) + 2 ^ 14) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
    rw [show (2 : ℝ≥0∞) ^ 508 = 2 ^ 252 * 2 ^ 256 by rw [← pow_add], Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ h2' ht', div_eq_mul_inv, ENNReal.inv_pow]
    push_cast
    ring
  rw [hf, hr, ENNReal.div_add_div_same, ← he, ← Nat.cast_add]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hn) _

end Quadratic

end

end LeanPcs.Sound
