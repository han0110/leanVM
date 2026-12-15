/-
  LeanPcs.Sound.EndToEnd.Assemble

  The specification of the leanPCS verifier program that reads commitment `0`, composed from the
  commitment and the opening, the doom certificate it gives, and the table that the commitment's
  values pick.
-/

module

public import LeanPcs.Sound.Tails
public import LeanVM.Protocol.Compile.SpecRules.Cert
public import LeanVM.Protocol.EndToEnd.Sound.Frame
public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanVM.Protocol.RunWithHash
import LeanVM.Protocol.EndToEnd.Front.LayoutArith

/-!
# The specification of the leanPCS verifier

The leanPCS verifier (`verifyWith`) preloads the root of level `0` as commitment `0` and
runs `verifyWhir`. `zkVerifierProgram` reads the root as commitment `0` (`readCommitment`), then
runs the stock program of the opening (`PcsProgram.toStock`) and accepts. Its run past the
commitment is the run of the random-oracle theorem from the preloaded root
(`LeanPcs.Sound.final_ineq`).

* A member of the list of a level-0 word has a table over `K` (`ZkCode.exists_table`). Where the
  members with different tables have different values at the two out-of-domain points
  (`ZkCode.OodSep`), `ZkCode.pick` gives the table of a member with the two values of the
  commitment. If the claim is false for that table, the history of the word is in `ZkWhirPre`
  (`zkWhirPre_of_pick`).
* In `zkVerifierSpec` the commitment creates `ZkWhirPre` (leanVM's `commitSpec`), then
  `zkWhirSpecOf` runs. Its certificate `zkVerifierCert` holds every group to `2^-securityBits`
  after its grind (`zkVerifierCert_bound`).
* The pairs of points that do not separate the list are at most `eCommit` of all
  (`card_not_oodSep_le`).
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial Finset
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Semantics LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash CompPoly
open LeanVM.Protocol (Digest256)

@[expose] public section

/-! ## The table that the commitment's values pick -/

namespace ZkCode

variable (C : ZkCode)

/-- **The separation of a level-0 list** at the two out-of-domain points `p`. Members with
different tables have different values (leanVM's `OodSep`). -/
def OodSep (Q : (Fin C.level.fold → Bool) → Fin C.n → E)
    (p : Vector E (C.level.fold + C.level.mainVars) × Vector E (C.level.fold + C.level.mainVars)) :
    Prop :=
  ∀ U ∈ tlist C.dom Q C.A C.deg, ∀ U' ∈ tlist C.dom Q C.A C.deg,
    C.tableOf U ≠ C.tableOf U' → C.oodValues U p ≠ C.oodValues U' p

/-- **A member of the list of commitment `0`** has a table over `K`. -/
theorem exists_table {cs : List (ℕ × ℕ × Word)} {U : (Fin C.level.fold → Bool) → E[X]}
    (hU : U ∈ tlist C.dom (rowsOf C.level.fold (zkLaneO 0 cs C.n)) C.A C.deg) :
    ∃ f : Vector K (2 ^ (C.level.fold + C.level.mainVars)), f.map ofK = C.tableOf U := by
  have hQ : rowsOf C.level.fold (zkLaneO 0 cs C.n) =
      fun u (v : Fin C.n) ↦ ofK ((wordOf cs 0 v).getD (bitsToNat u) 0) := by
    funext u v
    simp only [rowsOf, zkLaneO, Model.leafLanes, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases (wordOf cs 0 v)[bitsToNat u]? <;> simp [show ofK 0 = 0 from ofKHom.map_zero]
  rw [hQ] at hU
  choose c hc using novelCoeff_mem_range_ofK C _ hU
  refine ⟨Vector.ofFn fun j ↦ ∑ u, ∑ k ∈ range (2 ^ C.level.mainVars),
    if Level.messageIndex C.level (bitsToNat u) k = j then c u (C.position k) else 0, ?_⟩
  ext j hj
  simp only [Vector.getElem_map, Vector.getElem_ofFn, tableOf]
  rw [show ∀ a : K, ofK a = ofKHom a from fun _ ↦ rfl, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · exact (hc u _).symm
  · exact map_zero _

open Classical in
/-- **The table that the values `o` pick** from the list of the level-0 word `W` at the points
`p`. It is the table over `K` of a member whose values are `o`, or none. -/
noncomputable def pick (W : Word)
    (p : Vector E (C.level.fold + C.level.mainVars) × Vector E (C.level.fold + C.level.mainVars))
    (o : E × E) : Option (Vector K (2 ^ (C.level.fold + C.level.mainVars))) :=
  if h : ∃ f : Vector K (2 ^ (C.level.fold + C.level.mainVars)), ∃ U ∈ tlist C.dom
      (rowsOf C.level.fold (zkLaneO 0 [(C.level.logDomain, 2 ^ C.level.fold, W)] C.n)) C.A C.deg,
      C.oodValues U p = o ∧ f.map ofK = C.tableOf U then some h.choose else none

end ZkCode

/-- **The starting relation from the picked table.** A well-shaped level-0 word whose list is
separated at the points `p`, and a claim that is false for the table that `o` picks, give
`ZkWhirPre` on the history of the word. With no member whose values are `o`, it holds too. -/
theorem zkWhirPre_of_pick {C : ZkCode} {W : Word} (hW : WellShaped (2 ^ C.level.fold) W)
    {p : Vector E (C.level.fold + C.level.mainVars) × Vector E (C.level.fold + C.level.mainVars)}
    (hsep : C.OodSep (rowsOf C.level.fold
      (zkLaneO 0 [(C.level.logDomain, 2 ^ C.level.fold, W)] C.n)) p)
    {o : E × E} {x : PcsClaim (C.level.fold + C.level.mainVars)}
    (hx : ∀ f, C.pick W p o = some f → ¬ x.Holds f) :
    ZkWhirPre C x.point p.1 p.2 x.value o.1 o.2 [(C.level.logDomain, 2 ^ C.level.fold, W)] := by
  classical
  refine ⟨⟨W, rfl, hW⟩, rfl, fun U hU hans hev ↦ ?_⟩
  obtain ⟨f, hf⟩ := C.exists_table hU
  have hex : ∃ f : Vector K (2 ^ (C.level.fold + C.level.mainVars)), ∃ U ∈ tlist C.dom
      (rowsOf C.level.fold (zkLaneO 0 [(C.level.logDomain, 2 ^ C.level.fold, W)] C.n)) C.A C.deg,
      C.oodValues U p = o ∧ f.map ofK = C.tableOf U := ⟨f, U, hU, hans, hf⟩
  obtain ⟨U', hU', hans', hf'⟩ := hex.choose_spec
  have htab : C.tableOf U = C.tableOf U' := by
    by_contra hne
    exact hsep U hU U' hU' hne (hans.trans hans'.symm)
  refine hx hex.choose (by simp only [ZkCode.pick, hex, ↓reduceDIte]) ?_
  rw [PcsClaim.Holds, ← Vector.toList_map, hf', ← htab, Front.multilinearEval_eq_evalMle]
  exact hev

/-! ## The verifier program -/

/-- **The leanPCS verifier program** at `shape`. It reads the root of level `0` as commitment
`0`, a leaf of `2^k_0` words, runs the stock program of the opening at the claims `(z, y)`,
`(z^(0), y_0)`, `(z^(1), y_1)` and accepts. -/
def zkVerifierProgram (shape : Shape) (level : Level)
    (z z0 z1 : List E) (value ood0 ood1 : E) : VerifierProgram Bool :=
  (readCommitment level.logDomain (2 ^ level.fold) (2 ^ level.fold)).bind fun _ ↦
    (PcsProgram.toStock (Model.zkLevels shape.n shape.logInvRate).length 1 shape.lanes
      (Model.whirLevels 0 (Model.zkLevels shape.n shape.logInvRate) fun ε ↦
        Model.inputClaim level [(z, value), (z0, ood0), (z1, ood1)] ε)).bind fun _ ↦ .ret true

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
  (F : KeccakState → m KeccakState)

/-- The run of a program followed by a result is the program's, the result mapped (leanVM's
`run_bind_ret`). -/
theorem runWithHash_bind_ret {α β : Type} (P : VerifierProgram α) (f : α → β) :
    ∀ s, runWithHash H F (P.bind fun a ↦ .ret (f a)) s =
      Option.map (fun r ↦ (f r.1, r.2)) <$> runWithHash H F P s := by
  induction P with
  | ret a => intro s; simp [VerifierProgram.bind, runWithHash]
  | fail => intro s; simp [VerifierProgram.bind, runWithHash]
  | read k ih => intro s; simp only [VerifierProgram.bind, runWithHash]; split <;> simp [ih]
  | sample k ih => intro s; simp [VerifierProgram.bind, runWithHash, ih]
  | grind bits k ih =>
    intro s; simp only [VerifierProgram.bind, runWithHash]; split
    · simp only [map_bind]; congr 1; funext r; split <;> simp [ih]
    · simp
  | commit height width row k ih =>
    intro s; simp only [VerifierProgram.bind, runWithHash]; split
    · simp [ih]
    · simp
  | query i ps k ih =>
    intro s; simp only [VerifierProgram.bind, runWithHash]; split
    · simp only [map_bind]; congr 1; funext r; split <;> simp [ih]
    · simp

end Run

/-! ## The prover moves -/

section Moves

/-- A commitment of the stock program, then moves. -/
theorem moves_commit {α : Type} {g : ℕ → Prop} {Q G : α → Prop} {k : VerifierProgram α}
    (height width row : ℕ) (hk : Moves g True Q G k) :
    Moves g True Q G (.commit height width row k) :=
  ⟨trivial, hk⟩

/- The programs are large closed terms. `Moves` stays folded, so that elaborating a rule's
conclusion does not unfold the program it is about. -/
attribute [local irreducible] Moves

/-- **The moves of the levels** (leanVM's `moves_whirLevels_le`). Every grind has at most `64`
bits and a challenge after it, where every level queries. -/
theorem moves_whirLevels (count : ℕ) :
    ∀ (index : ℕ) (levels : List Level) (roots row : ℕ) (claimOf : E → Model.Claim),
      index + levels.length = count → (∀ l ∈ levels, l.queries ≠ 0) →
      Moves G64 True (fun _ ↦ True) (fun _ ↦ False)
        (PcsProgram.toStock count roots row (Model.whirLevels index levels claimOf))
  | _, [], _, _, _, _, _ => by rw [Model.whirLevels]; exact Moves.fail
  | index, [level], roots, row, claimOf, hcount, hq => by
    have hq0 : level.queries ≠ 0 := hq level List.mem_cons_self
    rw [PcsProgram.whirLevels_base, PcsProgram.toStock_rounds]
    refine Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (Moves.lift (moves_sumcheck _ _ _)) fun r _ ↦ ?_
    obtain ⟨gammas, value⟩ := r
    dsimp only
    rw [PcsProgram.toStock_baseCase _ _ _ _ _ _ _ (by simpa using hcount)]
    exact Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (Moves.readN _) fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ by decide)
          (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _)) fun _ _ ↦
            Moves.seq' (Moves.lift (moves_sumcheck _ _ _)) fun r _ ↦ by
              obtain ⟨point, claim⟩ := r
              exact Moves.seq' (Moves.require _) fun _ _ ↦
                Moves.seq' (Moves.queryP _ _) fun _ _ ↦
                  Moves.seq' (Moves.require _) fun _ _ ↦ Moves.ret trivial)
          fun _ _ _ ↦ startsSample_sampleQueries hq0 _
  | index, level :: next :: rest, roots, row, claimOf, hcount, hq => by
    have hq0 : level.queries ≠ 0 := hq level List.mem_cons_self
    rw [PcsProgram.whirLevels_codeSwitch, PcsProgram.toStock_rounds]
    refine Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (Moves.lift (moves_sumcheck _ _ _)) fun r _ ↦ ?_
    obtain ⟨gammas, value⟩ := r
    dsimp only
    rw [PcsProgram.toStock_codeSwitch _ _ _ _ _ _ _ _ (by simp at hcount; omega)]
    refine moves_commit _ _ _ ?_
    exact Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦
      Moves.seq' Moves.readE fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ by decide)
          (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _)) fun _ _ ↦
            Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' (Moves.queryP _ _) fun _ _ ↦ by
              rw [toStock_bind_ret]
              exact Moves.bind (moves_whirLevels count (index + 1) (next :: rest) _ _ _
                (by simp at hcount ⊢; omega) fun l hl ↦ hq l (List.mem_cons_of_mem _ hl))
                (fun _ _ ↦ Moves.ret trivial) fun _ _ h ↦ h.elim)
          fun _ _ _ ↦ startsSample_sampleQueries hq0 _

/-- **The moves of the leanPCS verifier program** at a shape in scope. -/
theorem moves_zkVerifierProgram {shape : Shape}
    (h : shape.Valid) (level : Level) (z z0 z1 : List E)
    (value ood0 ood1 : E) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False)
      (zkVerifierProgram shape level z z0 z1 value ood0 ood1) :=
  Moves.bind (Moves.commitP trivial _ _ _) (fun _ _ ↦ Moves.bind
    (moves_whirLevels _ 0 _ _ _ _ (by simp) fun _ hl ↦
      Nat.one_le_iff_ne_zero.mp (queries_pos_of_zkLevels h hl))
    (fun _ _ ↦ Moves.ret trivial) fun _ _ h ↦ h.elim)
    fun _ _ h ↦ h.elim

end Moves

/-! ## The specification and the certificate -/

section Spec

variable {shape : Shape} (h : shape.Valid)

/-- The deployed code of level `0` of a shape. -/
abbrev code0 (shape : Shape) : ZkCode :=
  Params.zkCodes shape.n shape.logInvRate 0

/-- **The specification of the leanPCS verifier program** (leanVM's `leanVmSpec`). From no doom,
the root of level `0` creates `ZkWhirPre` (leanVM's `commitSpec`), then the opening runs
(`zkWhirSpecOf`). The verifier never accepts in doom. -/
noncomputable def zkVerifierSpec
    (z z0 z1 : Vector E ((code0 shape).level.fold + (code0 shape).level.mainVars))
    (value ood0 ood1 : E) :
    Spec (zkVerifierProgram shape (code0 shape).level z.toList z0.toList
        z1.toList value ood0 ood1) (fun _ ↦ False) (fun b _ ↦ b = false)
      (zkErrMax (Params.zkCodes shape.n shape.logInvRate)
        (Params.zkExc shape.n shape.logInvRate) (Model.zkLevels shape.n shape.logInvRate)) 0 0 :=
  (Spec.commitP (Post := fun _ h ↦
      ZkWhirPre (code0 shape) z z0 z1 value ood0 ood1 (commits h))
    _ _ _ (fun _ _ h _ ↦ h.elim) zero_le).bind fun _ ↦
  (zkWhirSpecOf h z z0 z1 value ood0 ood1).bind fun _ ↦
  (Spec.ret (Post := fun b _ ↦ b = false) true).mono (fun _ h ↦ h.elim) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl

/-- **The doom certificate of the leanPCS verifier program.** -/
noncomputable def zkVerifierCert
    (z z0 z1 : Vector E ((code0 shape).level.fold + (code0 shape).level.mainVars))
    (value ood0 ood1 : E) :
    Cert (zkVerifierProgram shape (code0 shape).level z.toList z0.toList
      z1.toList value ood0 ood1) :=
  (zkVerifierSpec h z z0 z1 value ood0 ood1).toCert

/-- **The doom after the root of level `0`** (leanVM's `commitSpec_D`). The history of a
well-shaped word whose list is separated at the points `p` is in doom for a claim that is false
for the table that `o` picks (`zkWhirPre_of_pick`). -/
theorem zkVerifierCert_D {W : Word} (hW : WellShaped (2 ^ (code0 shape).level.fold) W)
    {p : Vector E ((code0 shape).level.fold + (code0 shape).level.mainVars) ×
      Vector E ((code0 shape).level.fold + (code0 shape).level.mainVars)}
    (hsep : (code0 shape).OodSep (rowsOf (code0 shape).level.fold
      (zkLaneO 0 [((code0 shape).level.logDomain, 2 ^ (code0 shape).level.fold, W)]
        (code0 shape).n)) p)
    {o : E × E}
    {x : PcsClaim ((code0 shape).level.fold + (code0 shape).level.mainVars)}
    (hx : ∀ f, (code0 shape).pick W p o = some f → ¬ x.Holds f) :
    (zkVerifierCert h x.point p.1 p.2 x.value o.1 o.2).D
      [Ev.commit (code0 shape).level.logDomain (2 ^ (code0 shape).level.fold) W] := by
  have hpre : ZkWhirPre (code0 shape) x.point p.1 p.2 x.value o.1 o.2
      (commits ([] ++ [Ev.commit (code0 shape).level.logDomain
        (2 ^ (code0 shape).level.fold) W])) := by
    simpa [commits] using zkWhirPre_of_pick hW hsep hx
  have hs := VerifierProgram.retSplit_of_after
    (readCommitment (code0 shape).level.logDomain (2 ^ (code0 shape).level.fold)
      (2 ^ (code0 shape).level.fold))
    [Ev.commit (code0 shape).level.logDomain (2 ^ (code0 shape).level.fold) W] []
    (a := ()) (by simp [readCommitment, VerifierProgram.after])
  rw [List.append_nil] at hs
  unfold zkVerifierCert
  rw [Spec.toCert_D]
  unfold zkVerifierSpec
  rw [Spec.bind_D, Spec.bindD_some hs]
  exact ⟨fun _ ↦ hpre, Spec.start_D _ _ hpre⟩

/-- **The certificate's bound** (leanVM's `leanVmCert_bound`). Every escape bound, discounted by
the proof of work before its group (`2^-min(b, 64)`), is at most `2^-securityBits`. This is the
hypothesis of the random-oracle theorem. -/
theorem zkVerifierCert_bound
    (z z0 z1 : Vector E ((code0 shape).level.fold + (code0 shape).level.mainVars))
    (value ood0 ood1 : E) (hist : List Ev) :
    (2 : ENNReal)⁻¹ ^ min (grindBits hist) 64 *
        (zkVerifierCert h z z0 z1 value ood0 ood1).ε hist ≤
      2⁻¹ ^ securityBits := by
  refine le_trans ?_ (Params.zkErrMax_le h)
  by_cases hr : (zkVerifierProgram shape (code0 shape).level z.toList
      z0.toList z1.toList value ood0 ood1).Reachable hist
  · rw [min_eq_left ((moves_zkVerifierProgram h _ _ _ _ _ _ _).grindBits_le hr)]
    refine Spec.toCert_bound _ (fun hD ↦ ?_) hist
    unfold zkVerifierSpec at hD
    rw [Spec.bind_D, Spec.bindD_none (retSplit_eq_none_of_after rfl fun _ h ↦ by
      cases h)] at hD
    exact hD.elim
  · change (2 : ENNReal)⁻¹ ^ min (grindBits hist) 64 * Spec.certε _ hist ≤ _
    simp only [Spec.certε, hr, false_and, ↓reduceIte, mul_zero, zero_le]

end Spec

/-! ## The commitment row -/

open Classical in
/-- **The commitment row** (ZOOK Lemma 9.1 and 9.4). The pairs of out-of-domain points at which
the list of a level-0 word is not separated are at most `eCommit` of the `|E|^(2 m)`, `m` the
number of variables. -/
theorem card_not_oodSep_le (C : ZkCode) (hm : 1 ≤ C.level.fold + C.level.mainVars)
    (Q : (Fin C.level.fold → Bool) → Fin C.n → E) :
    ((univ.filter fun p ↦ ¬ C.OodSep Q p).card : ENNReal) /
        (Fintype.card E : ENNReal) ^ (2 * (C.level.fold + C.level.mainVars)) ≤ eCommit C := by
  set m := C.level.fold + C.level.mainVars
  have hsub : (univ.filter fun p ↦ ¬ C.OodSep Q p) ⊆ univ.filter fun p ↦
      ∃ U ∈ tlist C.dom Q C.A C.deg, ∃ U' ∈ tlist C.dom Q C.A C.deg,
        C.tableOf U ≠ C.tableOf U' ∧ C.oodValues U p = C.oodValues U' p := fun p hp ↦ by
    simp only [mem_filter, mem_univ, true_and, ZkCode.OodSep, not_forall, not_not,
      exists_prop] at hp ⊢
    exact hp
  have hc := (card_le_card hsub).trans (card_commitOod_le C Q)
  have hq0 : (Fintype.card E : ENNReal) ≠ 0 := by simp
  have hqt : (Fintype.card E : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow : (Fintype.card E : ENNReal) ^ (2 * m) =
      (Fintype.card E : ENNReal) ^ 2 * ((Fintype.card E : ENNReal) ^ (m - 1)) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  calc _ ≤ ((C.listMax.choose 2 * m ^ 2 : ℕ) : ENNReal) *
        ((Fintype.card E : ENNReal) ^ (m - 1)) ^ 2 / (Fintype.card E : ENNReal) ^ (2 * m) :=
        ENNReal.div_le_div_right (by exact_mod_cast hc.trans_eq (by ring)) _
    _ = eCommit C := by
      rw [eCommit, hpow]
      exact ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ (pow_ne_zero _ hq0))
        (ENNReal.pow_ne_top (ENNReal.pow_ne_top hqt))

/-- **The commitment row at a shape in scope.** The pairs of points at which the list of a
level-0 word is not separated are at most `2^26 · 32² / |E|²` of all. -/
theorem card_not_oodSep_le_of_valid {shape : Shape}
    (h : shape.Valid) (hm : 1 ≤ (code0 shape).level.fold +
      (code0 shape).level.mainVars)
    (Q : (Fin (code0 shape).level.fold → Bool) → Fin (code0 shape).n → E) :
    haveI := Classical.decPred fun p ↦ ¬ (code0 shape).OodSep Q p
    ((univ.filter fun p ↦ ¬ (code0 shape).OodSep Q p).card : ENNReal) /
        (Fintype.card E : ENNReal) ^
          (2 * ((code0 shape).level.fold + (code0 shape).level.mainVars)) ≤
      ((2 ^ 26 * maxVariables ^ 2 : ℕ) : ENNReal) / (Fintype.card E : ENNReal) ^ 2 := by
  classical
  convert (card_not_oodSep_le _ hm Q).trans (Params.eCommit_le h)

end

end LeanPcs.Sound
