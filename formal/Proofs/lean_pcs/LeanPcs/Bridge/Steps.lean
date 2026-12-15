/-
  LeanPcs.Bridge.Steps

  The stock programs of the steps of the leanPCS opening, and the completions of the opening fit.
-/

module

public import LeanPcs.Bridge.Program
public import LeanPcs.Model.Verifier

/-!
# The stock programs of the steps

`toStock` of each step of `whirLevels`, as a stock program: the stock moves of the step, with the
commitment of the last level declared as wide as its completed leaf and an equality check after
each of its openings.

* `Plain`: a stock program with no commitment and no opening, and `toStock_lift_bind`: such a
  program lifted, then more, is the program, then the stock program of the rest.
* `toStock_rounds`, `toStock_codeSwitch`, `toStock_baseCase`: the stock program of each step, then
  more.
* `whirLevels_base`, `whirLevels_codeSwitch`: the first step of `whirLevels`.
* `stockClaimProgram` is the stock program of an opening, and `fits_verifyWhir` states that
  `verifyWhir` fits `toStock`.
-/

namespace LeanPcs.PcsProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

variable {α β γ : Type}

/-! ## The monad -/

@[simp] theorem pure_eq (a : α) : (pure a : PcsProgram α) = .ret a := rfl

@[simp] theorem bind_eq (p : PcsProgram α) (f : α → PcsProgram β) : p >>= f = p.bind f := rfl

@[simp] theorem ret_bind (a : α) (f : α → PcsProgram β) : (PcsProgram.ret a).bind f = f a := rfl

theorem bind_assoc (p : PcsProgram α) (f : α → PcsProgram β) (g : β → PcsProgram γ) :
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [PcsProgram.bind, ih]
  | sample k ih => simp only [PcsProgram.bind, ih]
  | grind b k ih => simp only [PcsProgram.bind, ih]
  | commit h w r k ih => simp only [PcsProgram.bind, ih]
  | query i ps c k ih => simp only [PcsProgram.bind, ih]

@[simp] theorem lift_eq (p : VerifierProgram α) : (monadLift p : PcsProgram α) = lift p := rfl

/-! ## Programs with no commitment and no opening -/

/-- The stock program has no commitment and no opening. -/
def Plain : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, Plain (k x)
  | .sample k => ∀ x, Plain (k x)
  | .grind _ k => Plain k
  | .commit _ _ _ _ => False
  | .query _ _ _ => False

theorem plain_bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : Plain p)
    (hf : ∀ a, Plain (f a)) : Plain (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit h w r k ih => exact hp.elim
  | query i ps k ih => exact hp.elim

@[simp] theorem plain_ret (a : α) : Plain (VerifierProgram.ret a) := trivial

@[simp] theorem plain_readScalar : Plain VerifierProgram.readScalar := fun _ ↦ trivial

@[simp] theorem plain_sampleChallenge : Plain VerifierProgram.sampleChallenge := fun _ ↦ trivial

@[simp] theorem plain_readScalars : ∀ n, Plain (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => plain_bind plain_readScalar fun _ ↦
    plain_bind (plain_readScalars n) fun _ ↦ trivial

@[simp] theorem plain_sampleChallenges : ∀ n, Plain (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => plain_bind plain_sampleChallenge fun _ ↦
    plain_bind (plain_sampleChallenges n) fun _ ↦ trivial

@[simp] theorem plain_grindProofOfWork (bits : Nat) :
    Plain (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split
  · trivial
  · exact trivial

@[simp] theorem plain_require (c : Prop) [Decidable c] : Plain (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> trivial

@[simp] theorem plain_sumcheckRoundPoly (count : Nat) (claim : E) (equality : Option E) :
    Plain (sumcheckRoundPoly count claim equality) := by
  cases equality with
  | none => exact plain_bind plain_readScalar fun _ ↦
      plain_bind (plain_readScalars _) fun _ ↦ trivial
  | some _ => exact plain_bind (plain_readScalars _) fun _ ↦ trivial

@[simp] theorem plain_sumcheck (count : Nat) :
    ∀ (claim : E) (equalities : List (Option E)), Plain (sumcheck claim count equalities)
  | _, [] => trivial
  | _, _ :: _ => plain_bind (plain_sumcheckRoundPoly _ _ _) fun _ ↦
    plain_bind plain_sampleChallenge fun _ ↦ plain_bind (plain_sumcheck count _ _) fun _ ↦ trivial

@[simp] theorem plain_sampleQueriesAux (depth : Nat) :
    ∀ fuel remaining, Plain (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · trivial
    · exact plain_bind plain_sampleChallenge fun _ ↦
        plain_bind (plain_sampleQueriesAux depth fuel _) fun _ ↦ trivial

@[simp] theorem plain_sampleQueries (depth count : Nat) : Plain (sampleQueries depth count) :=
  plain_sampleQueriesAux depth count count

/-- **A plain stock program lifted, then more**: the program, then the stock program of the
rest. -/
theorem toStock_lift_bind (count roots row : Nat)
    (f : α → PcsProgram β) : ∀ (p : VerifierProgram α), Plain p →
      toStock count roots row ((lift p).bind f) = p.bind fun a ↦ toStock count roots row (f a)
  | .ret _, _ => rfl
  | .fail, _ => rfl
  | .read k, h => by
    simp only [lift, PcsProgram.bind, toStock, VerifierProgram.bind]
    exact congrArg _ (funext fun x ↦ toStock_lift_bind count roots row f (k x) (h x))
  | .sample k, h => by
    simp only [lift, PcsProgram.bind, toStock, VerifierProgram.bind]
    exact congrArg _ (funext fun x ↦ toStock_lift_bind count roots row f (k x) (h x))
  | .grind _ k, h => by
    simp only [lift, PcsProgram.bind, toStock, VerifierProgram.bind]
    exact congrArg _ (toStock_lift_bind count roots row f k h)
  | .commit _ _ _ _, h => h.elim
  | .query _ _ _, h => h.elim

/-! ## The steps -/

/-- **The stock program of the rounds** of a level, then more. -/
theorem toStock_rounds (count roots row : Nat) (level : Level)
    (claimOf : E → Model.Claim) (f : Model.Folded → PcsProgram β) :
    toStock count roots row ((Model.rounds level claimOf).bind f) =
      (do
        let maskSum ← VerifierProgram.readScalar
        let epsilon ← VerifierProgram.sampleChallenge
        let claim := claimOf epsilon
        let (gammas, value) ← sumcheck (maskSum + epsilon * claim.value) 3
          (List.replicate level.fold none)
        toStock count roots row (f ⟨gammas, value, Model.foldedWeight level claim epsilon gammas⟩) :
        VerifierProgram β) := by
  simp only [Model.rounds, bind_eq, pure_eq, lift_eq, bind_assoc]
  rw [toStock_lift_bind _ _ _ _ _ plain_readScalar]
  refine congrArg _ (funext fun maskSum ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ plain_sampleChallenge]
  refine congrArg _ (funext fun epsilon ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ (plain_sumcheck _ _ _)]
  refine congrArg _ (funext fun x ↦ ?_)
  rcases x with ⟨gammas, value⟩
  rfl

/-- **The stock program of a code switch** before the last level, then more: the commitment of
the next level with `levelExtra` words more, and the stock opening. -/
theorem toStock_codeSwitch (count roots row index : Nat) (level next : Level)
    (folded : Model.Folded) (f : Model.Claim × List E → PcsProgram β) (h : index + 1 ≠ count) :
    toStock count roots row ((Model.codeSwitch index level next folded).bind f) =
      .commit next.logDomain (3 * 2 ^ next.fold + levelExtra count roots)
        (3 * 2 ^ next.fold + levelExtra count roots) (do
          let z ← VerifierProgram.sampleChallenges level.logLaneLen
          let betas ← VerifierProgram.sampleChallenges level.padLen
          let oodValue ← VerifierProgram.readScalar
          VerifierProgram.grindProofOfWork Whir.queryGrindingBits
          let queries ← sampleQueries level.logDomain level.queries
          let lam ← VerifierProgram.sampleChallenge
          let leaves ← VerifierProgram.queryOpenings index queries
          let folds := leaves.map fun leaf ↦
            dot (eqKernel folded.gammas) (Model.leafLanes index leaf)
          let value := folded.value + lam * oodValue +
            dot (powersFrom (lam * lam) lam queries.length) folds
          let message := Model.messageWeight level folded.weight z betas lam queries
          toStock count (roots + 1) (3 * 2 ^ next.fold)
            (f (⟨value, Model.laneWeights next message⟩, betas))) := by
  simp only [Model.codeSwitch, bind_eq, pure_eq, lift_eq, bind_assoc]
  simp only [VerifierProgram.readCommitment, lift, PcsProgram.bind, toStock]
  refine congrArg _ ?_
  rw [toStock_lift_bind _ _ _ _ _ (plain_sampleChallenges _)]
  refine congrArg _ (funext fun z ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ (plain_sampleChallenges _)]
  refine congrArg _ (funext fun betas ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ plain_readScalar]
  refine congrArg _ (funext fun oodValue ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ (plain_grindProofOfWork _)]
  refine congrArg _ (funext fun _ ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ (plain_sampleQueries _ _)]
  refine congrArg _ (funext fun queries ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ plain_sampleChallenge]
  refine congrArg _ (funext fun lam ↦ ?_)
  simp only [VerifierProgram.queryOpenings, lift, PcsProgram.bind, toStock, h, ↓reduceIte]
  rfl

/-- **The stock program of the base case**, then more: the equality check of `g(x)` in each
opened leaf of the last level after the opening. -/
theorem toStock_baseCase (count roots row index : Nat) (level : Level) (folded : Model.Folded)
    (f : Unit → PcsProgram β) (h : index + 1 = count) :
    toStock count roots row ((Model.baseCase index level folded).bind f) =
      (do
        let muStar ← VerifierProgram.readScalar
        let gammaStar ← VerifierProgram.sampleChallenge
        let answer ← VerifierProgram.readScalars level.laneLen
        VerifierProgram.grindProofOfWork Whir.queryGrindingBits
        let queries ← sampleQueries level.logDomain level.queries
        let main := 2 ^ level.mainVars
        let (r, claim) ← sumcheck
          (muStar + gammaStar * folded.value + dot (folded.weight.drop main) (answer.drop main)) 3
          (List.replicate level.mainVars none)
        VerifierProgram.require
          (multilinearEval (folded.weight.take main) r * multilinearEval (answer.take main) r =
            claim)
        let mask := fun v row ↦
          Model.lanePoly level answer (Model.whatAt level v) +
            gammaStar * dot (eqKernel folded.gammas) (extRow row)
        let leaves ← VerifierProgram.queryOpenings index queries
        VerifierProgram.require (Completes
          (fun v row ↦ row ++ [(mask v row).c0, (mask v row).c1, (mask v row).c2]) row queries
          leaves)
        toStock count roots row (f ()) : VerifierProgram β) := by
  simp only [Model.baseCase, bind_eq, pure_eq, lift_eq, bind_assoc]
  rw [toStock_lift_bind _ _ _ _ _ plain_readScalar]
  refine congrArg _ (funext fun muStar ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ plain_sampleChallenge]
  refine congrArg _ (funext fun gammaStar ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ (plain_readScalars _)]
  refine congrArg _ (funext fun answer ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ (plain_grindProofOfWork _)]
  refine congrArg _ (funext fun _ ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ (plain_sampleQueries _ _)]
  refine congrArg _ (funext fun queries ↦ ?_)
  rw [toStock_lift_bind _ _ _ _ _ (plain_sumcheck _ _ _)]
  refine congrArg _ (funext fun x ↦ ?_)
  rcases x with ⟨r, claim⟩
  rw [toStock_lift_bind _ _ _ _ _ (plain_require _)]
  refine congrArg _ (funext fun _ ↦ ?_)
  simp only [queryOpenings, PcsProgram.bind, toStock, h, ↓reduceIte]
  rfl

theorem whirLevels_base (index : Nat) (level : Level) (claimOf : E → Model.Claim) :
    Model.whirLevels index [level] claimOf =
      (Model.rounds level claimOf).bind fun folded ↦
        (Model.baseCase index level folded).bind fun _ ↦ .ret [] := by
  rw [Model.whirLevels]
  rfl

theorem whirLevels_codeSwitch (index : Nat) (level next : Level) (rest : List Level)
    (claimOf : E → Model.Claim) :
    Model.whirLevels index (level :: next :: rest) claimOf =
      (Model.rounds level claimOf).bind fun folded ↦
        (Model.codeSwitch index level next folded).bind fun (claim, betas) ↦
            (Model.whirLevels (index + 1) (next :: rest) fun _ ↦ claim).bind fun more ↦
              .ret (betas :: more) := by
  rw [Model.whirLevels]
  rfl

/-! ## The opening fits -/

theorem fits_lift_bind {count roots : Nat} {f : α → PcsProgram β} {p : VerifierProgram α}
    (hp : Plain p) (hf : ∀ a, Fits count roots (f a)) : Fits count roots ((lift p).bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit h w r k ih => exact hp.elim
  | query i ps k ih => exact hp.elim

theorem fits_bind_ret {count roots : Nat} {g : α → β} {p : PcsProgram α}
    (h : Fits count roots p) : Fits count roots (p.bind fun a ↦ .ret (g a)) := by
  induction p generalizing roots with
  | ret a => trivial
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x ↦ ih x (h x)
  | grind b k ih => exact ih h
  | commit ht w r k ih => exact ⟨h.1, ih h.2⟩
  | query i ps c k ih => exact ⟨h.1, fun leaves ↦ ih leaves (h.2 leaves)⟩

theorem fits_rounds_bind {count roots : Nat} {level : Level} {claimOf : E → Model.Claim}
    {f : Model.Folded → PcsProgram β} (hf : ∀ folded, Fits count roots (f folded)) :
    Fits count roots ((Model.rounds level claimOf).bind f) := by
  simp only [Model.rounds, bind_eq, pure_eq, lift_eq, bind_assoc]
  exact fits_lift_bind plain_readScalar fun _ ↦ fits_lift_bind plain_sampleChallenge fun _ ↦
    fits_lift_bind (plain_sumcheck _ _ _) fun _ ↦ hf _

theorem fits_codeSwitch_bind {count roots index : Nat} {level next : Level} {folded : Model.Folded}
    {f : Model.Claim × List E → PcsProgram β} (h : index + 1 ≠ count)
    (hf : ∀ x, Fits count (roots + 1) (f x)) :
    Fits count roots ((Model.codeSwitch index level next folded).bind f) := by
  simp only [Model.codeSwitch, bind_eq, pure_eq, lift_eq, bind_assoc]
  simp only [VerifierProgram.readCommitment, lift, PcsProgram.bind, Fits]
  exact ⟨trivial, fits_lift_bind (plain_sampleChallenges _) fun _ ↦
    fits_lift_bind (plain_sampleChallenges _) fun _ ↦ fits_lift_bind plain_readScalar fun _ ↦
    fits_lift_bind (plain_grindProofOfWork _) fun _ ↦ fits_lift_bind (plain_sampleQueries _ _)
    fun _ ↦ fits_lift_bind plain_sampleChallenge fun _ ↦ ⟨by simp [h], fun _ ↦ hf _⟩⟩

theorem fits_baseCase_bind {count roots index : Nat} {level : Level} {folded : Model.Folded}
    {f : Unit → PcsProgram β} (h : index + 1 = count) (hroots : index + 1 = roots)
    (hf : Fits count roots (f ())) :
    Fits count roots ((Model.baseCase index level folded).bind f) := by
  simp only [Model.baseCase, bind_eq, pure_eq, lift_eq, bind_assoc]
  refine fits_lift_bind plain_readScalar fun _ ↦ fits_lift_bind plain_sampleChallenge fun _ ↦
    fits_lift_bind (plain_readScalars _) fun _ ↦ fits_lift_bind (plain_grindProofOfWork _)
    fun _ ↦ fits_lift_bind (plain_sampleQueries _ _) fun _ ↦
    fits_lift_bind (plain_sumcheck _ _ _) fun x ↦ ?_
  rcases x with ⟨r, claim⟩
  refine fits_lift_bind (plain_require _) fun _ ↦ ⟨?_, fun _ ↦ hf⟩
  simp only [h, ↓reduceIte]
  exact ⟨h.symm.trans hroots, fun _ _ ↦ ⟨_, rfl, rfl⟩⟩

theorem fits_whirLevels (count : Nat) :
    ∀ (levels : List Level) (index : Nat) (claimOf : E → Model.Claim),
      index + levels.length = count → Fits count (index + 1) (Model.whirLevels index levels claimOf)
  | [], index, claimOf, _ => by rw [Model.whirLevels]; trivial
  | [level], index, claimOf, hcount => by
    rw [whirLevels_base]
    exact fits_rounds_bind fun _ ↦ fits_baseCase_bind (by simpa using hcount) rfl trivial
  | level :: next :: rest, index, claimOf, hcount => by
    rw [whirLevels_codeSwitch]
    refine fits_rounds_bind fun _ ↦ fits_codeSwitch_bind (by simp at hcount; omega) fun x ↦ ?_
    exact fits_bind_ret (fits_whirLevels count (next :: rest) (index + 1) _
      (by simp at hcount ⊢; omega))

/-- **The stock program of an opening**: `toStock` of `verifyWhir`, from the root of level `0`
with its rows of `2^k_0` words. -/
def stockClaimProgram (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (oodPoints : List E × List E) : VerifierProgram (List (List E)) :=
  toStock (Model.zkLevels shape.n shape.logInvRate).length 1 shape.lanes
    (Model.verifyWhir shape commitment claim oodPoints)

/-- **`verifyWhir` fits `toStock`**, from the root of level `0`. -/
theorem fits_verifyWhir (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (oodPoints : List E × List E) :
    Fits (Model.zkLevels shape.n shape.logInvRate).length 1
      (Model.verifyWhir shape commitment claim oodPoints) := by
  unfold Model.verifyWhir
  split
  · trivial
  · rename_i levels first rest' hlevels
    rw [hlevels]
    exact fits_whirLevels _ _ 0 _ (by simp)

end

end LeanPcs.PcsProgram
