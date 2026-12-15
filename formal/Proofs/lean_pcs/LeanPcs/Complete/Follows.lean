/-
  LeanPcs.Complete.Follows

  A prover's program that follows a verifier's program with completed leaves, and the verifier's run
  of the proof of that prover's program.
-/

module

public import LeanPcs.Bridge.Verifier
public import LeanVM.Protocol.Whir.Complete.Script
public import LeanVM.Protocol.OpenPruned
public import LeanVM.Protocol.Compile.Rom.Prover
public import LeanVM.Protocol.WithHashBridge
public import Spec.Schemes.LeanPcsProver

/-!
# A prover's program that follows a `PcsProgram`

The stock `Follows` for the language with completed leaves (`PcsProgram`). A commitment reads a
row of all the words it commits (`width = row`), the completion of each opened row gives the
committed leaf, and a challenge follows each proof of work. The proof of the prover's run
(`LeanPcs.Prover.runFrom`) of such a prover's program is then accepted by the verifier's run (`run`)
with every byte read: the run reads each scalar, nonce and root from the front of the proof, and
each opening from its back, the later openings before it.

* `SamplesFirst`, `PcsFollows`, `PcsFollows.bind`, `PcsFollows.lift`: the relation, and its steps.
* `openWithHash_pruned`: the pruned opening of a tree of completed leaves is accepted (the stock
  `Compile.openWithHash_pruned` with the completion).
* `run_runFrom`: the verifier's run of the proof of a prover's program that follows the verifier's
  program.
-/

namespace LeanPcs.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Complete LeanVM.Protocol.KeccakHash LeanVM.Prover LeanVM.Protocol.Verifier
  LeanPcs

@[expose] public section

/-! ## The relation -/

/-- The program samples a challenge first. -/
def SamplesFirst {α : Type} : PcsProgram α → Prop
  | .sample _ => True
  | _ => False

/-- **The prover's program `H` follows the verifier's program `P`** from the commitments `cs` (the
stock `Follows` for `PcsProgram`): it meets every move of `P` with a move of the same kind, and
where `P` returns it returns too, the results related by `R`. A commitment carries rows of all its
words, the record `(height, row, word)`. An opening is answered at positions that are leaves, and
the completion of the first `row` words of each opened leaf is the leaf. A challenge follows every
proof of work. `P` never fails. -/
def PcsFollows {α β : Type} (R : Commits → α → β → Prop) :
    Script α → PcsProgram β → Commits → Prop
  | .ret a, .ret b, cs => R cs a b
  | .send x k, .read k', cs => PcsFollows R k (k' x) cs
  | .sample k, .sample k', cs => ∀ c, PcsFollows R (k c) (k' c) cs
  | .grind k, .grind _ k', cs => SamplesFirst k' ∧ PcsFollows R k k' cs
  | .commit W k, .commit ht w r k', cs => w = r ∧ PcsFollows R k k' (cs ++ [(ht, r, W)])
  | .query k, .query i ps complete k', cs =>
    ∃ rows, answerOf cs i ps = some rows ∧ (∀ c, cs[i]? = some c → ∀ q ∈ ps, q < 2 ^ c.1 ∧
      c.2.1 ≤ (c.2.2 q).length ∧ complete q ((c.2.2 q).take c.2.1) = c.2.2 q) ∧
      PcsFollows R (k rows) (k' rows) cs
  | _, _, _ => False

/-- A stock program that only reads scalars and samples challenges. -/
def Talks {α : Type} : VerifierProgram α → Prop
  | .ret _ | .fail => True
  | .read k | .sample k => ∀ x, Talks (k x)
  | _ => False

namespace PcsFollows

variable {α β γ δ : Type}

/-- **Simulations compose along `bind`.** -/
theorem bind {R' : Commits → α → β → Prop} {R : Commits → γ → δ → Prop}
    {F : α → Script γ} {G : β → PcsProgram δ}
    (hk : ∀ cs a b, R' cs a b → PcsFollows R (F a) (G b) cs) :
    ∀ (H : Script α) (P : PcsProgram β) (cs : Commits), PcsFollows R' H P cs →
      PcsFollows R (H.bind F) (P.bind G) cs := by
  intro H
  induction H with
  | ret a =>
    intro P cs h
    cases P <;> simp only [PcsFollows] at h
    exact hk _ _ _ h
  | send x k ih =>
    intro P cs h
    cases P <;> simp only [PcsFollows] at h
    exact ih _ _ h
  | sample k ih =>
    intro P cs h
    cases P <;> simp only [PcsFollows] at h
    exact fun c ↦ ih c _ _ (h c)
  | grind k ih =>
    intro P cs h
    cases P <;> simp only [PcsFollows] at h
    rename_i k'
    refine ⟨?_, ih _ _ h.2⟩
    cases k' <;> simp [SamplesFirst, PcsProgram.bind] at h ⊢
  | commit W k ih =>
    intro P cs h
    cases P <;> simp only [PcsFollows] at h
    exact ⟨h.1, ih _ _ h.2⟩
  | query k ih =>
    intro P cs h
    cases P <;> simp only [PcsFollows] at h
    obtain ⟨rows, h1, hr, h2⟩ := h
    exact ⟨rows, h1, hr, ih _ _ _ h2⟩

/-- **A stock simulation of a program that only talks** is one of the lifted program. -/
theorem lift {R : Commits → α → β → Prop} :
    ∀ (H : Script α) (P : VerifierProgram β) (cs : Commits), Talks P → Follows R H P cs →
      PcsFollows R H (PcsProgram.lift P) cs := by
  intro H
  induction H with
  | ret a => intro P cs _ h; cases P <;> simp_all [Follows, PcsFollows, PcsProgram.lift]
  | send x k ih =>
    intro P cs hP h
    cases P <;> simp only [Follows, Talks] at h hP
    exact ih _ _ (hP x) h
  | sample k ih =>
    intro P cs hP h
    cases P <;> simp only [Follows, Talks] at h hP
    exact fun c ↦ ih c _ _ (hP c) (h c)
  | grind k ih => intro P cs hP h; cases P <;> simp_all [Follows, Talks]
  | commit W k ih => intro P cs hP h; cases P <;> simp_all [Follows, Talks]
  | query k ih => intro P cs hP h; cases P <;> simp_all [Follows, Talks]

/-- A proof of work then a program that samples first. -/
theorem grind_bind {R : Commits → γ → δ → Prop} {F : Unit → Script γ}
    {G : Unit → PcsProgram δ} (bits : ℕ) {cs : Commits} (hG : SamplesFirst (G ()))
    (h : PcsFollows R (F ()) (G ()) cs) :
    PcsFollows R ((Script.grindBits bits).bind F)
      ((PcsProgram.lift (VerifierProgram.grindProofOfWork bits)).bind G) cs := by
  unfold Script.grindBits VerifierProgram.grindProofOfWork
  split
  · simpa only [Script.bind, PcsProgram.lift, PcsProgram.bind] using h
  · simp only [Script.bind, PcsProgram.lift, PcsProgram.bind, PcsFollows]
    exact ⟨hG, h⟩

end PcsFollows

theorem talks_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Talks p) (hf : ∀ a, Talks (f a)) : Talks (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind _ _ _ => exact hp.elim
  | commit _ _ _ _ _ => exact hp.elim
  | query _ _ _ _ => exact hp.elim

@[simp] theorem talks_readScalar : Talks VerifierProgram.readScalar := fun _ ↦ trivial

@[simp] theorem talks_sampleChallenge : Talks VerifierProgram.sampleChallenge := fun _ ↦ trivial

@[simp] theorem talks_readScalars : ∀ n, Talks (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => talks_bind talks_readScalar fun _ ↦ talks_bind (talks_readScalars n) fun _ ↦ trivial

@[simp] theorem talks_sampleChallenges : ∀ n, Talks (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => talks_bind talks_sampleChallenge fun _ ↦
      talks_bind (talks_sampleChallenges n) fun _ ↦ trivial

@[simp] theorem talks_sumcheckRoundPoly (count : ℕ) (claim : E) (equality : Option E) :
    Talks (sumcheckRoundPoly count claim equality) := by
  cases equality with
  | none => exact talks_bind talks_readScalar fun _ ↦
      talks_bind (talks_readScalars _) fun _ ↦ trivial
  | some _ => exact talks_bind (talks_readScalars _) fun _ ↦ trivial

@[simp] theorem talks_sumcheck (count : ℕ) :
    ∀ (claim : E) (equalities : List (Option E)), Talks (sumcheck claim count equalities)
  | _, [] => trivial
  | _, _ :: _ => talks_bind (talks_sumcheckRoundPoly _ _ _) fun _ ↦
    talks_bind talks_sampleChallenge fun _ ↦ talks_bind (talks_sumcheck count _ _) fun _ ↦ trivial

@[simp] theorem talks_sampleQueriesAux (depth : ℕ) :
    ∀ fuel remaining, Talks (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · trivial
    · exact talks_bind talks_sampleChallenge fun _ ↦
        talks_bind (talks_sampleQueriesAux depth fuel _) fun _ ↦ trivial

@[simp] theorem talks_sampleQueries (depth count : ℕ) : Talks (sampleQueries depth count) :=
  talks_sampleQueriesAux depth count count

/-- The queries of a level that queries start with a sample. -/
theorem samplesFirst_sampleQueries {β : Type} {depth count : ℕ} (hc : count ≠ 0)
    (G : List ℕ → PcsProgram β) :
    SamplesFirst ((PcsProgram.lift (sampleQueries depth count)).bind G) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  simp [sampleQueries, sampleQueriesAux, VerifierProgram.sampleChallenge, PcsProgram.lift,
    PcsProgram.bind, SamplesFirst, VerifierProgram.bind_eq, VerifierProgram.bind]

namespace PcsFollows

/-- Committing a word meets reading a commitment that carries rows of all its words. -/
theorem commitS_readCommitment (W : Word) (ht w : ℕ) (cs : Commits) :
    PcsFollows (fun cs' _ _ ↦ cs' = cs ++ [(ht, w, W)]) (Script.commitS W)
      (PcsProgram.lift (VerifierProgram.readCommitment ht w w)) cs := by
  simp [PcsFollows, Script.commitS, VerifierProgram.readCommitment, PcsProgram.lift]

/-- Receiving the rows meets an opening whose completion of each row gives the leaf. -/
theorem queryS_queryOpenings {i : ℕ} {ps : List ℕ} {complete : ℕ → List K → List K}
    {cs : Commits} {rows : List (List K)} (h : answerOf cs i ps = some rows)
    (hr : ∀ c, cs[i]? = some c → ∀ q ∈ ps, q < 2 ^ c.1 ∧ c.2.1 ≤ (c.2.2 q).length ∧
      complete q ((c.2.2 q).take c.2.1) = c.2.2 q) :
    PcsFollows (fun cs' a b ↦ cs' = cs ∧ a = rows ∧ b = rows) Script.queryS
      (PcsProgram.queryOpenings i ps complete) cs := by
  simp only [PcsFollows, Script.queryS, PcsProgram.queryOpenings]
  exact ⟨rows, h, hr, by simp⟩

end PcsFollows

/-! ## The opening -/

section Opening

variable (H : Bytes → Digest256)

/-- The rows of the leaves of a tree of completed leaves are read back and completed. -/
theorem foldlM_rows {row : ℕ} {complete : ℕ → List K → List K} (leafAt : ℕ → List K) :
    ∀ (qs : List ℕ) (acc : List (ℕ × List K)) (rest : Bytes),
    (∀ q ∈ qs, row ≤ (leafAt q).length ∧ complete q ((leafAt q).take row) = leafAt q) →
    qs.foldlM (m := Option) (init := (acc, rest ++
        (leafRows (fun q ↦ (leafAt q).take row) row qs).reverse.flatten)) (fun (acc, bytes) q ↦
      (takeRowBack row bytes).map fun (words, bytes) ↦
        (acc ++ [(q, complete q words)], bytes)) =
      some (acc ++ qs.map fun q ↦ (q, leafAt q), rest)
  | [], acc, rest, _ => by simp [leafRows, pure]
  | q :: qs, acc, rest, hleaf => by
    obtain ⟨hlen, hc⟩ := hleaf q List.mem_cons_self
    have hw : ((leafAt q).take row).length = row := by simp [hlen]
    have hd : ((leafAt q).take row).drop (((leafAt q).take row).length - row) =
        (leafAt q).take row := by rw [hw, Nat.sub_self, List.drop_zero]
    have ht := takeRowBack_toBytes ((leafAt q).take row)
      (rest ++ (leafRows (fun q ↦ (leafAt q).take row) row qs).reverse.flatten)
    rw [hw] at ht
    have ih := foldlM_rows leafAt qs (acc ++ [(q, leafAt q)]) rest
      fun q' hq' ↦ hleaf q' (List.mem_cons_of_mem _ hq')
    have hr : leafRows (fun q ↦ (leafAt q).take row) row (q :: qs) =
        (((leafAt q).take row).drop (((leafAt q).take row).length - row)).flatMap K.toBytes ::
          leafRows (fun q ↦ (leafAt q).take row) row qs := rfl
    rw [hr, hd, List.reverse_cons, List.flatten_append, List.flatten_singleton,
      ← List.append_assoc, List.foldlM_cons]
    simp only [ht, Option.map_some, bind, Option.bind_some, hc]
    rw [ih, List.append_assoc]
    rfl

/-- **The pruned opening of a tree of completed leaves is accepted** (the stock
`Compile.openWithHash_pruned` with the completion): for a labelling consistent along the paths of
the positions and leaves whose first `row` words complete to the leaf, `openWithHash` reads
`prunedBytes` of the first `row` words of each leaf and returns, at each position, the leaf and
the labelling's path, with the bytes before them. -/
theorem openWithHash_pruned (node : ℕ → ℕ → Digest256) (leafAt : ℕ → List K) (root : Digest256)
    (height row : ℕ) (complete : ℕ → List K → List K) (ps : List ℕ) (rest : Bytes)
    (hleaf : ∀ q ∈ ps, row ≤ (leafAt q).length ∧ complete q ((leafAt q).take row) = leafAt q)
    (h0 : ∀ q ∈ ps, node 0 q = H ((leafAt q).flatMap K.toBytes))
    (hnode : ∀ k < height, ∀ q ∈ ps, node (k + 1) (q / 2 ^ (k + 1)) =
      H (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1))))
    (hroot : ∀ q ∈ ps, node height (q / 2 ^ height) = root) :
    PcsProgram.openWithHash (m := Id) H root height row row complete ps
        (rest ++ prunedBytes node (fun q ↦ (leafAt q).take row) height row ps) =
      some (ps.map fun q ↦ ⟨q, leafAt q, pathAt node height q⟩, rest) := by
  have hasc := distinctPositions_pairwise ps
  have hmem {q : ℕ} : q ∈ distinctPositions ps ↔ q ∈ ps := mem_distinctPositions
  have hleaves := foldlM_rows (row := row) (complete := complete) leafAt (distinctPositions ps) []
    (rest ++ (prunedSiblings node 0 height (distinctPositions ps)).reverse.flatten)
    fun q hq ↦ hleaf q (hmem.mp hq)
  have hnodes : ((distinctPositions ps).map fun q ↦ (q, leafAt q)).map
      (fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) =
      (distinctPositions ps).map fun q ↦ (q, node 0 q) := by
    rw [List.map_map]
    exact List.map_congr_left fun q hq ↦ congrArg (Prod.mk q) (h0 q (hmem.mp hq)).symm
  have hclimb := climbLevelsWithHash_pruned H node height 0 (distinctPositions ps) rest hasc
    fun k hk q hq ↦ by simpa using hnode k hk q (hmem.mp hq)
  have htop : ((prunedLevels node 0 height (distinctPositions ps)).2.map
      fun i ↦ (i, node (0 + height) i)).all (·.2 = root) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_prunedLevels_snd node height 0 _ p hp
    simpa using hroot q (hmem.mp hq)
  simp only [PcsProgram.openWithHash, PcsProgram.completedLeaves, Nat.sub_self,
    List.replicate_zero, List.nil_append]
  rw [prunedBytes, prunedTokens, List.reverse_append, List.flatten_append,
    ← List.append_assoc]
  erw [hleaves]
  simp only [PcsProgram.afterLeaves, List.nil_append]
  have hm : ∀ l : List (ℕ × List K), (l.mapM (m := Id) fun x ↦ do
      let d ← H (x.2.flatMap K.toBytes)
      pure (x.1, d)) = l.map fun x ↦ (x.1, H (x.2.flatMap K.toBytes)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.mapM_cons, List.map_cons, ih]; rfl
  have hb : ∀ {X Y : Type} (x : X) (f : X → Id Y), (x >>= f : Id Y) = f x := fun _ _ ↦ rfl
  rw [hm, hnodes, hb]
  erw [hclimb]
  rw [hb]
  simp only [htop, ↓reduceIte]
  refine congrArg some (Prod.ext (List.map_congr_left fun q hq ↦ ?_) rfl)
  have hq' := hmem.mpr hq
  have hfind : ((distinctPositions ps).map fun q ↦ (q, leafAt q)).find? (·.1 = q) =
      some (q, leafAt q) :=
    find?_of_pairwise (x := (q, leafAt q)) (by
      rw [List.map_map, show ((fun x : ℕ × List K ↦ x.1) ∘ fun q ↦ (q, leafAt q)) = id from rfl,
        List.map_id]
      exact hasc)
      (List.mem_map.mpr ⟨q, hq', rfl⟩)
  have hpath := siblingsOf_prunedLevels node height 0 _ q hasc hq'
  simp only [siblingsOf] at hpath
  rw [hfind, hpath]
  simp [pathAt]

end Opening

/-! ## The run -/

section Run

variable (F : KeccakState → KeccakState)

/-- The prover's trees of the commitments `cs`, each with the row its opening carries. -/
def honestTrees (cs : Commits) : List (Tree × ℕ) :=
  cs.map fun c ↦ (buildTreeM (m := Id) F c.1 c.2.2, c.2.1)

/-- The verifier's roots of the commitments `cs`, each opening carrying rows of all its words. -/
def honestRoots (cs : Commits) : List (Digest256 × ℕ × ℕ × ℕ) :=
  cs.map fun c ↦ ((buildTreeM (m := Id) F c.1 c.2.2).root, c.1, c.2.1, c.2.1)

/-- A bind in `Id` is the application. -/
theorem id_bind {X Y : Type} (x : Id X) (f : X → Id Y) : x >>= f = f x := rfl

/-- An absorption keeps the waiting challenge. -/
theorem absorb_ground (sp : Sponge) (x : E) (tag : ℕ) :
    (absorb (m := Id) F sp x tag).ground = sp.ground :=
  absorbI_ground F sp x tag

/-- **The prover's opening of a tree of completed leaves is accepted**: `openWith` reads the first
`row` words of each opened leaf of the tree of `W` and its pruned paths, and returns the leaves. -/
theorem openWith_rows (ht row : ℕ) (W : Word) (complete : ℕ → List K → List K) (ps : List ℕ)
    (rest : Bytes)
    (h : ∀ q ∈ ps, q < 2 ^ ht ∧ row ≤ (W q).length ∧ complete q ((W q).take row) = W q) :
    ∃ openings, openWith (M := Id) F (buildTreeM (m := Id) F ht W).root ht row row complete ps
        (rest ++ ({ buildTreeM (m := Id) F ht W with
          word := fun q ↦ ((buildTreeM (m := Id) F ht W).word q).take row } : Tree).openingBytes
            row ps) = some (openings, rest) ∧
      openings.map (·.leaf) = ps.map fun q ↦ W (q % 2 ^ ht) := by
  have hps : ∀ q ∈ ps, q < 2 ^ ht := fun q hq ↦ (h q hq).1
  have hlt (k : ℕ) (hk : k ≤ ht) {q : ℕ} (hq : q ∈ ps) : q / 2 ^ k < 2 ^ (ht - k) := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_cancel' hk]
    exact hps q hq
  rw [PcsProgram.openWith_eq_withHash, buildTreeM_eq_withHash, Tree.openingBytes_eq]
  have hnode : (fun l i ↦ (((buildTreeWithHash (m := Id) (keccak256With (m := Id) F) ht
      W).levels.getD l #[]).getD i default)) = treeNode (keccak256With (m := Id) F) ht W :=
    funext fun l ↦ funext fun i ↦ node_buildTreeM_id _ ht W l i
  have hword : (buildTreeWithHash (m := Id) (keccak256With (m := Id) F) ht W).word = W := rfl
  have hheight : (buildTreeWithHash (m := Id) (keccak256With (m := Id) F) ht W).height = ht := rfl
  rw [hnode, hword, hheight, root_buildTreeM_id]
  refine ⟨_, openWithHash_pruned _ (treeNode _ ht W) (fun q ↦ W (q % 2 ^ ht)) _ ht row complete
    ps rest (fun q hq ↦ by rw [Nat.mod_eq_of_lt (hps q hq)]; exact (h q hq).2)
    (fun q hq ↦ by
      rw [treeNode, MerkleTree.nodeOfLevel_zero _ _ (hps q hq), Nat.mod_eq_of_lt (hps q hq)]
      simp [leavesOf, leafHash])
    (fun k hk q hq ↦ MerkleTree.nodeOfLevel_succ (nodeHash _) k ht _ _ hk (hlt (k + 1) hk hq))
    (fun q hq ↦ by
      rw [Nat.div_eq_of_lt (hps q hq), treeNode, MerkleTree.nodeOfLevel_top]
      rfl), by simp⟩

/-- **The proof of a prover's program that follows a verifier's program is accepted.** If the
prover's program `S` follows the verifier's program `P` from the commitments `cs`, a challenge waits
only before a sample, and the prover's run of `S` against `P` over the permutation `F` gives a
proof, then the verifier's run of `P` on that proof from the same sponge and the roots of the trees
returns with every byte read. -/
theorem run_runFrom (fuel : ℕ) {α β : Type} {R : Commits → β → α → Prop} :
    ∀ (P : PcsProgram α) (S : Script β) (sp : Sponge) (cs : Commits) {proof : Bytes},
    PcsFollows R S P cs → (sp.ground = none ∨ SamplesFirst P) →
    LeanPcs.Prover.runFrom (M := Id) F fuel P (some S) sp (honestTrees F cs) = some proof →
    ∀ rd : Read, ∃ a s, run (M := Id) F P ⟨sp, proof, honestRoots F cs, rd⟩ = some (a, s) ∧
      s.proof = [] := by
  intro P
  induction P with
  | ret a =>
    intro S sp cs proof _ _ hrun rd
    simp only [LeanPcs.Prover.runFrom] at hrun
    cases hrun
    exact ⟨a, _, rfl, rfl⟩
  | fail => intro S sp cs proof hf; cases S <;> simp [PcsFollows] at hf
  | read k ih =>
    intro S sp cs proof hf hg hrun rd
    cases S <;> simp only [PcsFollows] at hf
    rename_i x S
    have hg : sp.ground = none := hg.resolve_right id
    simp only [LeanPcs.Prover.runFrom, Script.msgOf, Script.afterSend] at hrun
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hrun
    simp only [run, takeScalar_toBytes_append, hg, id_bind]
    exact ih x S _ cs hf (Or.inl (by rw [absorb_ground]; exact hg)) hr _
  | sample k ih =>
    intro S sp cs proof hf _ hrun rd
    cases S <;> simp only [PcsFollows] at hf
    rename_i S
    simp only [LeanPcs.Prover.runFrom, Script.afterSample] at hrun
    exact ih _ _ _ cs (hf _) (Or.inl (squeezeI_ground F sp)) hrun rd
  | grind bits k ih =>
    intro S sp cs proof hf hg hrun rd
    cases S <;> simp only [PcsFollows] at hf
    rename_i S
    have hg : sp.ground = none := hg.resolve_right id
    simp only [LeanPcs.Prover.runFrom, Script.afterGrind, id_bind] at hrun
    split at hrun
    · cases hrun
    rename_i n hn
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hrun
    have hpow : powOk bits (powStep F sp n).1 = true :=
      powOk_of_findNonce F (by rw [← findNonceM_id]; exact hn)
    simp only [run, takeScalar_toBytes_append, hg, id_bind]
    simp only [powStep, Id.run] at hpow
    simp only [hpow, ↓reduceIte]
    exact ih S _ cs hf.2 (Or.inr hf.1) hr _
  | commit ht w row k ih =>
    intro S sp cs proof hf hg hrun rd
    cases S <;> simp only [PcsFollows] at hf
    rename_i W S
    obtain ⟨rfl, hf⟩ := hf
    have hg : sp.ground = none := hg.resolve_right id
    simp only [LeanPcs.Prover.runFrom, Script.wordOf, Script.afterCommit] at hrun
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hrun
    have htrees : honestTrees F (cs ++ [(ht, w, W)]) =
        honestTrees F cs ++ honestTrees F [(ht, w, W)] := List.map_append
    rw [show honestTrees F [(ht, w, W)] = [(buildTreeM (m := Id) F ht W, w)] from rfl] at htrees
    rw [← htrees] at hr
    simp only [run, takeDigest_digestBytes_append, hg, id_bind]
    have hroots : honestRoots F cs ++ [((buildTreeM (m := Id) F ht W).root, ht, w, w)] =
        honestRoots F (cs ++ [(ht, w, W)]) := by simp [honestRoots]
    rw [hroots]
    exact ih S _ _ hf (Or.inl (by rw [absorb_ground, absorb_ground]; exact hg)) hr _
  | query i ps complete k ih =>
    intro S sp cs proof hf hg hrun rd
    cases S <;> simp only [PcsFollows] at hf
    rename_i S
    obtain ⟨rows, hrows, hcomp, hf⟩ := hf
    have hg : sp.ground = none := hg.resolve_right id
    obtain ⟨c, hc, rfl⟩ : ∃ c, cs[i]? = some c ∧
        rows = ps.map fun p ↦ c.2.2 (p % 2 ^ c.1) := by
      simp only [answerOf, Option.map_eq_some_iff] at hrows
      obtain ⟨c, hc, rfl⟩ := hrows
      exact ⟨c, hc, rfl⟩
    have htree : (honestTrees F cs)[i]? = some (buildTreeM (m := Id) F c.1 c.2.2, c.2.1) := by
      simp [honestTrees, hc]
    have hroot : (honestRoots F cs)[i]? =
        some ((buildTreeM (m := Id) F c.1 c.2.2).root, c.1, c.2.1, c.2.1) := by
      simp [honestRoots, hc]
    simp only [LeanPcs.Prover.runFrom, htree, Script.afterQuery] at hrun
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hrun
    obtain ⟨openings, hopen, hleaves⟩ := openWith_rows F c.1 c.2.1 c.2.2 complete ps r
      (hcomp c hc)
    have hword : ∀ q, (buildTreeM (m := Id) F c.1 c.2.2).word q = c.2.2 q := by
      intro q
      rw [buildTreeM_eq_withHash]
      rfl
    have hheight : (buildTreeM (m := Id) F c.1 c.2.2).height = c.1 := by
      rw [buildTreeM_eq_withHash]
      rfl
    simp only [hword, hheight] at hr
    simp only [run, hroot, id_bind]
    rw [hopen]
    simp only [hleaves]
    exact ih _ (S _) sp cs hf (Or.inl hg) hr _

end Run

end

end LeanPcs.Complete
