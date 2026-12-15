/-
  LeanPcs.Complete.Replay

  The verifier's run accepts the proof of the honest opening over a permutation.
-/

module

public import LeanPcs.Complete.Opening

/-!
# The run of the honest opening

`Model.Prover.prove` runs the honest program against the verifier's program of the opening
(`verifyWhir`) from the tree of level `0` of `Model.Prover.commit` (`Prover.runFrom`), then runs the
verifier's program on the proof and checks the pad weights `β` that it returns. The prover's program
follows the verifier's program (`follows_proveWhir`), so the verifier's run of the program on that
proof reads every byte (`run_runFrom`): the opening rejects only where a grind finds no nonce or the
pad weights of a code switch are all zero, and the verifier accepts each proof that it gives.

* `length_oodPointsWith`: the out-of-domain points of a root have `n` coordinates.
* `commit_eq_some`: the state of the honest commitment.
* `run_open`: over a permutation, the verifier's run of the program of an honest opening accepts
  the proof of the honest program with every byte read.
* `verify_of_prove`: over a permutation, the verifier accepts each proof of the honest opening of
  the honest commitment.
-/

namespace LeanPcs.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Prover
  LeanPcs LeanPcs.Prover LeanPcs.Zk LeanVM.Protocol.KeccakHash

@[expose] public section


/-- The out-of-domain points of a root have `n` coordinates. -/
theorem length_oodPointsWith (F : KeccakState → KeccakState) (shape : Shape) (root : Digest256) :
    (oodPointsWith (M := Id) F shape root).1.length = shape.n ∧
      (oodPointsWith (M := Id) F shape root).2.length = shape.n := by
  constructor
  · change (Id.run ((List.range shape.n).mapM _)).length = shape.n
    rw [List.idRun_mapM]
    simp
  · change (Id.run ((List.range shape.n).mapM _)).length = shape.n
    rw [List.idRun_mapM]
    simp

/-- **The honest commitment**: a valid shape, its words and coins, the tree of
the leaves of level `0` (`level0Commit`), and the values of the words at the out-of-domain points
of its root. -/
theorem commit_eq_some (F : KeccakState → KeccakState) {shape : Shape}
    {words : Vector K (2 ^ shape.n)} {r : LaneRandomness K} {s : Committed shape}
    (hc : Model.Prover.commit (M := Id) F shape words r = some s) :
    shape.Valid ∧ ∃ first rest,
      Model.zkLevels shape.n shape.logInvRate = first :: rest ∧ s.words = words ∧ s.randomness = r ∧
      s.tree = buildTreeM (m := Id) F first.logDomain
        (level0Commit shape first (Model.Prover.levelLanes first words.toArray r)).2.2 ∧
      s.commitment = ⟨s.tree.root,
        multilinearEval (words.toList.map ofK)
          (oodPointsWith (M := Id) F shape s.tree.root).1,
        multilinearEval (words.toList.map ofK)
          (oodPointsWith (M := Id) F shape s.tree.root).2⟩ := by
  unfold Model.Prover.commit at hc
  split_ifs at hc with hcond
  split at hc
  · cases hc
  rename_i first rest hl
  cases hc
  exact ⟨hcond, first, rest, hl, rfl, rfl, rfl, rfl⟩

/-- **The verifier's run accepts the honest proof** (over a permutation). For the honest commitment
`s` and coins that fit the levels, if the honest program of `Model.Prover.prove` against the
verifier's program of the opening gives a proof, the verifier's run of that program on it, from the
same seed and the root of level `0`, returns with every byte read. -/
theorem run_open
    (F : KeccakState → KeccakState) {shape : Shape} {words : Vector K (2 ^ shape.n)}
    {r : LaneRandomness K} {s : Committed shape}
    (hc : Model.Prover.commit (M := Id) F shape words r = some s) {first : Level}
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = first :: rest)
    (hr : LanesFit first r) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (hcoins : CoinsFit (first :: rest) coins) (fuel : ℕ)
    (rd : Read) {oodPoints : List E × List E}
    (hood : oodPointsWith (M := Id) F shape s.commitment.root = oodPoints) {proof : Bytes}
    (hrun : LeanPcs.Prover.runFrom (M := Id) F fuel
      (Model.verifyWhir shape s.commitment (s.claimAt point) oodPoints)
      (some (Model.Prover.proveWhir (first :: rest)
        (Model.Prover.levelLanes first s.words.toArray s.randomness)
        [(point.toList, (s.claimAt point).value),
          (oodPoints.1, s.commitment.oodValues.1),
          (oodPoints.2, s.commitment.oodValues.2)]
        coins))
      ⟨claimSeedWith (M := Id) F shape s.commitment (s.claimAt point), [], none⟩
      [(s.tree, shape.lanes)] = some proof) :
    ∃ betas st, run (M := Id) F (Model.verifyWhir shape s.commitment (s.claimAt point)
        oodPoints)
      ⟨⟨claimSeedWith (M := Id) F shape s.commitment (s.claimAt point), [], none⟩, proof,
        [(s.commitment.root, first.logDomain, shape.lanes, shape.lanes)], rd⟩ =
        some (betas, st) ∧ st.proof = [] := by
  subst hood
  obtain ⟨hvalid, first', rest', hl', hw, hrr, htree, hcom⟩ := commit_eq_some F hc
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hl'
  have hroot : s.commitment.root = s.tree.root := by rw [hcom]
  have hood := length_oodPointsWith F shape s.commitment.root
  have hclaims : ∀ p ∈ [(point.toList, (s.claimAt point).value),
      ((oodPointsWith (M := Id) F shape s.commitment.root).1, s.commitment.oodValues.1),
      ((oodPointsWith (M := Id) F shape s.commitment.root).2, s.commitment.oodValues.2)],
      p.1.length = shape.n ∧ multilinearEval (words.toList.map ofK) p.1 = p.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact ⟨by simp, by simp [Committed.claimAt, hw]⟩
    · exact ⟨hood.1, by rw [hcom]⟩
    · exact ⟨hood.2, by rw [hcom]⟩
  have hf := follows_proveWhir hvalid hl words r hr hclaims coins hcoins
  rw [hw, hrr] at hrun
  simp only [Model.verifyWhir, hl] at hrun ⊢
  have htrees : [(s.tree, shape.lanes)] = honestTrees F
      [level0Commit shape first (Model.Prover.levelLanes first words.toArray r)] := by
    simp [honestTrees, htree, level0Commit]
  have hroots : [(s.commitment.root, first.logDomain, shape.lanes, shape.lanes)] =
      honestRoots F [level0Commit shape first (Model.Prover.levelLanes first words.toArray r)] := by
    simp [honestRoots, hroot, htree, level0Commit]
  rw [htrees] at hrun
  rw [hroots]
  exact run_runFrom F fuel _ _ _ _ hf (Or.inl rfl) hrun rd

/-- **The verifier accepts the honest opening** (over a permutation): each proof that the honest
opening of the honest commitment gives, with coins that fit the levels, is accepted. -/
theorem verify_of_prove
    (F : KeccakState → KeccakState) {shape : Shape} {words : Vector K (2 ^ shape.n)}
    {r : LaneRandomness K} {s : Committed shape}
    (hc : Model.Prover.commit (M := Id) F shape words r = some s) {first : Level}
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = first :: rest)
    (hr : LanesFit first r) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (hcoins : CoinsFit (first :: rest) coins) (fuel : ℕ)
    {proof : Proof} (ho : Model.Prover.prove (M := Id) F s point coins fuel = some proof) :
    Model.verifyWith (M := Id) F shape s.commitment (s.claimAt point) proof = true := by
  obtain ⟨hvalid, -⟩ := commit_eq_some F hc
  unfold Model.Prover.prove at ho
  unfold Model.verifyWith
  simp only [hvalid, ↓reduceIte, hl] at ho ⊢
  generalize hz : oodPointsWith (M := Id) F shape s.commitment.root = z at ho ⊢
  obtain ⟨z0, z1⟩ := z
  simp only [id_bind] at ho ⊢
  split at ho
  · cases ho
  rename_i p hp
  obtain ⟨betas, st, hrun, hst⟩ := run_open F hc hl hr point coins hcoins fuel {} hz hp
  rw [hrun] at ho
  simp only at ho
  split_ifs at ho
  cases ho
  rw [hrun]
  simp [hst]
  rfl

end

end LeanPcs.Complete
