/-
  LeanPcs.Zk.Record.Driven

  The run driven by a history: its public law does not read the words outside the installed
  positions, and two driven runs on word families that agree there give one result, the proof
  bytes included.
-/

module

public import LeanPcs.Zk.Record.Factor

/-!
# The driven run

* `pubSim_zkDrivenRun_proof`: two driven runs on two word families that agree at the installed
  positions, on related trees, make the same operations and give one result.
* `pubSim_zkDrivenRun`: the same runs give one history and one flag.
* `drivenPublicLaw`: `DrivenPublicLaw`, from `PubSim.evalDistEq`.
* `drivenProofSim`: `DrivenProofSim`.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section

/-! ## Two driven runs -/

/-- **The installations of the leaves `l`** of two trees where the words agree are the same
installations, each of an edge of `I`. -/
private theorem pubSim_installLeaves (height : ℕ) {W₁ W₂ : Word}
    {I : List (KeccakState × KeccakState)} {E₁ E₂ : List (List (KeccakState × KeccakState))}
    (hE : ∀ v < 2 ^ height, W₁ v = W₂ v → E₁.getD v [] = E₂.getD v [] ∧ ∀ e ∈ E₁.getD v [], e ∈ I)
    (l : List ℕ) (hl : ∀ w ∈ l, w < 2 ^ height ∧ W₁ w = W₂ w) :
    PubSim (fun I' _ _ ↦ I' = I) I
      (l.forM fun w ↦ (E₁.getD w []).reverse.forM fun (x, y) ↦ discard (zkAsk (.install x y)))
      (l.forM fun w ↦ (E₂.getD w []).reverse.forM fun (x, y) ↦ discard (zkAsk (.install x y))) := by
  refine pubSim_forM _ fun w hw ↦ ?_
  obtain ⟨heq, hin⟩ := hE w (hl w hw).1 (hl w hw).2
  rw [← heq]
  exact pubSim_forM _ fun e he ↦ pubSim_install (hin _ (List.mem_reverse.mp he))

/-- **The opening bytes** of two trees of one height and one list of levels, whose words agree
at the positions, are the same. -/
private theorem openingBytes_eq_of_words {t₁ t₂ : Tree} (row : ℕ) (ps : List ℕ)
    (hh : t₁.height = t₂.height) (hlev : t₁.levels = t₂.levels)
    (hw : ∀ q ∈ ps, t₁.word (q % 2 ^ t₁.height) = t₂.word (q % 2 ^ t₁.height)) :
    t₁.openingBytes row ps = t₂.openingBytes row ps := by
  unfold Tree.openingBytes Tree.openingTokens
  rw [← hh, ← hlev]
  dsimp only
  congr 3
  exact List.map_congr_left fun q hq ↦ by
    rw [hw q (List.mem_eraseDups.mp (List.mem_mergeSort.mp hq))]

/-- **Two driven runs** on two word families that agree at the positions that the run installs,
on trees related by `TreeRel`, make the same operations and give one result. -/
theorem pubSim_zkDrivenRun_proof (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ)
    {W₁ W₂ : ℕ → Word} (hW : ∀ m v, (W₁ m v).length = (W₂ m v).length) {α : Type} :
    ∀ (P : PcsProgram α) (H : List Ev) (sp : Sponge) (samples : List E)
      (cs₁ cs₂ : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ))
      (I : List (KeccakState × KeccakState)), cs₁.length = cs₂.length →
      (∀ m c₁ c₂, cs₁[m]? = some c₁ → cs₂[m]? = some c₂ →
        c₁.2 = c₂.2 ∧ TreeRel c₁.1.1.height (W₁ m) (W₂ m) I c₁.1 c₂.1) →
      (∀ p ∈ openedAlong stop i vo P H samples (cs₁.map (·.1.1.height)), ∀ q ∈ p.2,
        W₁ p.1 q = W₂ p.1 q) →
      PubSim (fun _ a b ↦ a = b) I (zkDrivenRun i vo stop fuel W₁ P H sp samples cs₁)
        (zkDrivenRun i vo stop fuel W₂ P H sp samples cs₂)
  | .ret _, _, _, _, _, _, _, _, _, _ => .pure rfl
  | .fail, _, _, _, _, _, _, _, _, _ => .pure rfl
  | .read k, H, sp, samples, cs₁, cs₂, I, hlen, hcs, hopen => by
    simp only [zkDrivenRun]
    refine (CallsOnly.absorb_zkCall _ _ _ I).bind fun I' a b ⟨hI, hab⟩ ↦ ?_
    subst I' b
    exact (pubSim_zkDrivenRun_proof i vo stop fuel hW (k (readOf H)) H.tail a samples cs₁ cs₂ I
      hlen hcs hopen).bind fun _ r t h ↦ .pure (by rw [h])
  | .sample k, H, sp, samples, cs₁, cs₂, I, hlen, hcs, hopen => by
    simp only [zkDrivenRun]
    refine (CallsOnly.squeeze_zkCall _ I).bind fun I' a b ⟨hI, hab⟩ ↦ ?_
    subst I' b
    split
    · exact .pure rfl
    · rename_i hstop
      split
      · rename_i c H'
        split
        · rename_i hc
          subst hc
          simp only [openedAlong, hstop, Bool.false_eq_true, ↓reduceIte] at hopen
          exact (pubSim_zkDrivenRun_proof i vo stop fuel hW (k a.1) H' a.2 (samples ++ [a.1])
            cs₁ cs₂ I hlen hcs hopen).bind fun _ r t h ↦ .pure (by rw [h])
        · exact .pure rfl
      · exact .pure rfl
  | .grind bits k, H, sp, samples, cs₁, cs₂, I, hlen, hcs, hopen => by
    simp only [zkDrivenRun]
    refine (CallsOnly.findNonceM_zkCall _ _ _ I).bind fun I' a b ⟨hI, hab⟩ ↦ ?_
    subst I' b
    rcases a with _ | n
    · exact .pure rfl
    · refine (CallsOnly.absorbNonce_zkCall _ _ I).bind fun I' a b ⟨hI, hab⟩ ↦ ?_
      subst I' b
      exact (pubSim_zkDrivenRun_proof i vo stop fuel hW k H a.2 samples cs₁ cs₂ I hlen hcs
        hopen).bind fun _ r t h ↦ .pure (by rw [h])
  | .commit ht _ row k, H, sp, samples, cs₁, cs₂, I, hlen, hcs, hopen => by
    simp only [zkDrivenRun, ← hlen]
    refine (pubSim_reservedTree ht (hW cs₁.length) I).grow.bind
      fun I' p₁ p₂ ⟨hT, hI⟩ ↦ ?_
    obtain ⟨tree₁, edges₁⟩ := p₁
    obtain ⟨tree₂, edges₂⟩ := p₂
    have hh₁ : tree₁.height = ht := hT.1
    have hh₂ : tree₂.height = ht := hT.2.1
    have hlev : tree₁.levels = tree₂.levels := hT.2.2.1
    have hroot : tree₁.root = tree₂.root := by
      unfold Tree.root
      rw [hh₁, hh₂, hlev]
    simp only [hroot]
    refine (CallsOnly.absorb_zkCall _ _ _ I').bind fun I'' a b ⟨hI', hab⟩ ↦ ?_
    subst I'' b
    refine (CallsOnly.absorb_zkCall _ _ _ I').bind fun I'' a' b ⟨hI', hab⟩ ↦ ?_
    subst I'' b
    refine (pubSim_zkDrivenRun_proof i vo stop fuel hW k H a' samples
      (cs₁ ++ [((tree₁, edges₁), row)]) (cs₂ ++ [((tree₂, edges₂), row)]) I'
      (by simp [hlen]) (fun m c₁ c₂ h₁ h₂ ↦ ?_) ?_).bind fun _ r t h ↦ .pure (by rw [h])
    · rcases Nat.lt_or_ge m cs₁.length with hm | hm
      · rw [List.getElem?_append_left hm] at h₁
        rw [List.getElem?_append_left (hlen ▸ hm)] at h₂
        obtain ⟨hrow, hrel⟩ := hcs m c₁ c₂ h₁ h₂
        exact ⟨hrow, hrel.mono hI⟩
      · rw [List.getElem?_append_right hm] at h₁
        rw [List.getElem?_append_right (hlen ▸ hm)] at h₂
        obtain ⟨hm', -⟩ := List.getElem?_eq_some_iff.mp h₁
        have hm'' : m = cs₁.length := by simp at hm'; omega
        subst hm''
        simp only [Nat.sub_self, ← hlen, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
        subst h₁ h₂
        exact ⟨rfl, by rw [hh₁]; exact hT⟩
    · simpa only [openedAlong, List.map_append, List.map_cons, List.map_nil, hh₁] using hopen
  | .query j ps _ k, H, sp, samples, cs₁, cs₂, I, hlen, hcs, hopen => by
    rcases h₁ : cs₁[j]? with _ | ⟨⟨tree₁, edges₁⟩, row₁⟩
    · have h₂ : cs₂[j]? = none := by
        rw [List.getElem?_eq_none_iff, ← hlen]
        exact List.getElem?_eq_none_iff.mp h₁
      simp only [zkDrivenRun, h₁, h₂]
      exact .pure rfl
    · have hj : j < cs₂.length := hlen ▸ (List.getElem?_eq_some_iff.mp h₁).1
      obtain ⟨⟨⟨tree₂, edges₂⟩, row₂⟩, h₂⟩ : ∃ c₂, cs₂[j]? = some c₂ :=
        ⟨_, List.getElem?_eq_getElem hj⟩
      obtain ⟨hrow, hT⟩ := hcs j _ _ h₁ h₂
      have hh : tree₂.height = tree₁.height := hT.2.1.trans hT.1.symm
      have hE : ∀ v < 2 ^ tree₁.height, W₁ j v = W₂ j v → edges₁.getD v [] = edges₂.getD v [] ∧
          ∀ e ∈ edges₁.getD v [], e ∈ I := hT.2.2.2.2.2
      have hs : (cs₁.map (·.1.1.height))[j]? = some tree₁.height := by simp [h₁]
      simp only [openedAlong, hs] at hopen
      simp only [zkDrivenRun, h₁, h₂, hh]
      by_cases hc : j = i ∧ vo.all (· ∈ ps.map (· % 2 ^ tree₁.height))
      · rw [ite_eq_left hc] at hopen
        rw [ite_eq_left hc, ite_eq_left hc]
        refine PubSim.bind (R := fun I' _ _ ↦ I' = I) ?_ fun _ _ _ _ ↦ .pure rfl
        refine pubSim_installLeaves _ hE _ fun w hw ↦
          ⟨?_, hopen _ List.mem_cons_self w hw⟩
        obtain ⟨p, -, rfl⟩ :=
          List.mem_map.mp (List.mem_eraseDups.mp (List.takeWhile_subset _ hw))
        exact Nat.mod_lt _ (by positivity)
      · rw [ite_eq_right hc] at hopen
        rw [ite_eq_right hc, ite_eq_right hc]
        have hbytes :
            ({ tree₁ with word := fun q ↦ (tree₁.word q).take row₁ } : Tree).openingBytes row₁ ps =
              ({ tree₂ with word := fun q ↦ (tree₂.word q).take row₂ } : Tree).openingBytes row₂
                ps := by
          simp only at hrow
          subst hrow
          refine openingBytes_eq_of_words row₁ ps hh.symm hT.2.2.1 fun q hq ↦ ?_
          dsimp only
          rw [hT.2.2.2.1, hT.2.2.2.2.1, hopen _ List.mem_cons_self _ (List.mem_map_of_mem hq)]
        refine (pubSim_zkInstall _ hE fun p hp ↦
          hopen _ List.mem_cons_self _ (List.mem_map_of_mem hp)).bind fun I' _ _ hI ↦ ?_
        subst I'
        exact (pubSim_zkDrivenRun_proof i vo stop fuel hW (k (rowsOf H)) H.tail sp samples cs₁
          cs₂ I hlen hcs fun p hp ↦ hopen p (List.mem_cons_of_mem _ hp)).bind
          fun _ r t h ↦ .pure (by rw [h, hbytes, hh])

/-- **Two driven runs** on two word families that agree at the positions that the run installs,
on trees related by `TreeRel`, make the same operations and give one history and one flag. -/
theorem pubSim_zkDrivenRun (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ)
    {W₁ W₂ : ℕ → Word} (hW : ∀ m v, (W₁ m v).length = (W₂ m v).length) {α : Type} :
    ∀ (P : PcsProgram α) (H : List Ev) (sp : Sponge) (samples : List E)
      (cs₁ cs₂ : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ))
      (I : List (KeccakState × KeccakState)), cs₁.length = cs₂.length →
      (∀ m c₁ c₂, cs₁[m]? = some c₁ → cs₂[m]? = some c₂ →
        c₁.2 = c₂.2 ∧ TreeRel c₁.1.1.height (W₁ m) (W₂ m) I c₁.1 c₂.1) →
      (∀ p ∈ openedAlong stop i vo P H samples (cs₁.map (·.1.1.height)), ∀ q ∈ p.2,
        W₁ p.1 q = W₂ p.1 q) →
      PubSim (fun _ a b ↦ a.2 = b.2) I (zkDrivenRun i vo stop fuel W₁ P H sp samples cs₁)
        (zkDrivenRun i vo stop fuel W₂ P H sp samples cs₂) :=
  fun P H sp samples cs₁ cs₂ I hlen hcs hopen ↦
    (pubSim_zkDrivenRun_proof i vo stop fuel hW P H sp samples cs₁ cs₂ I hlen hcs hopen).mono
      fun _ _ _ h ↦ congrArg Prod.snd h

/-! ## The public law and the proof bytes of the driven run -/

/-- **The public law of the driven run reads the words only at the installed positions.** -/
theorem drivenPublicLaw : DrivenPublicLaw := by
  intro i vo stop fuel α P H sp samples cs₁ cs₂ W₁ W₂ I t₁ t₂ L₁ L₂ hW hlen hcs hopen ht hL
  exact (pubSim_zkDrivenRun i vo stop fuel hW P H sp samples cs₁ cs₂ I hlen hcs hopen).evalDistEq
    (·.2) (·.2) (fun _ _ _ h ↦ h) ht hL

/-- **Two driven runs give one result**, the proof bytes with the history and the flag. -/
theorem drivenProofSim : DrivenProofSim := by
  intro i vo stop fuel α P H sp samples cs₁ cs₂ W₁ W₂ I hW hlen hcs hopen
  exact pubSim_zkDrivenRun_proof i vo stop fuel hW P H sp samples cs₁ cs₂ I hlen hcs hopen

end

end LeanPcs.Zk
