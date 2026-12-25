import GelfondSarnak.Morphic.OAIPrimewise
import GelfondSarnak.Morphic.OAIPivot

/-!
# Tree facts about good origins, pivots and charges (OAI Lemmas 16.4 and 16.5)

OAI, proof of Lemma 16.4: "Charging the cutoffs. Use the origin cutoff at each return step.
For each `u ∈ U`, use the endpoint cutoff at `u` of its incoming tree edge, which exists because
a good origin is not the root. These are distinct cutoff occurrences: vertices of `U` touch no
return, and an incoming tree edge has a unique child."

OAI, Lemma 16.5: "For every non-skipped good origin `u ∉ U` choose deterministically one named
core slot whose token has top `u`. When summing prime assignments, the bin conditions on these
edges give an extra factor `O(B^{−1+η})` for each chosen slot ..."

Proof of Lemma 16.5: "Distinct origins choose different slots. Because `s(u) = 1`, a nontrivial
subtree with top `u` contains the edge leaving `u`. Fix all other prime values and order the
selected slots ancestor-first by their tops. If the token of a selected slot occurs on the edge
leaving `u`, its top is `u` or an ancestor of `u`. ... The bin requirement has the form
`H < p_i D_i(p_1, …, p_{i−1}) ≤ τH`, where `D_i` is positive ... The harmonic sum of a core prime
in such an interval is `O(B^{−1+η})`, uniformly in its position."

## Lean form

Throughout, `T = lineTree n b` is the first-visit tree of the line, a tree edge is named by its
lower endpoint `c ≠ 0`, and occurrence sets are subsets of `T.V.erase 0`.

* `goodOrigin_spec`: a good origin `u` is a non-root vertex with exactly one child, whose
  outgoing edge is `u → u + 1` (the step `u` is a tree step) and is good.
* `card_goodOrigins`: distinct good edges have distinct origins.
* `card_chargeSet`, `chargeSet_spec`: the charged cutoffs are `r + |U|` distinct pairs
  `(step, position)` with `step < n` and `position ∈ {step, step + 1}`.
* `pivots_subset`, `chargedSet_subset`, `tops_ne_of_chargedSet`: pivots and charged origins are
  good origins; for a charged origin no core prime has a single component with top `u`.
* `comp_eq_insert_of_tops`, `succ_mem_of_tops_eq`, `depth_lt_of_tops_eq`: a one-component
  occurrence set with top a good origin `u` contains the edge `u → u + 1`; a one-component
  occurrence set containing that edge with a different top has its top strictly above `u`
  (this is the ancestor-first order of the proof of Lemma 16.5).
* `uW_nonneg`, `fTag_nonneg`, `optW_nonneg`: nonnegativity of the weights.
* `pivW`, `pivW_eq`, `optW_of_tops_eq`: the primewise weight of a core prime whose occurrence
  set is one component with top `u ∉ U` is `p⁻¹ · pivW(u, o)`.
* `core_window_le`: the window bound in the form `H < pX ≤ τH` used by the pivot lemma
  (from `sum_inv_core_window_le` with `x = H / X`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-! ### Components -/

theorem pvf_compTop_mem (T : RTree) (o : Finset ℕ) (c : ℕ) :
    compTop T o c ∈ insert 0 ((T.anc c).filter fun w => w ∉ o) :=
  Finset.max'_mem _ _

theorem pvf_le_compTop (T : RTree) (o : Finset ℕ) {c w : ℕ} (hw : w ∈ T.anc c) (hwo : w ∉ o) :
    w ≤ compTop T o c :=
  Finset.le_max' _ w (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, hwo⟩))

theorem pvf_compTop_of_tops {T : RTree} {o : Finset ℕ} {u : ℕ} (h : tops T o = {u}) {c : ℕ}
    (hc : c ∈ o) : compTop T o c = u := by
  have hm : compTop T o c ∈ tops T o := Finset.mem_image_of_mem _ hc
  rw [h] at hm
  exact Finset.mem_singleton.1 hm

theorem pvf_ne_empty_of_tops {T : RTree} {o : Finset ℕ} {u : ℕ} (h : tops T o = {u}) :
    o ≠ ∅ := by
  intro h0
  rw [h0] at h
  simp [tops] at h

/-- The child on the path from an ancestor `u` down to `v`. -/
theorem pvf_exists_child (T : RTree) :
    ∀ v ∈ T.V, ∀ u ∈ T.anc v, u ≠ v → ∃ w ∈ T.anc v, w ≠ 0 ∧ T.par w = u := by
  refine T.induction_V (P := fun v => ∀ u ∈ T.anc v, u ≠ v →
    ∃ w ∈ T.anc v, w ≠ 0 ∧ T.par w = u) ?_ ?_
  · intro u hu hne
    rw [T.anc_zero, Finset.mem_singleton] at hu
    exact absurd hu hne
  · intro v hv hv0 ih u hu hne
    rw [T.anc_eq_insert hv hv0, Finset.mem_insert] at hu
    have hu' := hu.resolve_left hne
    by_cases hup : u = T.par v
    · exact ⟨v, T.mem_anc_self v, hv0, hup.symm⟩
    · obtain ⟨w, hw, hw0, hwu⟩ := ih u hu' hup
      refine ⟨w, ?_, hw0, hwu⟩
      rw [T.anc_eq_insert hv hv0]
      exact Finset.mem_insert_of_mem hw

/-- Two children of a vertex with exactly one child coincide. -/
theorem pvf_child_unique (T : RTree) {u c c' : ℕ} (hu : T.nChild u = 1) (hc : c ∈ T.V)
    (hc0 : c ≠ 0) (hcu : T.par c = u) (hc' : c' ∈ T.V) (hc0' : c' ≠ 0) (hcu' : T.par c' = u) :
    c = c' := by
  have h1 : (T.V.filter fun x => x ≠ 0 ∧ T.par x = u).card ≤ 1 := hu.le
  exact Finset.card_le_one.1 h1 c (Finset.mem_filter.2 ⟨hc, hc0, hcu⟩) c'
    (Finset.mem_filter.2 ⟨hc', hc0', hcu'⟩)

/-! ### Good origins -/

theorem goodOrigin_spec {n : ℕ} {b : ℕ → ℤ} {u : ℕ} (hu : u ∈ goodOrigins n b) :
    u ≠ 0 ∧ u ∈ (lineTree n b).V ∧ u + 1 ∈ (lineTree n b).V ∧
      (lineTree n b).par (u + 1) = u ∧ IsGoodEdge n b (u + 1) ∧ (lineTree n b).nChild u = 1 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨hcE, hg⟩ := Finset.mem_filter.1 hc
  obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hcE
  have huV := (lineTree n b).par_mem c hcV hc0
  have hlt := (lineTree n b).par_lt c hcV hc0
  have hcn := (mem_lineTree_V.1 hcV).1
  have hfu := (mem_lineTree_V.1 huV).2
  have hfv : firstVisit b ((lineTree n b).par c + 1) = (lineTree n b).par c + 1 := by
    by_contra hne
    have hret : (lineTree n b).par c ∈ returnSteps n b :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hne⟩
    have hrv : firstVisit b ((lineTree n b).par c) ∈ returnVerts n b := by
      unfold returnVerts
      exact Finset.mem_biUnion.2 ⟨_, hret, Finset.mem_insert_self _ _⟩
    rw [hfu] at hrv
    exact hg.2.2.2.1 hrv
  have hu1V : (lineTree n b).par c + 1 ∈ (lineTree n b).V :=
    mem_lineTree_V.2 ⟨by omega, hfv⟩
  have hpar : (lineTree n b).par ((lineTree n b).par c + 1) = (lineTree n b).par c := by
    rw [lineTree_par (t := (lineTree n b).par c + 1), Nat.add_sub_cancel, hfu]
  have hceq : c = (lineTree n b).par c + 1 :=
    pvf_child_unique _ hg.1 hcV hc0 rfl hu1V (by omega) hpar
  refine ⟨hg.2.2.1, huV, hu1V, hpar, ?_, hg.1⟩
  rw [← hceq]
  exact hg

/-- Distinct good edges have distinct origins. -/
theorem card_goodOrigins (n : ℕ) (b : ℕ → ℤ) :
    (goodOrigins n b).card = (((lineTree n b).V.erase 0).filter (IsGoodEdge n b)).card := by
  unfold goodOrigins
  apply Finset.card_image_of_injOn
  intro c hc c' hc' h
  obtain ⟨hcE, hg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
  obtain ⟨hcE', -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hc')
  obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hcE
  obtain ⟨hc0', hcV'⟩ := Finset.mem_erase.1 hcE'
  exact pvf_child_unique _ hg.1 hcV hc0 rfl hcV' hc0' h.symm

/-! ### Charged cutoffs -/

/-- The charged cutoffs are `r + |U|` distinct pairs. -/
theorem card_chargeSet {n : ℕ} {b : ℕ → ℤ} {U : Finset ℕ} (hU : U ⊆ goodOrigins n b) :
    (chargeSet n b U).card = (returnSteps n b).card + U.card := by
  unfold chargeSet
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun i j h =>
      (Prod.ext_iff.1 h).1), Finset.card_image_of_injective _ (fun i j h =>
      (Prod.ext_iff.1 h).2)]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨u, hu, h⟩ := Finset.mem_image.1 hx'
  have h1 := (Prod.ext_iff.1 h).1
  have h2 := (Prod.ext_iff.1 h).2
  simp only at h1 h2
  have hu0 := (goodOrigin_spec (hU hu)).1
  omega

theorem chargeSet_spec {n : ℕ} {b : ℕ → ℤ} {U : Finset ℕ} (hU : U ⊆ goodOrigins n b) :
    ∀ c ∈ chargeSet n b U, c.1 < n ∧ (c.2 = c.1 ∨ c.2 = c.1 + 1) := by
  intro c hc
  unfold chargeSet at hc
  rcases Finset.mem_union.1 hc with hc | hc
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨Finset.mem_range.1 (Finset.mem_filter.1 hi).1, Or.inl rfl⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hu0, -, hu1V, -⟩ := goodOrigin_spec (hU hu)
    have hu1n := (mem_lineTree_V.1 hu1V).1
    refine ⟨by simp only; omega, Or.inr ?_⟩
    simp only
    omega

/-! ### Pivots and charged origins -/

theorem pivots_subset (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) :
    pivots B n lab b ⊆ goodOrigins n b :=
  Finset.filter_subset _ _

theorem chargedSet_subset (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) :
    chargedSet B n lab b ⊆ goodOrigins n b :=
  Finset.sdiff_subset

/-- For the charged good origins, no core prime has a single component with top in `U`. -/
theorem tops_ne_of_chargedSet {B : ℝ} {n : ℕ} {lab : ℕ → ℕ} {b : ℕ → ℤ} {p : ℕ}
    (hp : p ∈ coreBand B) {u : ℕ} (hu : u ∈ chargedSet B n lab b) :
    tops (lineTree n b) (treeOcc (lineTree n b) lab p) ≠ {u} := by
  intro h
  obtain ⟨hug, hup⟩ := Finset.mem_sdiff.1 hu
  exact hup (Finset.mem_filter.2 ⟨hug, p, hp, h⟩)

/-! ### One-component occurrence sets -/

theorem comp_eq_insert_of_tops {T : RTree} {o : Finset ℕ} {u : ℕ} (h : tops T o = {u}) :
    comp T o u = insert u o := by
  unfold comp
  congr 1
  exact Finset.filter_true_of_mem fun c hc => pvf_compTop_of_tops h hc

/-- A one-component occurrence set with top a good origin `u` contains the edge `u → u + 1`. -/
theorem succ_mem_of_tops_eq {n : ℕ} {b : ℕ → ℤ} {u : ℕ} (hu : u ∈ goodOrigins n b)
    {o : Finset ℕ} (ho : o ⊆ (lineTree n b).V.erase 0) (h : tops (lineTree n b) o = {u}) :
    u + 1 ∈ o := by
  obtain ⟨hu0, huV, hu1V, hpar1, -, hnc⟩ := goodOrigin_spec hu
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 (pvf_ne_empty_of_tops h)
  have hct := pvf_compTop_of_tops h hc
  obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 (ho hc)
  have hmem := pvf_compTop_mem (lineTree n b) o c
  rw [hct, Finset.mem_insert] at hmem
  obtain ⟨huc, huo⟩ := Finset.mem_filter.1 (hmem.resolve_left hu0)
  have hne : u ≠ c := fun he => huo (he ▸ hc)
  obtain ⟨w, hw, hw0, hwu⟩ := pvf_exists_child _ c hcV u huc hne
  have hwV := (lineTree n b).mem_V_of_mem_anc hcV hw
  have hw1 : w = u + 1 := pvf_child_unique _ hnc hwV hw0 hwu hu1V (by omega) hpar1
  by_contra hno
  rw [← hw1] at hno
  have hle := pvf_le_compTop (lineTree n b) o hw hno
  rw [hct] at hle
  have hlt := (lineTree n b).par_lt w hwV hw0
  omega

/-- If a component with top `u'` contains the edge `u → u + 1` (`u` a good origin, `u' ≠ u`),
then `u'` is a strict ancestor of `u`. -/
theorem depth_lt_of_tops_eq {n : ℕ} {b : ℕ → ℤ} {u u' : ℕ} (hu : u ∈ goodOrigins n b)
    (hne : u' ≠ u) {o : Finset ℕ} (ho : o ⊆ (lineTree n b).V.erase 0)
    (h : tops (lineTree n b) o = {u'}) (hmem : u + 1 ∈ o) :
    (lineTree n b).depth u' < (lineTree n b).depth u := by
  obtain ⟨-, huV, hu1V, hpar1, -, -⟩ := goodOrigin_spec hu
  have hct := pvf_compTop_of_tops h hmem
  have hm := pvf_compTop_mem (lineTree n b) o (u + 1)
  rw [hct] at hm
  have h0o : (0 : ℕ) ∉ o := fun h0 => (Finset.mem_erase.1 (ho h0)).1 rfl
  have hanc : u' ∈ (lineTree n b).anc (u + 1) ∧ u' ∉ o := by
    rcases Finset.mem_insert.1 hm with h' | h'
    · rw [h']; exact ⟨(lineTree n b).zero_mem_anc hu1V, h0o⟩
    · exact Finset.mem_filter.1 h'
  have hne1 : u' ≠ u + 1 := fun he => hanc.2 (he ▸ hmem)
  have hu'u : u' ∈ (lineTree n b).anc u := by
    have h1 := hanc.1
    rw [(lineTree n b).anc_eq_insert hu1V (by omega), hpar1, Finset.mem_insert] at h1
    exact h1.resolve_left hne1
  have hu'V := (lineTree n b).mem_V_of_mem_anc huV hu'u
  have hsub := (lineTree n b).anc_subset_of_mem huV hu'u
  have hnot : u ∉ (lineTree n b).anc u' := fun h2 =>
    hne ((lineTree n b).anc_antisymm hu'V huV hu'u h2)
  have hss : (lineTree n b).anc u' ⊂ (lineTree n b).anc u :=
    (Finset.ssubset_iff_of_subset hsub).2 ⟨u, (lineTree n b).mem_anc_self u, hnot⟩
  have hcard := Finset.card_lt_card hss
  rw [RTree.card_anc, RTree.card_anc] at hcard
  omega

/-! ### Nonnegativity of the weights -/

theorem uW_nonneg (T : RTree) (B : ℝ) (p : ℕ) (Q : Finset ℕ) : 0 ≤ uW T B p Q := by
  unfold uW RTree.subtreeWeight
  exact mul_nonneg (pow_nonneg (oaiAa_pos B p).le _)
    (Finset.prod_nonneg fun v _ => pow_nonneg (oaiBeta_pos B p).le _)

theorem fTag_nonneg (T : RTree) (B : ℝ) {lam : ℝ} (hlam : 0 < lam) (p : ℕ) (Q : Finset ℕ) :
    0 ≤ fTag T B lam p Q := by
  unfold fTag
  exact add_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (uW_nonneg T B p Q)) hlam.le)
    (pow_nonneg (inv_nonneg.2 hlam.le) _)

theorem pvf_uTil_nonneg (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ) (p : ℕ) (o : Finset ℕ)
    (t : ℕ) : 0 ≤ uTil n b B U p o t := by
  have hW := uW_nonneg (lineTree n b) B p (insert t o)
  have hθ : (0 : ℝ) ≤ oaiTheta := by unfold oaiTheta; norm_num
  unfold uTil
  split_ifs
  · exact le_rfl
  · exact hW
  · linarith
  · linarith
  · exact hW

theorem optW_nonneg (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ) {lam : ℝ} (hlam : 0 < lam)
    (p : ℕ) (o : Finset ℕ) : 0 ≤ optW n b B U lam p o := by
  unfold optW
  split_ifs with h0 h1
  · exact zero_le_one
  · refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun t _ => pvf_uTil_nonneg n b B U p o t
    · exact Finset.prod_nonneg fun t _ => fTag_nonneg _ B hlam p _
  · refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (add_nonneg le_rfl ?_)
    exact Finset.prod_nonneg fun t _ => fTag_nonneg _ B hlam p _

/-! ### The weight of a pivot component -/

/-- The weight of a pivot component (core parameters). -/
def pivW (T : RTree) (lam : ℝ) (u : ℕ) (Q : Finset ℕ) : ℝ :=
  T.subtreeWeight oaiA (1 + oaiA)⁻¹ (insert u Q) +
    (Real.exp oaiKappa * T.subtreeWeight oaiA (1 + oaiA)⁻¹ (insert u Q) / lam +
      lam⁻¹ ^ ((insert u Q).card - 1))

theorem pivW_eq {T : RTree} {B : ℝ} {p : ℕ} (hp : p ∈ coreBand B) (lam : ℝ) (u : ℕ)
    (Q : Finset ℕ) : pivW T lam u Q = uW T B p (insert u Q) + fTag T B lam p (insert u Q) := by
  simp only [pivW, uW, fTag, oaiAa, oaiBeta, hp, ↓reduceIte]

/-- The primewise weight of a core prime whose occurrence set has a single component, with
top `u ∉ U`. -/
theorem optW_of_tops_eq {n : ℕ} {b : ℕ → ℤ} {B : ℝ} {U : Finset ℕ} {lam : ℝ} {p : ℕ}
    (hp : p ∈ coreBand B) {o : Finset ℕ} {u : ℕ} (h : tops (lineTree n b) o = {u})
    (hu : u ∉ U) :
    optW n b B U lam p o = (p : ℝ)⁻¹ * pivW (lineTree n b) lam u o := by
  have hne := pvf_ne_empty_of_tops h
  rw [pivW_eq hp lam u o]
  unfold optW
  simp only [hne, ↓reduceIte, h, Finset.card_singleton, Finset.sum_singleton,
    Finset.prod_singleton, comp_eq_insert_of_tops h, uTil, hp, hu]

/-! ### The window condition -/

/-- The window condition of OAI Lemma 16.5 in the form of the abstract pivot lemma. -/
theorem core_window_le :
    ∀ᶠ B : ℝ in Filter.atTop, ∀ (H τ : ℝ), 1 ≤ τ → τ ≤ 2 → 0 < H → ∀ X : ℝ, 1 ≤ X →
      ∑ p ∈ (coreBand B).filter (fun p : ℕ => H < (p : ℝ) * X ∧ (p : ℝ) * X ≤ τ * H),
        ((p : ℝ))⁻¹ ≤ 6 / B ^ (1 - oaiEta) := by
  filter_upwards [sum_inv_core_window_le] with B hB
  intro H τ hτ1 hτ2 _ X hX
  have hX0 : 0 < X := by linarith
  refine hB (H / X) τ hτ1 hτ2 _ fun p hp => ?_
  obtain ⟨hpC, h1, h2⟩ := Finset.mem_filter.1 hp
  refine ⟨hpC, ?_, ?_⟩
  · rw [div_lt_iff₀ hX0]; exact h1
  · rw [← mul_div_assoc, le_div_iff₀ hX0]; exact h2

end

end GelfondSarnak.Morphic
