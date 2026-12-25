import GelfondSarnak.Morphic.OAIGapSpec

/-!
# Connected activity on blocks: the deterministic part of OAI Lemma 14.3

OAI, proof of Lemma 14.3: "Cut every tree edge having an unlit fixed occurrence. ... In the
remaining forest a gap for `p` is a path of length at most `L` with active endpoints and at least
one interior vertex, all interior vertices being inactive, for a fixed tree prime `p`. Such a gap
has no `p`-edge ... Every gap contains a nonfixed prime label. ... Any two active vertices in a
block have their joining path inside that block. An inactive portion on it would give a surviving
short gap, impossible after the cuts. Thus activity is connected or empty on each block."

For the line with signs `sg`, labels `lab`, offsets `b = pathOff h sg lab` and first-visit tree
`T = lineTree n b`, a residue point `x` and a set `F` of fixed primes:

* `actSet p x`: the active vertices `{v : p ∣ x + b(v)}`; `cutEdges F x`: tree edges whose step
  carries an unlit fixed prime; `IsGap`: gaps in the cut forest.
* `gap_no_p_edge`: a gap has no `p`-edge; `gap_has_nonfixed`: if no primitive specification
  supported on `F` qualifies at a tree vertex, every gap carries a nonfixed prime (via
  `exists_primitive_of_gap`, i.e. Lemma 13.2).
* `joined_of_blockRoot`: with block roots containing the anchors, the cut edges and a set `H`
  meeting every gap, two active vertices in one block are joined inside the active set;
  `nComp_actSet_le`: `M · #components ≤ |V| + M (1 + |cut| + |H|)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

variable (h n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)

/-- The active vertices of `p` at `x`. -/
def actSet (p : ℕ) (x : ℤ) : Finset ℕ :=
  (lineTree n (pathOff h sg lab)).V.filter fun v => (p : ℤ) ∣ x + pathOff h sg lab v

/-- The cut edges: tree edges `c` whose step `c − 1` carries an unlit fixed prime. -/
def cutEdges (F : Finset ℕ) (x : ℤ) : Finset ℕ :=
  ((lineTree n (pathOff h sg lab)).V.erase 0).filter fun c =>
    ∃ q ∈ F, q ∣ lab (c - 1) ∧ ¬ (q : ℤ) ∣ x + pathOff h sg lab (c - 1)

/-- A gap for `p` in the cut forest. -/
def IsGap (F : Finset ℕ) (L p : ℕ) (x : ℤ) (u v : ℕ) : Prop :=
  u ∈ actSet h n sg lab p x ∧ v ∈ actSet h n sg lab p x ∧
    (∃ z ∈ (lineTree n (pathOff h sg lab)).pathV u v, z ≠ u ∧ z ≠ v) ∧
    (∀ z ∈ (lineTree n (pathOff h sg lab)).pathV u v, z ≠ u → z ≠ v →
      z ∉ actSet h n sg lab p x) ∧
    ((lineTree n (pathOff h sg lab)).pathE u v).card ≤ L ∧
    Disjoint ((lineTree n (pathOff h sg lab)).pathE u v) (cutEdges h n sg lab F x)

variable {h n sg lab}

theorem actSet_subset (p : ℕ) (x : ℤ) : actSet h n sg lab p x ⊆ (lineTree n (pathOff h sg lab)).V :=
  Finset.filter_subset _ _

/-- The path between a vertex and its parent has no other vertex. -/
theorem RTree.mem_pathV_par (T : RTree) {c z : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0)
    (hz : z ∈ T.pathV c (T.par c)) : z = c ∨ z = T.par c := by
  have hpc := T.par_mem c hc hc0
  obtain ⟨hzV, h1, h2⟩ := (T.mem_pathV_iff hc hpc).1 hz
  have hins := T.anc_eq_insert hc hc0
  have hsub : T.anc (T.par c) ⊆ T.anc c := T.anc_subset_of_mem hc (T.par_mem_anc hc hc0)
  rw [Finset.inter_eq_right.2 hsub] at h1
  rw [Finset.union_eq_left.2 hsub] at h2
  by_cases hcz : c ∈ T.anc z
  · left
    have : T.anc z = T.anc c := by
      apply le_antisymm h2
      rw [hins]
      exact Finset.insert_subset hcz h1
    exact (T.anc_eq_anc_iff hzV hc).1 this
  · right
    have : T.anc z = T.anc (T.par c) := by
      apply le_antisymm _ h1
      intro w hw
      have := h2 hw
      rw [hins] at this
      rcases Finset.mem_insert.1 this with rfl | h
      · exact absurd hw hcz
      · exact h
    exact (T.anc_eq_anc_iff hzV hpc).1 this

/-- The parent of `c` has offset `b(c − 1)`, and `b(c) = b(c − 1) ± h e_{c−1}`. -/
theorem dvd_off_child {q : ℕ} {x : ℤ} {c : ℕ} (hc0 : c ≠ 0) (hq : q ∣ lab (c - 1))
    (hlit : (q : ℤ) ∣ x + pathOff h sg lab (c - 1)) : (q : ℤ) ∣ x + pathOff h sg lab c := by
  have hst := lineTree_step (h := h) (sg := sg) (lab := lab) hc0
  rw [Nat.pred_eq_sub_one] at hst
  have : x + pathOff h sg lab c =
      x + pathOff h sg lab (c - 1) + oaiSgn (sg (c - 1)) * (h : ℤ) * (lab (c - 1) : ℤ) := by
    rw [← hst]; ring
  rw [this]
  exact dvd_add hlit (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hq) _)

/-- A gap has no `p`-edge. -/
theorem gap_no_p_edge {F : Finset ℕ} {L p : ℕ} {x : ℤ} {u v : ℕ} (hpF : p ∈ F)
    (hg : IsGap h n sg lab F L p x u v) :
    ∀ c ∈ (lineTree n (pathOff h sg lab)).pathE u v, ¬ p ∣ lab (c - 1) := by
  set T := lineTree n (pathOff h sg lab) with hT
  obtain ⟨hu, hv, ⟨z, hz, hzu, hzv⟩, hint, -, hcut⟩ := hg
  have huV := actSet_subset p x hu
  have hvV := actSet_subset p x hv
  intro c hc hpc
  have hcV := T.pathE_subset_V huV hvV hc
  have hc0 : c ≠ 0 := fun h0 => T.zero_not_mem_pathE huV hvV (h0 ▸ hc)
  -- the occurrence of `p` at step `c − 1` is lit, since `c` is not cut
  have hlit : (p : ℤ) ∣ x + pathOff h sg lab (c - 1) := by
    by_contra hun
    have : c ∈ cutEdges h n sg lab F x :=
      Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hc0, hcV⟩, p, hpF, hpc, hun⟩
    exact Finset.disjoint_left.1 hcut hc this
  have hpar : (p : ℤ) ∣ x + pathOff h sg lab (T.par c) := by
    rw [hT, lineTree_par_off]; exact hlit
  have hchild := dvd_off_child hc0 hpc hlit
  have hcP : c ∈ T.pathV u v := Finset.mem_insert_of_mem hc
  have hpP : T.par c ∈ T.pathV u v := T.par_mem_pathV huV hvV hc
  have hcA : c ∈ actSet h n sg lab p x := Finset.mem_filter.2 ⟨hcV, hchild⟩
  have hpA : T.par c ∈ actSet h n sg lab p x :=
    Finset.mem_filter.2 ⟨T.par_mem c hcV hc0, hpar⟩
  -- both endpoints are active, so both are ends of the gap, and the gap is the edge itself
  have hcend : c = u ∨ c = v := by
    by_contra hne; push Not at hne; exact hint c hcP hne.1 hne.2 hcA
  have hpend : T.par c = u ∨ T.par c = v := by
    by_contra hne; push Not at hne; exact hint _ hpP hne.1 hne.2 hpA
  have hne : c ≠ T.par c := fun he => T.par_not_mem_self hcV hc0 (he ▸ T.mem_anc_self c)
  have hzP : z ∈ T.pathV c (T.par c) := by
    rcases hcend with rfl | rfl <;> rcases hpend with h2 | h2
    · exact absurd h2.symm hne
    · rw [h2]; exact hz
    · rw [h2, T.pathV_comm]; exact hz
    · exact absurd h2.symm hne
  rcases T.mem_pathV_par hcV hc0 hzP with rfl | rfl
  · rcases hcend with rfl | rfl
    · exact hzu rfl
    · exact hzv rfl
  · rcases hpend with h2 | h2
    · exact hzu h2
    · exact hzv h2

/-- A squarefree number divides an integer that all its prime factors divide. -/
theorem dvd_of_primeFactors_dvd {d : ℕ} (hd : Squarefree d) {y : ℤ}
    (hy : ∀ q ∈ d.primeFactors, (q : ℤ) ∣ y) : (d : ℤ) ∣ y := by
  rw [Int.natCast_dvd]
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  refine Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime)
    fun q hq => ?_
  exact Int.natCast_dvd.1 (hy q hq)

/-- OAI, proof of Lemma 14.3: "Every gap contains a nonfixed prime label." -/
theorem gap_has_nonfixed {B : ℝ} {L : ℕ} {D : Finset ℕ} (hD : ∀ i < n, lab i ∈ D)
    (hsq : ∀ d ∈ D, Squarefree d) {F : Finset ℕ} {p : ℕ} {x : ℤ} (hpF : p ∈ F)
    (hpS : p ∈ bandSet B)
    (hZ : ∀ τ : PathSpec, τ.Valid h B L D → τ.Primitive h B L D → τ.supp ⊆ F →
      ∀ w ∈ (lineTree n (pathOff h sg lab)).V, ¬ τ.Qual h (x + pathOff h sg lab w))
    {u v : ℕ} (hg : IsGap h n sg lab F L p x u v) :
    ∃ c ∈ (lineTree n (pathOff h sg lab)).pathE u v, ∃ q ∈ (lab (c - 1)).primeFactors, q ∉ F := by
  set T := lineTree n (pathOff h sg lab) with hT
  have hnop := gap_no_p_edge hpF hg
  obtain ⟨hu, hv, ⟨z, hz, hzu, hzv⟩, -, hL, hcut⟩ := hg
  have huV := actSet_subset p x hu
  have hvV := actSet_subset p x hv
  by_contra hall
  push Not at hall
  have huv : u ≠ v := by
    rintro rfl
    rw [T.pathV_self huV] at hz
    exact hzu (Finset.mem_singleton.1 hz)
  -- every edge label on the path is lit
  have hlit : ∀ c ∈ T.pathE u v, (lab (c - 1) : ℤ) ∣ x + pathOff h sg lab (c - 1) := by
    intro c hc
    have hcV := T.pathE_subset_V huV hvV hc
    have hc0 : c ≠ 0 := fun h0 => T.zero_not_mem_pathE huV hvV (h0 ▸ hc)
    have hcn : c - 1 < n := by
      have := (mem_lineTree_V (n := n) (b := pathOff h sg lab)).1 hcV
      omega
    refine dvd_of_primeFactors_dvd (hsq _ (hD _ hcn)) fun q hq => ?_
    by_contra hun
    have : c ∈ cutEdges h n sg lab F x :=
      Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hc0, hcV⟩, q, hall c hc q hq,
        Nat.dvd_of_mem_primeFactors hq, hun⟩
    exact Finset.disjoint_left.1 hcut hc this
  obtain ⟨τ, hτV, hτP, hτS, w, hw, hτQ⟩ := exists_primitive_of_gap (B := B) (L := L) hD huV hvV
    huv hL hpS hnop (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2 hlit
  refine hZ τ hτV hτP (hτS.trans ?_) w hw hτQ
  intro q hq
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact hpF
  · obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.1 hq
    exact hall c hc q hqc

/-- An edge whose lower endpoint is a block root never lies inside a block. -/
theorem RTree.not_mem_pathE_of_root (T : RTree) {R : Finset ℕ} (hR : 0 ∈ R) {u v c : ℕ}
    (hu : u ∈ T.V) (hv : v ∈ T.V) (huv : T.blockRoot R u = T.blockRoot R v)
    (hc : c ∈ T.pathE u v) (hcR : c ∈ R) : False := by
  have hcV := T.pathE_subset_V hu hv hc
  have hc0 : c ≠ 0 := fun h0 => T.zero_not_mem_pathE hu hv (h0 ▸ hc)
  have h1 := T.pathV_subset_block hR hu hv huv (Finset.mem_insert_of_mem hc)
  have h2 := T.pathV_subset_block hR hu hv huv (T.par_mem_pathV hu hv hc)
  exact T.blockRoot_par_ne hR hcV hc0 hcR (h2.trans h1.symm)

/-- OAI, proof of Lemma 14.3: "Any two active vertices in a block have their joining path inside
that block. An inactive portion on it would give a surviving short gap." -/
theorem joined_of_blockRoot {F : Finset ℕ} {L p : ℕ} {x : ℤ} {R H : Finset ℕ} (hR : 0 ∈ R)
    {M s : ℕ} (hM : 0 < M) (hs : s < M) (hML : 2 * M ≤ L + 2)
    (hanch : ∀ v ∈ (lineTree n (pathOff h sg lab)).V,
      (lineTree n (pathOff h sg lab)).depth v % M = s → v ∈ R)
    (hcutR : cutEdges h n sg lab F x ⊆ R) (hHR : H ⊆ R)
    (hH : ∀ u v, IsGap h n sg lab F L p x u v →
      (H ∩ (lineTree n (pathOff h sg lab)).pathE u v).Nonempty) :
    ∀ k, ∀ u ∈ actSet h n sg lab p x, ∀ v ∈ actSet h n sg lab p x,
      ((lineTree n (pathOff h sg lab)).pathE u v).card = k →
      (lineTree n (pathOff h sg lab)).blockRoot R u =
        (lineTree n (pathOff h sg lab)).blockRoot R v →
      (lineTree n (pathOff h sg lab)).Joined (actSet h n sg lab p x) u v := by
  set T := lineTree n (pathOff h sg lab) with hT
  set A := actSet h n sg lab p x with hA
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hu v hv hk huv
    have huV := actSet_subset p x hu
    have hvV := actSet_subset p x hv
    by_contra hnot
    by_cases hmid : ∃ w ∈ T.pathV u v, w ≠ u ∧ w ≠ v ∧ w ∈ A
    · obtain ⟨w, hw, hwu, hwv, hwA⟩ := hmid
      have hwV := actSet_subset p x hwA
      have hbw := T.pathV_subset_block hR huV hvV huv hw
      have h1 : (T.pathE u w).card < k := hk ▸ T.card_pathE_lt huV hvV hw hwv
      have h2 : (T.pathE w v).card < k := by
        have := T.card_pathE_lt hvV huV (by rw [T.pathV_comm]; exact hw) hwu
        rw [T.pathE_comm v w, T.pathE_comm v u] at this
        exact hk ▸ this
      have j1 := ih _ h1 u hu w hwA rfl hbw.symm
      have j2 := ih _ h2 w hwA v hv rfl (hbw.trans huv)
      exact hnot (T.joined_trans huV hwV hvV j1 j2)
    · push Not at hmid
      have hgap : IsGap h n sg lab F L p x u v := by
        refine ⟨hu, hv, ?_, fun z hz hzu hzv => hmid z hz hzu hzv, ?_, ?_⟩
        · unfold RTree.Joined at hnot
          obtain ⟨z, hz, hzA⟩ := Finset.not_subset.1 hnot
          exact ⟨z, hz, fun h1 => hzA (h1 ▸ hu), fun h1 => hzA (h1 ▸ hv)⟩
        · have := T.card_pathE_block hR hM hs hanch huV hvV huv
          show (T.pathE u v).card ≤ L
          omega
        · rw [Finset.disjoint_left]
          intro c hc hcc
          exact T.not_mem_pathE_of_root hR huV hvV huv hc (hcutR hcc)
      obtain ⟨c, hc⟩ := hH u v hgap
      exact T.not_mem_pathE_of_root hR huV hvV huv (Finset.mem_inter.1 hc).2
        (hHR (Finset.mem_inter.1 hc).1)

/-- OAI Lemma 14.3, component bound: `M · #components(V_p) ≤ |V| + M (1 + |cut| + |H|)` when `H`
meets every gap. -/
theorem nComp_actSet_le {F : Finset ℕ} {L : ℕ} {x : ℤ} {H : Finset ℕ} {M : ℕ} (hM : 0 < M)
    (hML : 2 * M ≤ L + 2) (Pfix : Finset ℕ)
    (hH : ∀ p ∈ Pfix, ∀ u v, IsGap h n sg lab F L p x u v →
      (H ∩ (lineTree n (pathOff h sg lab)).pathE u v).Nonempty) :
    ∀ p ∈ Pfix, M * (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p x) ≤
      (lineTree n (pathOff h sg lab)).V.card +
        M * (1 + (cutEdges h n sg lab F x).card + H.card) := by
  set T := lineTree n (pathOff h sg lab) with hT
  obtain ⟨s, hs, hsp⟩ := T.exists_sparse_depth_class hM
  set Anc := T.V.filter fun v => T.depth v % M = s
  set R := insert 0 (Anc ∪ cutEdges h n sg lab F x ∪ H) with hRdef
  have hR0 : 0 ∈ R := Finset.mem_insert_self _ _
  have hanch : ∀ v ∈ T.V, T.depth v % M = s → v ∈ R := fun v hv hvs =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨hv, hvs⟩)))
  have hcutR : cutEdges h n sg lab F x ⊆ R := fun c hc =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
  have hHR : H ⊆ R := fun c hc => Finset.mem_insert_of_mem (Finset.mem_union_right _ hc)
  have hRcard : R.card ≤ 1 + Anc.card + (cutEdges h n sg lab F x).card + H.card := by
    calc R.card ≤ (Anc ∪ cutEdges h n sg lab F x ∪ H).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Anc ∪ cutEdges h n sg lab F x).card + H.card + 1 := by
          have := Finset.card_union_le (Anc ∪ cutEdges h n sg lab F x) H; omega
      _ ≤ Anc.card + (cutEdges h n sg lab F x).card + H.card + 1 := by
          have := Finset.card_union_le Anc (cutEdges h n sg lab F x); omega
      _ = _ := by ring
  intro p hp
  have hcomp : T.nComp (actSet h n sg lab p x) ≤ R.card := by
    refine T.nComp_le (actSet_subset p x) R (T.blockRoot R) (fun u hu => ?_) fun u hu v hv huv => ?_
    · exact (Finset.mem_inter.1 (T.blockRoot_mem hR0 (actSet_subset p x hu))).2
    · exact joined_of_blockRoot hR0 hM hs hML hanch hcutR hHR (hH p hp) _ u hu v hv rfl huv
  calc M * T.nComp (actSet h n sg lab p x) ≤ M * R.card := Nat.mul_le_mul_left _ hcomp
    _ ≤ M * (1 + Anc.card + (cutEdges h n sg lab F x).card + H.card) :=
        Nat.mul_le_mul_left _ hRcard
    _ = M * Anc.card + M * (1 + (cutEdges h n sg lab F x).card + H.card) := by ring
    _ ≤ T.V.card + M * (1 + (cutEdges h n sg lab F x).card + H.card) := by
        have := hsp; omega

end

end GelfondSarnak.Morphic
