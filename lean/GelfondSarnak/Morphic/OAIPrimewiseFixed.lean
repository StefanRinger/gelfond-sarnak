import GelfondSarnak.Morphic.OAIPrimewise

/-!
# The primewise bound for fixed tree primes (OAI Lemma 16.4)

OAI, Section 16.3, proof of Lemma 16.4: "For a return, allocate the normalization at its origin
to that return. For a core prime its multiplier is `Aβ_C` when the prime is in the label and lit,
zero when it is in the label and unlit, and at most `max(1, β_C e^κ) = 1` otherwise. Both
`Aβ_C < 1` and `β_C e^κ < 1` follow from `A = e^{2κ}`. Center-prime return multipliers also have
absolute value at most one. ... Fixed tree primes. After removing the bounded return factors, the
core tree factors for an active component `Q` containing an edge are
`A^{|E(Q)|} ∏_{v∈V(Q)} β_C^{s(v)} = u_C(Q)`. At a charged vertex `u ∈ U`, activity in such a
component either continues through the incoming label, in which case that prime is excluded from
this charge, or begins a subtree token at `u`, which is excluded by the definition of `U`. Thus
an additional `e^κ` can occur only at an isolated active vertex there. Its normalization is
`β_C^{s(u)} e^κ = β_C e^κ ≤ 1`. Other isolated activities also contribute at most one. The
remaining bound is the product of the core subtree weights. A core tree prime has a lit
occurrence. Choose one deterministically from its tokens and retain its activity indicator.
This is one specified residue modulo `p` and supplies the factor `1/p` upon integration. For a
fixed center tree prime, the same argument gives the product of its active-subtree weights; lit
factors `1 − θ/p` are at most one, and ghost occurrences are bounded absolutely. If there is a
lit tree occurrence, retain one such residue indicator. If there is none, at least one unlit tree
occurrence supplies `θ/p ≤ 1/p` directly, without a residue restriction."

OAI, proof of Lemma 16.3: "If adjacent vertices are active for `p`, their difference `±hd` is
divisible by `p`. Since `p ∤ h`, the intervening label contains `p`. Conversely, a lit
occurrence has both endpoints active. ... For (iii), such a prime is repeated on the line and all
its occurrences are lit. If its tree token consists of a single edge, its connected active set
contains only the two endpoints of that edge. A further occurrence cannot be another tree edge,
and hence must be a return touching these endpoints. This contradicts goodness."

## Lean form

Write `b = pathOff h sg lab`, `T = lineTree n b`, `o = treeOcc T lab p` (tree edges named by
their child vertices) and `Q_t = comp T o t` for the tops `t ∈ tops T o`. For a fixed prime
`p ∈ bandSet B` with `p ∤ h` and `o ≠ ∅` (and, for a core prime, no single component with top
in `U`), `primeAvg_le_optW_fixed` bounds the primewise average `primeAvg` (Rankin weights
`λ^{−tokAt}`, charges `chFac` for core primes, list factors `listFac`) by `optW`.

The proof runs residue by residue (`a mod p`):
* Components (`pwx_comp_isSubtree`, `pwx_comp_disjoint`, `pwx_card_comp`, ...): the `Q_t` are
  disjoint subtrees with top `t` covering `o`. Activity is constant on each `Q_t`
  (`pwx_act_comp`), and a tree edge with two active ends carries `p` (`pwx_mem_of_act`), so
  distinct lit components lie in distinct components of the active set
  (`pwx_card_lit_le_nComp`).
* Departures (`pwx_locFac_eq`, `pwx_chFac_eq`): `locFac = ∏_{v∈V} G(v) · ∏_{returns} M_i`, where
  `G(v)` holds the edge factor of the incoming edge of `v` (if it carries `p`) and
  `β^{s(v) 1_{v active}}`; the charges split into return charges and charges at `U`.
* One residue (`pwx_core_full_le`, `pwx_center_abs_le`): a fully lit core prime has charged factor
  at most `∏_t e^{κ 1_{t∈U}} u_C(Q_t)`, and a core prime with an unlit occurrence has factor `0`;
  a center prime has `|locFac| ≤ ∏_{t lit} u_Z(Q_t) ∏_{t unlit} (θ/p)^{|E(Q_t)|}`.
* Tokens (`pwx_tok_ge`, `pwx_untagged`, `pwx_not_good`): a tagged residue has at least
  `#lit components + ∑_{unlit} |E(Q_t)|` tags; at an untagged residue `o` has a single component,
  which is lit, and for a center prime it is not a single good edge (Lemma 16.3(iii)).
* Residue sum (`pwx_residue_sum`): for each nonempty set `S` of components at most one residue
  has lit set `S`; the residues with `S = ∅` number at most `p` and carry the extra factor
  `θ/p ≤ 1/p`; summing over `S` gives `∏_t (e^κ u(Q_t)/λ + λ^{−|E(Q_t)|}) = ∏_t fTag(Q_t)`, and
  the untagged residue (at most one) adds `ũ_a(o)`.

Instead of retaining "one specified residue" per prime, the residues are grouped by their sets of
lit components.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-! ### Components of an edge set -/

section Components

variable (T : RTree) (o : Finset ℕ)

theorem pwx_compTop_mem (c : ℕ) :
    compTop T o c ∈ insert 0 ((T.anc c).filter fun w => w ∉ o) :=
  Finset.max'_mem _ _

theorem pwx_compTop_mem_anc {c : ℕ} (hc : c ∈ T.V) : compTop T o c ∈ T.anc c := by
  rcases Finset.mem_insert.1 (pwx_compTop_mem T o c) with h | h
  · rw [h]; exact T.zero_mem_anc hc
  · exact (Finset.mem_filter.1 h).1

theorem pwx_compTop_not_mem (ho0 : 0 ∉ o) (c : ℕ) : compTop T o c ∉ o := by
  rcases Finset.mem_insert.1 (pwx_compTop_mem T o c) with h | h
  · rw [h]; exact ho0
  · exact (Finset.mem_filter.1 h).2

theorem pwx_compTop_mem_V {c : ℕ} (hc : c ∈ T.V) : compTop T o c ∈ T.V :=
  T.mem_V_of_mem_anc hc (pwx_compTop_mem_anc T o hc)

/-- A vertex outside `o` is its own top. -/
theorem pwx_compTop_of_not_mem {c : ℕ} (hc : c ∈ T.V) (hco : c ∉ o) : compTop T o c = c := by
  apply le_antisymm
  · exact T.le_of_mem_anc hc (pwx_compTop_mem_anc T o hc)
  · exact Finset.le_max' _ c
      (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨T.mem_anc_self c, hco⟩))

/-- Through an edge of `o`, the top is inherited from the parent. -/
theorem pwx_compTop_of_mem {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) (hco : c ∈ o) :
    compTop T o c = compTop T o (T.par c) := by
  unfold compTop
  congr 2
  rw [T.anc_eq_insert hc hc0, Finset.filter_insert]
  simp [hco]

/-- If all edges from `u` up to its ancestor `w` lie in `o`, then `u` and `w` have the same
top. -/
theorem pwx_compTop_eq_of_anc {u : ℕ} (hu : u ∈ T.V) :
    ∀ w ∈ T.anc u, (∀ x ∈ T.anc u, x ∉ T.anc w → x ∈ o) → compTop T o u = compTop T o w := by
  revert hu
  refine T.induction_V (P := fun u => ∀ w ∈ T.anc u, (∀ x ∈ T.anc u, x ∉ T.anc w → x ∈ o) →
    compTop T o u = compTop T o w) ?_ ?_ u
  · intro w hw _
    rw [T.anc_zero, Finset.mem_singleton] at hw
    rw [hw]
  · intro v hv hv0 ih w hw hx
    by_cases hwv : w = v
    · rw [hwv]
    · have hvw : v ∉ T.anc w := fun h =>
        hwv (T.anc_antisymm (T.mem_V_of_mem_anc hv hw) hv hw h)
      have hvo : v ∈ o := hx v (T.mem_anc_self v) hvw
      rw [pwx_compTop_of_mem T o hv hv0 hvo]
      have hw' : w ∈ T.anc (T.par v) := by
        rw [T.anc_eq_insert hv hv0, Finset.mem_insert] at hw
        exact hw.resolve_left hwv
      refine ih w hw' fun x hx1 hx2 => hx x ?_ hx2
      rw [T.anc_eq_insert hv hv0]
      exact Finset.mem_insert_of_mem hx1

theorem pwx_mem_tops {t : ℕ} : t ∈ tops T o ↔ ∃ c ∈ o, compTop T o c = t := by
  unfold tops; rw [Finset.mem_image]

theorem pwx_mem_comp {t v : ℕ} : v ∈ comp T o t ↔ v = t ∨ (v ∈ o ∧ compTop T o v = t) := by
  unfold comp; simp only [Finset.mem_insert, Finset.mem_filter]

variable {T o}

theorem pwx_zero_not_mem (ho : o ⊆ T.V.erase 0) : 0 ∉ o := fun h =>
  (Finset.mem_erase.1 (ho h)).1 rfl

theorem pwx_mem_V_of_mem (ho : o ⊆ T.V.erase 0) {c : ℕ} (hc : c ∈ o) : c ∈ T.V :=
  Finset.mem_of_mem_erase (ho hc)

theorem pwx_ne_zero_of_mem (ho : o ⊆ T.V.erase 0) {c : ℕ} (hc : c ∈ o) : c ≠ 0 :=
  Finset.ne_of_mem_erase (ho hc)

theorem pwx_tops_not_mem (ho : o ⊆ T.V.erase 0) {t : ℕ} (ht : t ∈ tops T o) : t ∉ o := by
  obtain ⟨c, -, rfl⟩ := (pwx_mem_tops T o).1 ht
  exact pwx_compTop_not_mem T o (pwx_zero_not_mem ho) c

theorem pwx_tops_mem_V (ho : o ⊆ T.V.erase 0) {t : ℕ} (ht : t ∈ tops T o) : t ∈ T.V := by
  obtain ⟨c, hc, rfl⟩ := (pwx_mem_tops T o).1 ht
  exact pwx_compTop_mem_V T o (pwx_mem_V_of_mem ho hc)

theorem pwx_compTop_top (ho : o ⊆ T.V.erase 0) {t : ℕ} (ht : t ∈ tops T o) :
    compTop T o t = t :=
  pwx_compTop_of_not_mem T o (pwx_tops_mem_V ho ht) (pwx_tops_not_mem ho ht)

theorem pwx_compTop_mem_tops {c : ℕ} (hc : c ∈ o) : compTop T o c ∈ tops T o :=
  (pwx_mem_tops T o).2 ⟨c, hc, rfl⟩

theorem pwx_mem_comp_self (t : ℕ) : t ∈ comp T o t := Finset.mem_insert_self _ _

theorem pwx_mem_comp_compTop {c : ℕ} (hc : c ∈ o) : c ∈ comp T o (compTop T o c) :=
  (pwx_mem_comp T o).2 (Or.inr ⟨hc, rfl⟩)

theorem pwx_compTop_of_mem_comp (ho : o ⊆ T.V.erase 0) {t v : ℕ} (ht : t ∈ tops T o)
    (hv : v ∈ comp T o t) : compTop T o v = t := by
  rcases (pwx_mem_comp T o).1 hv with rfl | ⟨-, h⟩
  · exact pwx_compTop_top ho ht
  · exact h

theorem pwx_mem_of_mem_comp {t v : ℕ} (hv : v ∈ comp T o t) (hvt : v ≠ t) : v ∈ o := by
  rcases (pwx_mem_comp T o).1 hv with rfl | ⟨h, -⟩
  · exact absurd rfl hvt
  · exact h

theorem pwx_comp_subset_V (ho : o ⊆ T.V.erase 0) {t : ℕ} (ht : t ∈ tops T o) :
    comp T o t ⊆ T.V := by
  intro v hv
  rcases (pwx_mem_comp T o).1 hv with rfl | ⟨h, -⟩
  · exact pwx_tops_mem_V ho ht
  · exact pwx_mem_V_of_mem ho h

/-- Components with different tops are disjoint. -/
theorem pwx_comp_disjoint (ho : o ⊆ T.V.erase 0) {t t' : ℕ} (ht : t ∈ tops T o)
    (ht' : t' ∈ tops T o) (hne : t ≠ t') : Disjoint (comp T o t) (comp T o t') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact hne ((pwx_compTop_of_mem_comp ho ht hv).symm.trans (pwx_compTop_of_mem_comp ho ht' hv'))

theorem pwx_comp_erase (ho : o ⊆ T.V.erase 0) {t : ℕ} (ht : t ∈ tops T o) :
    (comp T o t).erase t = o.filter fun c => compTop T o c = t := by
  unfold comp
  rw [Finset.erase_insert]
  intro h
  exact pwx_tops_not_mem ho ht (Finset.mem_filter.1 h).1

/-- `|E(Q_t)| = |Q_t| − 1` is the number of edges of `o` with top `t`. -/
theorem pwx_card_comp (ho : o ⊆ T.V.erase 0) {t : ℕ} (ht : t ∈ tops T o) :
    (comp T o t).card - 1 = (o.filter fun c => compTop T o c = t).card := by
  rw [← pwx_comp_erase ho ht, Finset.card_erase_of_mem (pwx_mem_comp_self t)]

/-- OAI §16: the component `Q_t` of the occurrence set is a subtree with top `t`. -/
theorem pwx_comp_isSubtree (ho : o ⊆ T.V.erase 0) {t : ℕ} (ht : t ∈ tops T o) :
    T.IsSubtree (comp T o t) t := by
  refine ⟨pwx_mem_comp_self t, pwx_comp_subset_V ho ht, fun v hv hvt => ?_⟩
  have hvo := pwx_mem_of_mem_comp hv hvt
  have hvV := pwx_mem_V_of_mem ho hvo
  have hv0 := pwx_ne_zero_of_mem ho hvo
  refine ⟨hv0, ?_⟩
  have htop := pwx_compTop_of_mem_comp ho ht hv
  rw [pwx_compTop_of_mem T o hvV hv0 hvo] at htop
  by_cases hpo : T.par v ∈ o
  · exact (pwx_mem_comp T o).2 (Or.inr ⟨hpo, htop⟩)
  · rw [pwx_compTop_of_not_mem T o (T.par_mem v hvV hv0) hpo] at htop
    rw [htop]; exact pwx_mem_comp_self t

/-- The edge set `o` is covered by its components. -/
theorem pwx_subset_biUnion_comp (o' : Finset ℕ) (ho' : o' ⊆ o) :
    o' ⊆ (tops T o).biUnion (comp T o) := by
  intro c hc
  exact Finset.mem_biUnion.2 ⟨_, pwx_compTop_mem_tops (ho' hc), pwx_mem_comp_compTop (ho' hc)⟩

theorem pwx_comp_eq_of_tops_eq {t : ℕ} (h1 : tops T o = {t}) :
    comp T o t = insert t o := by
  unfold comp
  congr 1
  refine Finset.filter_true_of_mem fun c hc => ?_
  have := pwx_compTop_mem_tops (T := T) hc
  rw [h1] at this
  exact Finset.mem_singleton.1 this

theorem pwx_tops_nonempty {c : ℕ} (hc : c ∈ o) : (tops T o).Nonempty :=
  ⟨_, pwx_compTop_mem_tops hc⟩

end Components

/-! ### Activity on the first-visit tree -/

section Activity

theorem pwx_par_off (n : ℕ) (b : ℕ → ℤ) (c : ℕ) : b ((lineTree n b).par c) = b (c - 1) := by
  rw [lineTree_par, firstVisit_spec b]

theorem pwx_treeOcc_subset (T : RTree) (lab : ℕ → ℕ) (p : ℕ) : treeOcc T lab p ⊆ T.V.erase 0 :=
  Finset.filter_subset _ _

theorem pwx_mem_treeOcc {T : RTree} {lab : ℕ → ℕ} {p c : ℕ} :
    c ∈ treeOcc T lab p ↔ c ∈ T.V ∧ c ≠ 0 ∧ p ∣ lab (c - 1) := by
  unfold treeOcc; simp only [Finset.mem_filter, Finset.mem_erase]; tauto

theorem pwx_lt_of_mem_V {n : ℕ} {b : ℕ → ℤ} {c : ℕ} (hc : c ∈ (lineTree n b).V) (hc0 : c ≠ 0) :
    c - 1 < n := by
  have := (mem_lineTree_V.1 hc).1
  omega

/-- The tree step of a vertex `c ≠ 0` is an occurrence of `p` exactly when `c` is in `o`. -/
theorem pwx_sub_one_mem_occ {n : ℕ} {b : ℕ → ℤ} {lab : ℕ → ℕ} {p c : ℕ}
    (hc : c ∈ treeOcc (lineTree n b) lab p) : c - 1 ∈ occ n lab p := by
  obtain ⟨hcV, hc0, hpc⟩ := pwx_mem_treeOcc.1 hc
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (pwx_lt_of_mem_V hcV hc0), hpc⟩

theorem pwx_firstVisit_mem_V {n : ℕ} (b : ℕ → ℤ) {i : ℕ} (hi : i ≤ n) :
    firstVisit b i ∈ (lineTree n b).V :=
  mem_lineTree_V.2 ⟨(firstVisit_le b i).trans hi, firstVisit_firstVisit b i⟩

variable {h n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ}

/-- The offset step along a tree edge: `b(c) = b(c − 1) ± h e_{c−1}`. -/
theorem pwx_off_step {c : ℕ} (hc0 : c ≠ 0) :
    pathOff h sg lab c =
      pathOff h sg lab (c - 1) + oaiSgn (sg (c - 1)) * (h : ℤ) * (lab (c - 1) : ℤ) := by
  have := lineTree_step (h := h) (sg := sg) (lab := lab) hc0
  rw [Nat.pred_eq_sub_one] at this
  linarith

/-- An occurrence of `p` on the step `c − 1`: both ends are active or both are inactive. -/
theorem pwx_act_iff {p c : ℕ} (hc0 : c ≠ 0) (hpc : p ∣ lab (c - 1)) (z : ℤ) :
    (p : ℤ) ∣ z + pathOff h sg lab c ↔ (p : ℤ) ∣ z + pathOff h sg lab (c - 1) := by
  rw [pwx_off_step hc0, ← add_assoc]
  exact dvd_add_left ((Int.natCast_dvd_natCast.2 hpc).mul_left _)

/-- Since `p ∤ h`, a step without `p` never has two active ends. -/
theorem pwx_not_both {p c : ℕ} (hp : p.Prime) (hph : ¬ p ∣ h) (hc0 : c ≠ 0)
    (hpc : ¬ p ∣ lab (c - 1)) (z : ℤ) :
    ¬ ((p : ℤ) ∣ z + pathOff h sg lab c ∧ (p : ℤ) ∣ z + pathOff h sg lab (c - 1)) := by
  rintro ⟨h1, h2⟩
  have h3 : (p : ℤ) ∣ oaiSgn (sg (c - 1)) * (h : ℤ) * (lab (c - 1) : ℤ) := by
    have := dvd_sub h1 h2
    rw [pwx_off_step hc0] at this
    convert this using 1; ring
  have h4 : (p : ℤ) ∣ ((h * lab (c - 1) : ℕ) : ℤ) := by
    have := h3.mul_left (oaiSgn (sg (c - 1)))
    push_cast
    convert this using 1
    linear_combination (-(h : ℤ) * (lab (c - 1) : ℤ)) * oaiSgn_mul_self (sg (c - 1))
  rcases (Nat.Prime.dvd_mul hp).1 (Int.natCast_dvd_natCast.1 h4) with h5 | h5
  · exact hph h5
  · exact hpc h5

theorem pwx_act_par_iff {p c : ℕ} (hc : c ∈ treeOcc (lineTree n (pathOff h sg lab)) lab p)
    (z : ℤ) : (p : ℤ) ∣ z + pathOff h sg lab c ↔
      (p : ℤ) ∣ z + pathOff h sg lab ((lineTree n (pathOff h sg lab)).par c) := by
  obtain ⟨-, hc0, hpc⟩ := pwx_mem_treeOcc.1 hc
  rw [pwx_par_off n (pathOff h sg lab)]
  exact pwx_act_iff hc0 hpc z

/-- Along an occurrence component, activity is constant: `c` is active iff its top is. -/
theorem pwx_act_compTop {p : ℕ} (z : ℤ) {c : ℕ}
    (hc : c ∈ treeOcc (lineTree n (pathOff h sg lab)) lab p) :
    (p : ℤ) ∣ z + pathOff h sg lab c ↔ (p : ℤ) ∣ z + pathOff h sg lab
      (compTop (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p) c) := by
  set T := lineTree n (pathOff h sg lab) with hT
  set o := treeOcc T lab p with hodef
  have ho : o ⊆ T.V.erase 0 := pwx_treeOcc_subset T lab p
  have key : ∀ c ∈ T.V, c ∈ o → ((p : ℤ) ∣ z + pathOff h sg lab c ↔
      (p : ℤ) ∣ z + pathOff h sg lab (compTop T o c)) := by
    refine T.induction_V (P := fun c => c ∈ o → ((p : ℤ) ∣ z + pathOff h sg lab c ↔
      (p : ℤ) ∣ z + pathOff h sg lab (compTop T o c))) ?_ ?_
    · intro h0; exact absurd h0 (pwx_zero_not_mem ho)
    · intro v hv hv0 ih hvo
      rw [pwx_compTop_of_mem T o hv hv0 hvo, pwx_act_par_iff hvo z]
      by_cases hpo : T.par v ∈ o
      · exact ih hpo
      · rw [pwx_compTop_of_not_mem T o (T.par_mem v hv hv0) hpo]
  exact key c (pwx_mem_V_of_mem ho hc) hc

/-- A component is lit or unlit as a whole. -/
theorem pwx_act_comp {p : ℕ} (z : ℤ) {t v : ℕ}
    (ht : t ∈ tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p))
    (hv : v ∈ comp (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p) t) :
    (p : ℤ) ∣ z + pathOff h sg lab v ↔ (p : ℤ) ∣ z + pathOff h sg lab t := by
  have ho := pwx_treeOcc_subset (lineTree n (pathOff h sg lab)) lab p
  by_cases hvt : v = t
  · rw [hvt]
  · have hvo := pwx_mem_of_mem_comp hv hvt
    rw [pwx_act_compTop z hvo, pwx_compTop_of_mem_comp ho ht hv]

/-- Both ends of a tree edge are active only if the edge carries `p`. -/
theorem pwx_mem_of_act {p : ℕ} (hp : p.Prime) (hph : ¬ p ∣ h) (z : ℤ) {c : ℕ}
    (hc : c ∈ (lineTree n (pathOff h sg lab)).V) (hc0 : c ≠ 0)
    (h1 : (p : ℤ) ∣ z + pathOff h sg lab c)
    (h2 : (p : ℤ) ∣ z + pathOff h sg lab ((lineTree n (pathOff h sg lab)).par c)) :
    c ∈ treeOcc (lineTree n (pathOff h sg lab)) lab p := by
  refine pwx_mem_treeOcc.2 ⟨hc, hc0, ?_⟩
  by_contra hpc
  rw [pwx_par_off n (pathOff h sg lab)] at h2
  exact pwx_not_both hp hph hc0 hpc z ⟨h1, h2⟩

/-- Vertices joined inside the active set lie in the same occurrence component. -/
theorem pwx_compTop_eq_of_joined {p : ℕ} (hp : p.Prime) (hph : ¬ p ∣ h) (z : ℤ) {u v : ℕ}
    (hu : u ∈ actSet h n sg lab p z) (hv : v ∈ actSet h n sg lab p z)
    (hj : (lineTree n (pathOff h sg lab)).Joined (actSet h n sg lab p z) u v) :
    compTop (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) u =
      compTop (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p) v := by
  set T := lineTree n (pathOff h sg lab) with hT
  set o := treeOcc T lab p with hodef
  have huV := actSet_subset p z hu
  have hvV := actSet_subset p z hv
  have hedge : ∀ x ∈ T.pathE u v, x ∈ o := by
    intro x hx
    have hxV := T.pathE_subset_V huV hvV hx
    have hx0 : x ≠ 0 := fun h0 => T.zero_not_mem_pathE huV hvV (h0 ▸ hx)
    have h1 := hj (Finset.mem_insert_of_mem hx)
    have h2 := hj (T.par_mem_pathV huV hvV hx)
    exact pwx_mem_of_act hp hph z hxV hx0 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hl := T.lca_mem_anc huV hvV
  have hlu := (Finset.mem_inter.1 hl).1
  have hlv := (Finset.mem_inter.1 hl).2
  have e1 : compTop T o u = compTop T o (T.lca u v) := by
    refine pwx_compTop_eq_of_anc T o huV _ hlu fun x hx hxl => hedge x ?_
    have hxv : x ∉ T.anc v := fun hxv =>
      hxl (by rw [← T.anc_inter_eq huV hvV]; exact Finset.mem_inter.2 ⟨hx, hxv⟩)
    exact T.mem_pathE.2 ⟨fun _ => hxv, fun _ => hx⟩
  have e2 : compTop T o v = compTop T o (T.lca u v) := by
    refine pwx_compTop_eq_of_anc T o hvV _ hlv fun x hx hxl => hedge x ?_
    have hxu : x ∉ T.anc u := fun hxu =>
      hxl (by rw [← T.anc_inter_eq huV hvV]; exact Finset.mem_inter.2 ⟨hxu, hx⟩)
    exact T.mem_pathE.2 ⟨fun h => absurd h hxu, fun h => absurd hx h⟩
  rw [e1, e2]

/-- Distinct lit components lie in distinct components of the active set:
`#lit components ≤ nComp(V_p)`. -/
theorem pwx_card_lit_le_nComp {p : ℕ} (hp : p.Prime) (hph : ¬ p ∣ h) (z : ℤ) :
    ((tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p)).filter
      fun t => (p : ℤ) ∣ z + pathOff h sg lab t).card ≤
      (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p z) := by
  set T := lineTree n (pathOff h sg lab) with hT
  set o := treeOcc T lab p with hodef
  have ho : o ⊆ T.V.erase 0 := pwx_treeOcc_subset T lab p
  set A := actSet h n sg lab p z with hA
  have hAV : A ⊆ T.V := actSet_subset p z
  have hSA : ∀ t ∈ (tops T o).filter (fun t => (p : ℤ) ∣ z + pathOff h sg lab t), t ∈ A := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨pwx_tops_mem_V ho ht1, ht2⟩
  unfold RTree.nComp
  refine Finset.card_le_card_of_injOn (T.compRep A) (fun t ht => ?_) (fun t ht t' ht' htt => ?_)
  · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hSA t (Finset.mem_coe.1 ht)))
  · have h1 := hSA t (Finset.mem_coe.1 ht)
    have h2 := hSA t' (Finset.mem_coe.1 ht')
    have hj := T.joined_of_compRep_eq hAV h1 h2 htt
    have := pwx_compTop_eq_of_joined hp hph z h1 h2 hj
    rwa [pwx_compTop_top ho (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).1,
      pwx_compTop_top ho (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).1] at this

/-- The unlit tree occurrences: `∑_{t unlit} |E(Q_t)| ≤ #unlitOcc`. -/
theorem pwx_sum_unlit_le {p : ℕ} (z : ℤ) :
    ∑ t ∈ (tops (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p)).filter
      (fun t => ¬ (p : ℤ) ∣ z + pathOff h sg lab t),
      ((comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t).card
        - 1) ≤ (unlitOcc n lab (pathOff h sg lab) p z).card := by
  set T := lineTree n (pathOff h sg lab) with hT
  set o := treeOcc T lab p with hodef
  have ho : o ⊆ T.V.erase 0 := pwx_treeOcc_subset T lab p
  set S' := (tops T o).filter (fun t => ¬ (p : ℤ) ∣ z + pathOff h sg lab t) with hS'
  rw [Finset.sum_congr rfl fun t ht => pwx_card_comp ho (Finset.mem_filter.1 ht).1,
    ← Finset.card_biUnion]
  · refine Finset.card_le_card_of_injOn (fun c => c - 1) (fun c hc => ?_)
      (fun c hc c' hc' hcc => ?_)
    · obtain ⟨t, ht, hct⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hc)
      obtain ⟨hco, hct⟩ := Finset.mem_filter.1 hct
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
      obtain ⟨-, hc0, hpc⟩ := pwx_mem_treeOcc.1 hco
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨pwx_sub_one_mem_occ hco, ?_⟩)
      rw [← pwx_act_iff hc0 hpc z, pwx_act_compTop z hco, hct]
      exact ht2
    · obtain ⟨t, -, hct⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hc)
      obtain ⟨t', -, hct'⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hc')
      have h0 := pwx_ne_zero_of_mem ho (Finset.mem_filter.1 hct).1
      have h0' := pwx_ne_zero_of_mem ho (Finset.mem_filter.1 hct').1
      simp only at hcc
      omega
  · intro t _ t' _ htt
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc hc'
    exact htt ((Finset.mem_filter.1 hc).2.symm.trans (Finset.mem_filter.1 hc').2)

end Activity

/-! ### Tree steps and return steps -/

section Split

variable (n : ℕ) (b : ℕ → ℤ)

/-- The departures `i < n` split into the tree steps `c − 1` (`c ≠ 0` a vertex) and the return
steps. -/
theorem pwx_prod_range_split (f : ℕ → ℝ) :
    ∏ i ∈ Finset.range n, f i =
      (∏ c ∈ (lineTree n b).V.erase 0, f (c - 1)) * ∏ i ∈ returnSteps n b, f i := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun i => firstVisit b (i + 1) = i + 1)]
  congr 1
  refine Finset.prod_nbij' (fun i => i + 1) (fun c => c - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_erase.2 ⟨by omega, mem_lineTree_V.2 ⟨by
      have := Finset.mem_range.1 hi1; omega, hi2⟩⟩
  · intro c hc
    obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hc
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (pwx_lt_of_mem_V hcV hc0), ?_⟩
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hc0)]
    exact (mem_lineTree_V.1 hcV).2
  · intro i _; simp
  · intro c hc
    have := Finset.ne_of_mem_erase hc
    show c - 1 + 1 = c
    omega
  · intro i _; simp

/-- The occurrences of `p` split into the tree occurrences and the return occurrences. -/
theorem pwx_prod_occ_split (lab : ℕ → ℕ) (p : ℕ) (f : ℕ → ℝ) :
    ∏ i ∈ occ n lab p, f i =
      (∏ c ∈ treeOcc (lineTree n b) lab p, f (c - 1)) *
        ∏ i ∈ returnSteps n b, (if p ∣ lab i then f i else 1) := by
  unfold occ treeOcc
  rw [Finset.prod_filter, Finset.prod_filter, pwx_prod_range_split n b]

/-- `∏_{c ≠ 0} f(par c) = ∏_v f(v)^{s(v)}`. -/
theorem pwx_prod_par (T : RTree) (f : ℕ → ℝ) :
    ∏ c ∈ T.V.erase 0, f (T.par c) = ∏ v ∈ T.V, f v ^ T.nChild v := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := T.V.erase 0) (t := T.V) (g := T.par)
    (fun c hc => T.par_mem c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun c hc => by rw [(Finset.mem_filter.1 hc).2]),
    Finset.prod_const]
  congr 1
  unfold RTree.nChild
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

/-- The factor of a vertex `v` of a rooted tree `T` with occurrence set `o` in `locFac`: the
edge factor of its incoming edge when that edge carries `p`, and the normalizations
`β^{s(v) 1_{v active}}` of its child departures. -/
def pwxG (T : RTree) (o : Finset ℕ) (B : ℝ) (p : ℕ) (b : ℕ → ℤ) (z : ℤ) (v : ℕ) : ℝ :=
  (if v ∈ o then edgeFac B p (z + b (T.par v)) else 1) *
    (if (p : ℤ) ∣ z + b v then oaiBeta B p else 1) ^ T.nChild v

/-- The charge at a vertex `v ∈ U` (of its incoming tree edge): `e^{κ 1_{v active}}` unless the
incoming edge carries `p`. -/
def pwxK (o : Finset ℕ) (p : ℕ) (b : ℕ → ℤ) (z : ℤ) (v : ℕ) : ℝ :=
  if v ∈ o then 1 else if (p : ℤ) ∣ z + b v then Real.exp oaiKappa else 1

/-- The return multiplier of a return step `i` (without charges). -/
def pwxM (B : ℝ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (p : ℕ) (z : ℤ) (i : ℕ) : ℝ :=
  (if p ∣ lab i then edgeFac B p (z + b i) else 1) * (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1)

/-- The charge factor of a cutoff at position `j` of a step with label `lab i`. -/
def pwxC (lab : ℕ → ℕ) (b : ℕ → ℤ) (p : ℕ) (z : ℤ) (i j : ℕ) : ℝ :=
  if p ∣ lab i then 1 else if (p : ℤ) ∣ z + b j then Real.exp oaiKappa else 1

/-- The departure decomposition of `locFac`: a product over tree vertices times a product of
return multipliers. -/
theorem pwx_locFac_eq (B : ℝ) (lab : ℕ → ℕ) (p : ℕ) (z : ℤ) :
    locFac B n lab b p z = (∏ v ∈ (lineTree n b).V,
        pwxG (lineTree n b) (treeOcc (lineTree n b) lab p) B p b z v) *
      ∏ i ∈ returnSteps n b, pwxM B lab b p z i := by
  unfold locFac pwxG pwxM
  rw [pwx_prod_occ_split n b lab p, pwx_prod_range_split n b, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  have h1 : ∏ c ∈ treeOcc (lineTree n b) lab p, edgeFac B p (z + b (c - 1)) =
      ∏ v ∈ (lineTree n b).V, (if v ∈ treeOcc (lineTree n b) lab p then
        edgeFac B p (z + b ((lineTree n b).par v)) else 1) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2
      ((pwx_treeOcc_subset _ lab p).trans (Finset.erase_subset _ _))]
    exact Finset.prod_congr rfl fun c _ => by rw [pwx_par_off n b]
  have h2 : ∏ c ∈ (lineTree n b).V.erase 0, (if (p : ℤ) ∣ z + b (c - 1) then oaiBeta B p else 1) =
      ∏ v ∈ (lineTree n b).V, (if (p : ℤ) ∣ z + b v then oaiBeta B p else 1) ^
        (lineTree n b).nChild v := by
    rw [← pwx_prod_par]
    exact Finset.prod_congr rfl fun c _ => by rw [pwx_par_off n b]
  rw [h1, h2]
  ring

/-- The charges split into the return charges and the charges at `U`. -/
theorem pwx_chFac_eq (lab : ℕ → ℕ) (U : Finset ℕ) (hU0 : ∀ u ∈ U, u ≠ 0) (p : ℕ) (z : ℤ) :
    chFac lab b (chargeSet n b U) p z =
      (∏ i ∈ returnSteps n b, pwxC lab b p z i i) * ∏ u ∈ U, pwxC lab b p z (u - 1) u := by
  unfold chFac chargeSet
  rw [Finset.prod_union, Finset.prod_image, Finset.prod_image]
  · rfl
  · intro u _ u' _ huu
    simp only [Prod.mk.injEq] at huu
    exact huu.2
  · intro i _ i' _ hii
    simp only [Prod.mk.injEq] at hii
    exact hii.1
  · rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨u, hu, hui⟩ := Finset.mem_image.1 hc'
    simp only [Prod.mk.injEq] at hui
    have := hU0 u hu
    omega

/-- The charge of a vertex `u ≠ 0` of the first-visit tree, through its incoming edge. -/
theorem pwx_pwxC_eq_pwxK (lab : ℕ → ℕ) (p : ℕ) (z : ℤ) {u : ℕ} (hu : u ∈ (lineTree n b).V)
    (hu0 : u ≠ 0) : pwxC lab b p z (u - 1) u = pwxK (treeOcc (lineTree n b) lab p) p b z u := by
  unfold pwxC pwxK
  have : u ∈ treeOcc (lineTree n b) lab p ↔ p ∣ lab (u - 1) := by
    rw [pwx_mem_treeOcc]; tauto
  simp only [this]

end Split

/-! ### Numerical facts -/

section Numerics

theorem pwx_kappa_nonneg : 0 ≤ oaiKappa := by
  unfold oaiKappa oaiEta oaiEps; norm_num

theorem pwx_beta_core (B : ℝ) {p : ℕ} (hpC : p ∈ coreBand B) : oaiBeta B p = (1 + oaiA)⁻¹ := by
  simp [oaiBeta, hpC]

theorem pwx_beta_center (B : ℝ) {p : ℕ} (hpC : p ∉ coreBand B) : oaiBeta B p = 1 / 2 := by
  simp [oaiBeta, hpC]

/-- `A β_C ≤ 1`. -/
theorem pwx_A_mul_beta_le : oaiA * (1 + oaiA)⁻¹ ≤ 1 := by
  have := one_le_oaiA
  rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith

/-- `β_C e^κ ≤ 1`, since `A = e^{2κ}`. -/
theorem pwx_beta_mul_exp_le : (1 + oaiA)⁻¹ * Real.exp oaiKappa ≤ 1 := by
  have h1 : Real.exp oaiKappa ≤ oaiA := by
    unfold oaiA; exact Real.exp_le_exp.2 (by linarith [pwx_kappa_nonneg])
  have := one_le_oaiA
  rw [inv_mul_eq_div, div_le_one (by linarith)]; linarith

theorem pwx_theta_div (p : ℕ) : 0 ≤ oaiTheta / p ∧ oaiTheta / p ≤ 1 / 4 := by
  unfold oaiTheta
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact ⟨by positivity, div_le_self (by norm_num) (by exact_mod_cast hp)⟩

theorem pwx_one_le_exp : 1 ≤ Real.exp oaiKappa := Real.one_le_exp pwx_kappa_nonneg

theorem pwx_uW_nonneg (T : RTree) (B : ℝ) (p : ℕ) (Q : Finset ℕ) : 0 ≤ uW T B p Q := by
  unfold uW RTree.subtreeWeight
  exact mul_nonneg (pow_nonneg (oaiAa_pos B p).le _)
    (Finset.prod_nonneg fun v _ => pow_nonneg (oaiBeta_pos B p).le _)

theorem pwx_uTil_nonneg (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ) (p : ℕ) (o : Finset ℕ)
    (t : ℕ) : 0 ≤ uTil n b B U p o t := by
  have h1 := pwx_uW_nonneg (lineTree n b) B p (insert t o)
  have h2 : (0 : ℝ) ≤ oaiTheta := by unfold oaiTheta; norm_num
  unfold uTil
  split_ifs <;> linarith

theorem pwx_uW_core {T : RTree} {B : ℝ} {p : ℕ} (hpC : p ∈ coreBand B) (Q : Finset ℕ) :
    uW T B p Q = oaiA ^ (Q.card - 1) * ∏ v ∈ Q, ((1 + oaiA)⁻¹) ^ T.nChild v := by
  simp [uW, RTree.subtreeWeight, oaiAa, oaiBeta, hpC]

theorem pwx_uW_center {T : RTree} {B : ℝ} {p : ℕ} (hpC : p ∉ coreBand B) (Q : Finset ℕ) :
    uW T B p Q = ∏ v ∈ Q, ((1 : ℝ) / 2) ^ T.nChild v := by
  simp [uW, RTree.subtreeWeight, oaiAa, oaiBeta, hpC]

theorem pwx_betaf_mem (B : ℝ) (p : ℕ) (P : Prop) [Decidable P] :
    0 ≤ (if P then oaiBeta B p else 1) ∧ (if P then oaiBeta B p else 1) ≤ 1 := by
  split_ifs
  · exact ⟨(oaiBeta_pos B p).le, oaiBeta_le_one B p⟩
  · norm_num

theorem pwx_abs_edgeFac_center {B : ℝ} {p : ℕ} (hpC : p ∉ coreBand B) (y : ℤ) :
    |edgeFac B p y| ≤ 1 := by
  obtain ⟨h1, h2⟩ := pwx_theta_div p
  simp only [edgeFac, hpC, ↓reduceIte]
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- `∏_{v∈Q} (X 1_{v=t} + Y 1_{v≠t}) f(v) = X Y^{|Q|−1} ∏_{v∈Q} f(v)`. -/
theorem pwx_prod_ite_top {Q : Finset ℕ} {t : ℕ} (ht : t ∈ Q) (X Y : ℝ) (f : ℕ → ℝ) :
    ∏ v ∈ Q, ((if v = t then X else Y) * f v) = X * Y ^ (Q.card - 1) * ∏ v ∈ Q, f v := by
  rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase Q (fun v => if v = t then X else Y) ht]
  have : ∏ v ∈ Q.erase t, (if v = t then X else Y) = ∏ v ∈ Q.erase t, Y :=
    Finset.prod_congr rfl fun v hv => by simp [Finset.ne_of_mem_erase hv]
  rw [this, Finset.prod_const, Finset.card_erase_of_mem ht]
  simp

end Numerics

/-! ### Return multipliers -/

section Returns

variable {B : ℝ} {p : ℕ} (lab : ℕ → ℕ) (b : ℕ → ℤ) (z : ℤ)

/-- OAI: for a core prime the return multiplier, including the origin charge, is `A β_C` (lit,
in the label), `0` (unlit, in the label) or at most `max(1, β_C e^κ) = 1`. -/
theorem pwx_core_ret_mem (hpC : p ∈ coreBand B) (i : ℕ) :
    0 ≤ pwxM B lab b p z i * pwxC lab b p z i i ∧ pwxM B lab b p z i * pwxC lab b p z i i ≤ 1 := by
  have hA := one_le_oaiA
  have h1 := pwx_A_mul_beta_le
  have h2 := pwx_beta_mul_exp_le
  have hb : 0 < (1 + oaiA)⁻¹ := by positivity
  have he := Real.exp_pos oaiKappa
  unfold pwxM pwxC
  rw [pwx_beta_core B hpC]
  simp only [edgeFac, hpC, ↓reduceIte]
  split_ifs <;> constructor <;> nlinarith

/-- OAI: "Center-prime return multipliers also have absolute value at most one." -/
theorem pwx_center_ret_le (hpC : p ∉ coreBand B) (i : ℕ) : |pwxM B lab b p z i| ≤ 1 := by
  unfold pwxM
  rw [abs_mul]
  have hx : |(if p ∣ lab i then edgeFac B p (z + b i) else 1)| ≤ 1 := by
    split_ifs
    · exact pwx_abs_edgeFac_center hpC _
    · simp
  have hy := pwx_betaf_mem B p ((p : ℤ) ∣ z + b i)
  rw [abs_of_nonneg hy.1]
  exact (mul_le_mul hx hy.2 hy.1 zero_le_one).trans (by norm_num)

end Returns

/-! ### The tree factors -/

section TreeBounds

theorem pwx_mem_goodOrigins {n : ℕ} {b : ℕ → ℤ} {u : ℕ} (hu : u ∈ goodOrigins n b) :
    u ∈ (lineTree n b).V ∧ u ≠ 0 ∧ (lineTree n b).nChild u = 1 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨hcE, hg⟩ := Finset.mem_filter.1 hc
  exact ⟨(lineTree n b).par_mem c (Finset.mem_of_mem_erase hcE) (Finset.ne_of_mem_erase hcE),
    hg.2.2.1, hg.1⟩

variable {T : RTree} {o : Finset ℕ}

/-- A product over the vertices splits into the components of `o` and the remaining vertices. -/
theorem pwx_prod_V_split (ho : o ⊆ T.V.erase 0) (F : ℕ → ℝ) :
    ∏ v ∈ T.V, F v = (∏ v ∈ T.V \ (tops T o).biUnion (comp T o), F v) *
      ∏ t ∈ tops T o, ∏ v ∈ comp T o t, F v := by
  rw [← Finset.prod_biUnion (fun t ht t' ht' hne => pwx_comp_disjoint ho ht ht' hne)]
  exact (Finset.prod_sdiff (Finset.biUnion_subset.2 fun t ht => pwx_comp_subset_V ho ht)).symm

theorem pwx_par_mem_comp (ho : o ⊆ T.V.erase 0) {t v : ℕ} (ht : t ∈ tops T o)
    (hv : v ∈ comp T o t) (hvt : v ≠ t) : T.par v ∈ comp T o t :=
  ((pwx_comp_isSubtree ho ht).2.2 v hv hvt).2

/-- OAI: the core tree factors of a fully lit prime are bounded by the product of the core
subtree weights `u_C(Q_t)` of its components, times `e^κ` for a top in `U`. Isolated active
vertices contribute at most `1`, at a vertex of `U` because `β_C e^κ ≤ 1`. -/
theorem pwx_core_tree_le (ho : o ⊆ T.V.erase 0) {B : ℝ} {p : ℕ} (hpC : p ∈ coreBand B)
    (b : ℕ → ℤ) (z : ℤ) (U : Finset ℕ) (hU : ∀ u ∈ U, T.nChild u = 1)
    (hall : ∀ t ∈ tops T o, ∀ v ∈ comp T o t, (p : ℤ) ∣ z + b v) :
    ∏ v ∈ T.V, (pwxG T o B p b z v * (if v ∈ U then pwxK o p b z v else 1)) ≤
      ∏ t ∈ tops T o, ((if t ∈ U then Real.exp oaiKappa else 1) * uW T B p (comp T o t)) := by
  have hoW : o ⊆ (tops T o).biUnion (comp T o) := pwx_subset_biUnion_comp o subset_rfl
  have hA := one_le_oaiA
  have hb0 : 0 < (1 + oaiA)⁻¹ := by positivity
  have he := Real.exp_pos oaiKappa
  have hbe := pwx_beta_mul_exp_le
  rw [pwx_prod_V_split ho]
  have hrest : ∀ v ∈ T.V \ (tops T o).biUnion (comp T o),
      0 ≤ pwxG T o B p b z v * (if v ∈ U then pwxK o p b z v else 1) ∧
      pwxG T o B p b z v * (if v ∈ U then pwxK o p b z v else 1) ≤ 1 := by
    intro v hv
    have hvo : v ∉ o := fun h => (Finset.mem_sdiff.1 hv).2 (hoW h)
    have hβ := pwx_betaf_mem B p ((p : ℤ) ∣ z + b v)
    simp only [pwxG, hvo, ↓reduceIte, one_mul]
    by_cases hvU : v ∈ U
    · simp only [hvU, ↓reduceIte, pwxK, hvo]
      rw [hU v hvU, pow_one, pwx_beta_core B hpC]
      split_ifs <;> constructor <;> nlinarith
    · simp only [hvU, ↓reduceIte, mul_one]
      exact ⟨pow_nonneg hβ.1 _, pow_le_one₀ hβ.1 hβ.2⟩
  have hcomp : ∀ t ∈ tops T o, ∏ v ∈ comp T o t,
      (pwxG T o B p b z v * (if v ∈ U then pwxK o p b z v else 1)) =
      (if t ∈ U then Real.exp oaiKappa else 1) * uW T B p (comp T o t) := by
    intro t ht
    have hactt := hall t ht t (pwx_mem_comp_self t)
    have hto := pwx_tops_not_mem ho ht
    rw [pwx_uW_core hpC, ← mul_assoc, ← pwx_prod_ite_top (pwx_mem_comp_self t)]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hactv := hall t ht v hv
    by_cases hvt : v = t
    · subst hvt
      simp only [pwxG, pwxK, hto, ↓reduceIte, one_mul, hactt, pwx_beta_core B hpC]
      split_ifs <;> ring
    · have hvo := pwx_mem_of_mem_comp hv hvt
      have hpar := hall t ht _ (pwx_par_mem_comp ho ht hv hvt)
      simp only [pwxG, pwxK, hvo, ↓reduceIte, edgeFac, hpC, hpar, hvt, hactv,
        pwx_beta_core B hpC]
      split_ifs <;> ring
  rw [Finset.prod_congr rfl hcomp]
  have hnn : 0 ≤ ∏ t ∈ tops T o, ((if t ∈ U then Real.exp oaiKappa else 1) *
      uW T B p (comp T o t)) :=
    Finset.prod_nonneg fun t _ => mul_nonneg (by split_ifs <;> linarith) (pwx_uW_nonneg _ _ _ _)
  calc _ ≤ 1 * ∏ t ∈ tops T o, ((if t ∈ U then Real.exp oaiKappa else 1) *
        uW T B p (comp T o t)) :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v hv => (hrest v hv).1)
          fun v hv => (hrest v hv).2) hnn
    _ = _ := one_mul _

/-- OAI: for a fixed center prime,
`|tree factor| ≤ ∏_{t lit} u_Z(Q_t) ∏_{t unlit} (θ/p)^{|E(Q_t)|}`: lit edge factors
`1 − θ/p ∈ [0, 1]`, unlit edge factors `|−θ/p|`, other normalizations at most `1`. -/
theorem pwx_center_tree_le (ho : o ⊆ T.V.erase 0) {B : ℝ} {p : ℕ} (hpC : p ∉ coreBand B)
    (b : ℕ → ℤ) (z : ℤ)
    (hcomp : ∀ t ∈ tops T o, ∀ v ∈ comp T o t, ((p : ℤ) ∣ z + b v ↔ (p : ℤ) ∣ z + b t)) :
    |∏ v ∈ T.V, pwxG T o B p b z v| ≤
      ∏ t ∈ tops T o, (if (p : ℤ) ∣ z + b t then uW T B p (comp T o t)
        else (oaiTheta / p) ^ ((comp T o t).card - 1)) := by
  have hoW : o ⊆ (tops T o).biUnion (comp T o) := pwx_subset_biUnion_comp o subset_rfl
  obtain ⟨hθ0, hθ1⟩ := pwx_theta_div p
  rw [Finset.abs_prod, pwx_prod_V_split ho]
  have hrest : ∀ v ∈ T.V \ (tops T o).biUnion (comp T o), |pwxG T o B p b z v| ≤ 1 := by
    intro v hv
    have hvo : v ∉ o := fun h => (Finset.mem_sdiff.1 hv).2 (hoW h)
    have hβ := pwx_betaf_mem B p ((p : ℤ) ∣ z + b v)
    simp only [pwxG, hvo, ↓reduceIte, one_mul]
    rw [abs_of_nonneg (pow_nonneg hβ.1 _)]
    exact pow_le_one₀ hβ.1 hβ.2
  have hcp : ∀ t ∈ tops T o, ∏ v ∈ comp T o t, |pwxG T o B p b z v| ≤
      (if (p : ℤ) ∣ z + b t then uW T B p (comp T o t)
        else (oaiTheta / p) ^ ((comp T o t).card - 1)) := by
    intro t ht
    have hto := pwx_tops_not_mem ho ht
    by_cases hactt : (p : ℤ) ∣ z + b t
    · simp only [hactt, ↓reduceIte]
      rw [pwx_uW_center hpC]
      refine Finset.prod_le_prod₀ (fun v _ => abs_nonneg _) fun v hv => ?_
      have hactv := (hcomp t ht v hv).2 hactt
      by_cases hvt : v = t
      · subst hvt
        simp only [pwxG, hto, ↓reduceIte, one_mul, hactt, pwx_beta_center B hpC]
        rw [abs_of_nonneg (by positivity)]
      · have hvo := pwx_mem_of_mem_comp hv hvt
        have hpar := (hcomp t ht _ (pwx_par_mem_comp ho ht hv hvt)).2 hactt
        simp only [pwxG, hvo, ↓reduceIte, edgeFac, hpC, hpar, hactv, pwx_beta_center B hpC]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ T.nChild v)]
        have : |(1 : ℝ) - oaiTheta / p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (T.nChild v)]
    · simp only [hactt, ↓reduceIte]
      have hprod := pwx_prod_ite_top (pwx_mem_comp_self (T := T) (o := o) t) 1 (oaiTheta / p)
        (fun _ => 1)
      simp only [mul_one, Finset.prod_const_one, one_mul] at hprod
      rw [← hprod]
      refine Finset.prod_le_prod₀ (fun v _ => abs_nonneg _) fun v hv => ?_
      have hactv : ¬ (p : ℤ) ∣ z + b v := fun h => hactt ((hcomp t ht v hv).1 h)
      by_cases hvt : v = t
      · subst hvt
        simp [pwxG, hto, hactt]
      · have hvo := pwx_mem_of_mem_comp hv hvt
        have hpar : ¬ (p : ℤ) ∣ z + b (T.par v) := fun h =>
          hactt ((hcomp t ht _ (pwx_par_mem_comp ho ht hv hvt)).1 h)
        simp only [pwxG, hvo, ↓reduceIte, edgeFac, hpC, hpar, hactv, hvt, one_pow, mul_one,
          zero_sub, abs_neg]
        rw [abs_of_nonneg hθ0]
  have hnn : 0 ≤ ∏ t ∈ tops T o, (if (p : ℤ) ∣ z + b t then uW T B p (comp T o t)
      else (oaiTheta / p) ^ ((comp T o t).card - 1)) :=
    Finset.prod_nonneg fun t _ => by
      split_ifs
      · exact pwx_uW_nonneg _ _ _ _
      · exact pow_nonneg hθ0 _
  calc _ ≤ 1 * ∏ t ∈ tops T o, (if (p : ℤ) ∣ z + b t then uW T B p (comp T o t)
        else (oaiTheta / p) ^ ((comp T o t).card - 1)) :=
        mul_le_mul (Finset.prod_le_one₀ (fun v _ => abs_nonneg _) hrest)
          (Finset.prod_le_prod₀ (fun t _ => Finset.prod_nonneg fun v _ => abs_nonneg _) hcp)
          (Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun v _ => abs_nonneg _) zero_le_one
    _ = _ := one_mul _

end TreeBounds

/-! ### Tokens -/

section Tokens

variable {h n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ}

/-- If every tree occurrence is lit, every component is lit. -/
theorem pwx_act_top_of_all {p : ℕ} {z : ℤ}
    (hall : ∀ c ∈ treeOcc (lineTree n (pathOff h sg lab)) lab p, (p : ℤ) ∣ z + pathOff h sg lab c)
    {t : ℕ}
    (ht : t ∈ tops (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p)) :
    (p : ℤ) ∣ z + pathOff h sg lab t := by
  obtain ⟨c, hc, rfl⟩ := (pwx_mem_tops _ _).1 ht
  exact (pwx_act_compTop z hc).1 (hall c hc)

/-- No unlit occurrence: every tree occurrence is lit. -/
theorem pwx_act_of_unlit_empty {p : ℕ} {z : ℤ}
    (hun : unlitOcc n lab (pathOff h sg lab) p z = ∅) :
    ∀ c ∈ treeOcc (lineTree n (pathOff h sg lab)) lab p, (p : ℤ) ∣ z + pathOff h sg lab c := by
  intro c hc
  obtain ⟨-, hc0, hpc⟩ := pwx_mem_treeOcc.1 hc
  rw [pwx_act_iff hc0 hpc]
  by_contra hn
  have : c - 1 ∈ unlitOcc n lab (pathOff h sg lab) p z :=
    Finset.mem_filter.2 ⟨pwx_sub_one_mem_occ hc, hn⟩
  rw [hun] at this
  exact Finset.notMem_empty _ this

theorem pwx_tokAt_eq {B : ℝ} {L : Finset (ℕ × PathSpec)} {p : ℕ} (hpF : p ∈ fixedSet B n lab)
    (z : ℤ) :
    tokAt h B n sg lab L p z = tokFix h n sg lab p z + (if p ∈ listPrimes L then 1 else 0) := by
  simp [tokAt, hpF]

/-- An untagged fixed prime: at most one active component and no unlit occurrence. -/
theorem pwx_tokFix_eq_zero {p : ℕ} {z : ℤ} (h0 : tokFix h n sg lab p z = 0) :
    (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p z) ≤ 1 ∧
      unlitOcc n lab (pathOff h sg lab) p z = ∅ := by
  unfold tokFix at h0
  split_ifs at h0 with hc
  · rcases hc with hc | hc
    · omega
    · have := hc.card_pos; omega
  · simp only [not_or, not_le, Finset.not_nonempty_iff_eq_empty] at hc
    exact ⟨by omega, hc.2⟩

/-- OAI §16.2: a tagged fixed prime records one token for each active component and one for
each unlit occurrence, so the number of tags is at least `#lit components + ∑_{unlit} |E(Q_t)|`
(also when only the list tags it, since then all its components are lit and it has one). -/
theorem pwx_tok_ge {B : ℝ} {L : Finset (ℕ × PathSpec)} {p : ℕ} (hp : p.Prime) (hph : ¬ p ∣ h)
    (hpF : p ∈ fixedSet B n lab) (z : ℤ) (hne : tokAt h B n sg lab L p z ≠ 0) :
    ((tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p)).filter
      fun t => (p : ℤ) ∣ z + pathOff h sg lab t).card +
    ∑ t ∈ (tops (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p)).filter
      (fun t => ¬ (p : ℤ) ∣ z + pathOff h sg lab t),
      ((comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t).card
        - 1) ≤ tokAt h B n sg lab L p z := by
  rw [pwx_tokAt_eq hpF] at hne ⊢
  have h1 := pwx_card_lit_le_nComp (sg := sg) (lab := lab) (n := n) hp hph z
  by_cases hc : 2 ≤ (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p z) ∨
      (unlitOcc n lab (pathOff h sg lab) p z).Nonempty
  · have e : tokFix h n sg lab p z = (lineTree n (pathOff h sg lab)).nComp
        (actSet h n sg lab p z) + (unlitOcc n lab (pathOff h sg lab) p z).card := by
      simp only [tokFix, hc, ↓reduceIte]
    have h2 := pwx_sum_unlit_le (h := h) (sg := sg) (lab := lab) (n := n) (p := p) z
    split_ifs <;> omega
  · have e : tokFix h n sg lab p z = 0 := by
      simp only [tokFix, hc, ↓reduceIte]
    obtain ⟨hn1, hun⟩ := pwx_tokFix_eq_zero e
    have hall := pwx_act_of_unlit_empty hun
    rw [Finset.filter_false_of_mem fun t ht => not_not.2 (pwx_act_top_of_all hall ht),
      Finset.sum_empty, e]
    rw [e] at hne
    split_ifs at hne ⊢ <;> omega

/-- OAI §16.2: an untagged fixed prime has all its occurrences lit, at most one active
component, and its occurrence set has exactly one component (with a lit top). -/
theorem pwx_untagged {B : ℝ} {L : Finset (ℕ × PathSpec)} {p : ℕ} (hp : p.Prime)
    (hph : ¬ p ∣ h) (hpF : p ∈ fixedSet B n lab) (z : ℤ)
    (hocc : (treeOcc (lineTree n (pathOff h sg lab)) lab p).Nonempty)
    (h0 : tokAt h B n sg lab L p z = 0) :
    unlitOcc n lab (pathOff h sg lab) p z = ∅ ∧
      (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p z) ≤ 1 ∧
      ∃ t, tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) =
        {t} ∧ (p : ℤ) ∣ z + pathOff h sg lab t := by
  rw [pwx_tokAt_eq hpF] at h0
  have e : tokFix h n sg lab p z = 0 := by split_ifs at h0; omega
  obtain ⟨hn1, hun⟩ := pwx_tokFix_eq_zero e
  have hall := pwx_act_of_unlit_empty hun
  have h1 := pwx_card_lit_le_nComp (sg := sg) (lab := lab) (n := n) hp hph z
  rw [Finset.filter_true_of_mem fun t ht => pwx_act_top_of_all hall ht] at h1
  obtain ⟨c, hc⟩ := hocc
  have hpos := (pwx_tops_nonempty (T := lineTree n (pathOff h sg lab)) hc).card_pos
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (by omega :
    (tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p)).card = 1)
  exact ⟨hun, hn1, t, ht, pwx_act_top_of_all hall (by rw [ht]; exact Finset.mem_singleton_self t)⟩

/-- OAI Lemma 16.3(iii): an untagged fixed center prime cannot have a single good edge as its
token. Its other occurrences are lit return steps; their origins are active, hence in the
active component of the edge, i.e. endpoints of the edge, contradicting goodness. -/
theorem pwx_not_good {B : ℝ} {p : ℕ} (hp : p.Prime) (hph : ¬ p ∣ h) (hpC : p ∉ coreBand B)
    (hpF : p ∈ fixedSet B n lab) {z : ℤ} (hun : unlitOcc n lab (pathOff h sg lab) p z = ∅)
    (hn1 : (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p z) ≤ 1) {c : ℕ}
    (hoc : treeOcc (lineTree n (pathOff h sg lab)) lab p = {c}) :
    ¬ IsGoodEdge n (pathOff h sg lab) c := by
  intro hg
  have hco : c ∈ treeOcc (lineTree n (pathOff h sg lab)) lab p := by
    rw [hoc]; exact Finset.mem_singleton_self c
  obtain ⟨hcV, hc0, -⟩ := pwx_mem_treeOcc.1 hco
  have h2 : 2 ≤ (occ n lab p).card := ((Finset.mem_filter.1 hpF).2).resolve_left hpC
  obtain ⟨i, hi, hic⟩ := Finset.exists_mem_ne (by omega : 1 < (occ n lab p).card) (c - 1)
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  have hin := Finset.mem_range.1 hi1
  have hiR : i ∈ returnSteps n (pathOff h sg lab) := by
    refine Finset.mem_filter.2 ⟨hi1, fun hfv => hic ?_⟩
    have : i + 1 ∈ treeOcc (lineTree n (pathOff h sg lab)) lab p :=
      pwx_mem_treeOcc.2 ⟨mem_lineTree_V.2 ⟨by omega, hfv⟩, by omega, by simpa using hi2⟩
    rw [hoc, Finset.mem_singleton] at this
    omega
  have hacti : (p : ℤ) ∣ z + pathOff h sg lab i := by
    by_contra hn
    have : i ∈ unlitOcc n lab (pathOff h sg lab) p z := Finset.mem_filter.2 ⟨hi, hn⟩
    rw [hun] at this
    exact Finset.notMem_empty _ this
  have hwV := pwx_firstVisit_mem_V (n := n) (pathOff h sg lab) hin.le
  have hwA : firstVisit (pathOff h sg lab) i ∈ actSet h n sg lab p z :=
    Finset.mem_filter.2 ⟨hwV, by rw [firstVisit_spec (pathOff h sg lab)]; exact hacti⟩
  have hcA : c ∈ actSet h n sg lab p z :=
    Finset.mem_filter.2 ⟨hcV, pwx_act_of_unlit_empty hun c hco⟩
  have hrep := Finset.card_le_one.1 hn1 _ (Finset.mem_image_of_mem _ hwA) _
    (Finset.mem_image_of_mem _ hcA)
  have hj := (lineTree n (pathOff h sg lab)).joined_of_compRep_eq (actSet_subset p z) hwA hcA hrep
  have htop := pwx_compTop_eq_of_joined hp hph z hwA hcA hj
  have hpar_o : (lineTree n (pathOff h sg lab)).par c ∉
      treeOcc (lineTree n (pathOff h sg lab)) lab p := by
    rw [hoc, Finset.mem_singleton]
    exact Nat.ne_of_lt ((lineTree n (pathOff h sg lab)).par_lt c hcV hc0)
  rw [pwx_compTop_of_mem _ _ hcV hc0 hco, pwx_compTop_of_not_mem _ _
    ((lineTree n (pathOff h sg lab)).par_mem c hcV hc0) hpar_o] at htop
  have hwR : firstVisit (pathOff h sg lab) i ∈ returnVerts n (pathOff h sg lab) :=
    Finset.mem_biUnion.2 ⟨i, hiR, Finset.mem_insert_self _ _⟩
  by_cases hwc : firstVisit (pathOff h sg lab) i = c
  · exact hg.2.2.2.2 (hwc ▸ hwR)
  · have hwo : firstVisit (pathOff h sg lab) i ∉ treeOcc (lineTree n (pathOff h sg lab)) lab p := by
      rw [hoc, Finset.mem_singleton]; exact hwc
    rw [pwx_compTop_of_not_mem _ _ hwV hwo] at htop
    exact hg.2.2.2.1 (htop ▸ hwR)

end Tokens

/-! ### The sum over residues -/

/-- Two residues in `[0, p)` at which the same vertex is active coincide. -/
theorem pwx_res_unique {p a a' : ℕ} (ha : a < p) (ha' : a' < p) {y : ℤ}
    (h1 : (p : ℤ) ∣ (a : ℤ) + y) (h2 : (p : ℤ) ∣ (a' : ℤ) + y) : a = a' := by
  have h3 : (p : ℤ) ∣ (a' : ℤ) - a := by
    have := dvd_sub h2 h1; convert this using 1; ring
  have e := (Int.modEq_of_dvd h3).eq
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha')] at e
  exact_mod_cast e

/-- The residue-sum expansion. Each residue `a` with a tag is bounded by
`∏_{t∈S(a)} x_t ∏_{t∉S(a)} z_t` (times `1/p` if `S(a) = ∅`), where `S(a)` is its set of lit
components; a nonempty `S` is lit at no more than one residue. The untagged residues (at most
one) are bounded by `Y`. Then `∑_a g(a) ≤ Y + ∏_t (x_t + z_t)`. -/
theorem pwx_residue_sum {p : ℕ} (T0 : Finset ℕ) (S : ℕ → Finset ℕ) (tok : ℕ → ℕ)
    (g x z : ℕ → ℝ) (Y : ℝ) (hx : ∀ t ∈ T0, 0 ≤ x t) (hz : ∀ t ∈ T0, 0 ≤ z t) (hY : 0 ≤ Y)
    (hS : ∀ a ∈ Finset.range p, S a ⊆ T0)
    (huniq : ∀ a ∈ Finset.range p, ∀ a' ∈ Finset.range p, S a = S a' → S a ≠ ∅ → a = a')
    (h0uniq : ∀ a ∈ Finset.range p, ∀ a' ∈ Finset.range p, tok a = 0 → tok a' = 0 → a = a')
    (hg0 : ∀ a ∈ Finset.range p, tok a = 0 → g a ≤ Y)
    (hg1 : ∀ a ∈ Finset.range p, tok a ≠ 0 →
      g a ≤ (∏ t ∈ S a, x t) * (∏ t ∈ T0 \ S a, z t) * (if S a = ∅ then (p : ℝ)⁻¹ else 1)) :
    ∑ a ∈ Finset.range p, g a ≤ Y + ∏ t ∈ T0, (x t + z t) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range p) (fun a => tok a = 0)]
  apply add_le_add
  · rcases ((Finset.range p).filter (fun a => tok a = 0)).eq_empty_or_nonempty with he | ⟨a, ha⟩
    · rw [he, Finset.sum_empty]; exact hY
    · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      have hs : (Finset.range p).filter (fun a => tok a = 0) = {a} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun a' ha' => ?_⟩
        obtain ⟨ha1', ha2'⟩ := Finset.mem_filter.1 ha'
        exact h0uniq a' ha1' a ha1 ha2' ha2
      rw [hs, Finset.sum_singleton]
      exact hg0 a ha1 ha2
  · rw [Finset.prod_add, ← Finset.sum_fiberwise_of_maps_to (g := S) (t := T0.powerset)
      (fun a ha => Finset.mem_powerset.2 (hS a (Finset.mem_filter.1 ha).1))]
    refine Finset.sum_le_sum fun P hP => ?_
    have hP' := Finset.mem_powerset.1 hP
    have hw : 0 ≤ (∏ t ∈ P, x t) * ∏ t ∈ T0 \ P, z t :=
      mul_nonneg (Finset.prod_nonneg fun t ht => hx t (hP' ht))
        (Finset.prod_nonneg fun t ht => hz t (Finset.mem_sdiff.1 ht).1)
    set s := ((Finset.range p).filter fun a => ¬ tok a = 0).filter fun a => S a = P with hs
    calc ∑ a ∈ s, g a ≤ ∑ a ∈ s, ((∏ t ∈ P, x t) * (∏ t ∈ T0 \ P, z t) *
          (if P = ∅ then (p : ℝ)⁻¹ else 1)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha1, haP⟩ := Finset.mem_filter.1 ha
          obtain ⟨ha2, ha3⟩ := Finset.mem_filter.1 ha1
          rw [← haP]; exact hg1 a ha2 ha3
      _ = ((s.card : ℝ) * (if P = ∅ then (p : ℝ)⁻¹ else 1)) *
          ((∏ t ∈ P, x t) * ∏ t ∈ T0 \ P, z t) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * ((∏ t ∈ P, x t) * ∏ t ∈ T0 \ P, z t) := by
          refine mul_le_mul_of_nonneg_right ?_ hw
          by_cases hP0 : P = ∅
          · simp only [hP0, ↓reduceIte]
            have hcard : s.card ≤ p := by
              have := Finset.card_le_card (show s ⊆ Finset.range p from fun a ha =>
                (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1)
              simpa using this
            rcases Nat.eq_zero_or_pos p with hp0 | hp0
            · simp [hp0]
            · rw [← div_eq_mul_inv]
              exact div_le_one_of_le₀ (by exact_mod_cast hcard) (by positivity)
          · simp only [hP0, ↓reduceIte, mul_one]
            have hcard : s.card ≤ 1 := by
              refine Finset.card_le_one.2 fun a ha a' ha' => ?_
              obtain ⟨ha1, haP⟩ := Finset.mem_filter.1 ha
              obtain ⟨ha1', haP'⟩ := Finset.mem_filter.1 ha'
              exact huniq a (Finset.mem_filter.1 ha1).1 a' (Finset.mem_filter.1 ha1').1
                (haP.trans haP'.symm) (by rw [haP]; exact hP0)
            exact_mod_cast hcard
      _ = _ := one_mul _

/-! ### The local factor at one residue -/

section Residue

/-- The lit tops of the occurrence components at `z`. -/
def pwxLit (T : RTree) (o : Finset ℕ) (p : ℕ) (b : ℕ → ℤ) (z : ℤ) : Finset ℕ :=
  (tops T o).filter fun t => (p : ℤ) ∣ z + b t

/-- The bound for a tagged residue whose lit tops form `S`:
`∏_{t∈S} e^κ u(Q_t)/λ · ∏_{t∉S} λ^{−|E(Q_t)|}`, times `1/p` if `S = ∅`. -/
def pwxW (T : RTree) (o : Finset ℕ) (B lam : ℝ) (p : ℕ) (S : Finset ℕ) : ℝ :=
  (∏ t ∈ S, Real.exp oaiKappa * uW T B p (comp T o t) / lam) *
    (∏ t ∈ tops T o \ S, lam⁻¹ ^ ((comp T o t).card - 1)) * (if S = ∅ then (p : ℝ)⁻¹ else 1)

theorem pwx_prime_of_mem_bandSet {B : ℝ} {p : ℕ} (hp : p ∈ bandSet B) : p.Prime := by
  unfold bandSet coreBand centerBand at hp
  rcases Finset.mem_union.1 hp with h | h
  · exact (Finset.mem_filter.1 h).2.1
  · exact (Finset.mem_filter.1 h).2.1

theorem pwx_pwxW_nonneg (T : RTree) (o : Finset ℕ) (B : ℝ) {lam : ℝ} (hlam : 0 < lam) (p : ℕ)
    (S : Finset ℕ) : 0 ≤ pwxW T o B lam p S := by
  unfold pwxW
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun t _ => ?_)
    (Finset.prod_nonneg fun t _ => pow_nonneg (inv_nonneg.2 hlam.le) _)) ?_
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pwx_uW_nonneg _ _ _ _)) hlam.le
  · split_ifs
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact zero_le_one

theorem pwx_prod_div (s : Finset ℕ) (f : ℕ → ℝ) (lam : ℝ) :
    ∏ t ∈ s, f t / lam = lam⁻¹ ^ s.card * ∏ t ∈ s, f t := by
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, mul_comm]

theorem pwx_locFac_nonneg_core {B : ℝ} {p : ℕ} (hpC : p ∈ coreBand B) (n : ℕ) (lab : ℕ → ℕ)
    (b : ℕ → ℤ) (z : ℤ) : 0 ≤ locFac B n lab b p z := by
  have := one_le_oaiA
  unfold locFac
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (Finset.prod_nonneg fun i _ => ?_)
  · simp only [edgeFac, hpC, ↓reduceIte]
    split_ifs <;> linarith
  · exact (pwx_betaf_mem B p _).1

/-- A core prime with an unlit occurrence has local factor `0`. -/
theorem pwx_locFac_eq_zero_core {B : ℝ} {p : ℕ} (hpC : p ∈ coreBand B) {n : ℕ} {lab : ℕ → ℕ}
    {b : ℕ → ℤ} {z : ℤ} (hun : (unlitOcc n lab b p z).Nonempty) : locFac B n lab b p z = 0 := by
  obtain ⟨i, hi⟩ := hun
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  unfold locFac
  rw [Finset.prod_eq_zero hi1 (by simp [edgeFac, hpC, hi2]), zero_mul]

variable {h n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ}

/-- OAI: for a core prime all of whose occurrences are lit, the charged local factor is at most
`∏_t e^{κ 1_{t∈U}} u_C(Q_t)`; return multipliers are in `[0, 1]`. -/
theorem pwx_core_full_le {B : ℝ} {p : ℕ} (hpC : p ∈ coreBand B) (U : Finset ℕ)
    (hU : U ⊆ goodOrigins n (pathOff h sg lab)) (z : ℤ)
    (hun : unlitOcc n lab (pathOff h sg lab) p z = ∅) :
    chFac lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p z *
        locFac B n lab (pathOff h sg lab) p z ≤
      ∏ t ∈ tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p),
        ((if t ∈ U then Real.exp oaiKappa else 1) *
          uW (lineTree n (pathOff h sg lab)) B p
            (comp (lineTree n (pathOff h sg lab))
              (treeOcc (lineTree n (pathOff h sg lab)) lab p) t)) := by
  have ho := pwx_treeOcc_subset (lineTree n (pathOff h sg lab)) lab p
  have hUV : U ⊆ (lineTree n (pathOff h sg lab)).V := fun u hu => (pwx_mem_goodOrigins (hU hu)).1
  have hall := pwx_act_of_unlit_empty hun
  have hall' : ∀ t ∈ tops (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p),
      ∀ v ∈ comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t,
        (p : ℤ) ∣ z + pathOff h sg lab v := fun t ht v hv =>
    (pwx_act_comp z ht hv).2 (pwx_act_top_of_all hall ht)
  have htree := pwx_core_tree_le ho hpC (pathOff h sg lab) z U
    (fun u hu => (pwx_mem_goodOrigins (hU hu)).2.2) hall'
  have hU' : ∏ u ∈ U, pwxC lab (pathOff h sg lab) p z (u - 1) u =
      ∏ v ∈ (lineTree n (pathOff h sg lab)).V, (if v ∈ U then
        pwxK (treeOcc (lineTree n (pathOff h sg lab)) lab p) p (pathOff h sg lab) z v else 1) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hUV]
    exact Finset.prod_congr rfl fun u hu => pwx_pwxC_eq_pwxK n _ lab p z (hUV hu)
      (pwx_mem_goodOrigins (hU hu)).2.1
  rw [pwx_chFac_eq n _ lab U (fun u hu => (pwx_mem_goodOrigins (hU hu)).2.1) p z,
    pwx_locFac_eq n _ B lab p z, hU']
  have hret := fun i (_ : i ∈ returnSteps n (pathOff h sg lab)) =>
    pwx_core_ret_mem lab (pathOff h sg lab) z hpC i
  have hr0 : 0 ≤ ∏ i ∈ returnSteps n (pathOff h sg lab),
      (pwxM B lab (pathOff h sg lab) p z i * pwxC lab (pathOff h sg lab) p z i i) :=
    Finset.prod_nonneg fun i hi => (hret i hi).1
  have hr1 : ∏ i ∈ returnSteps n (pathOff h sg lab),
      (pwxM B lab (pathOff h sg lab) p z i * pwxC lab (pathOff h sg lab) p z i i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => (hret i hi).1) fun i hi => (hret i hi).2
  have hB0 : 0 ≤ ∏ t ∈ tops (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p),
      ((if t ∈ U then Real.exp oaiKappa else 1) * uW (lineTree n (pathOff h sg lab)) B p
        (comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t)) :=
    Finset.prod_nonneg fun t _ => mul_nonneg (by split_ifs <;> linarith [pwx_one_le_exp])
      (pwx_uW_nonneg _ _ _ _)
  rw [Finset.prod_mul_distrib] at htree hr0 hr1
  nlinarith

/-- OAI: the center local factor of a fixed prime is bounded in absolute value by
`∏_{t lit} u_Z(Q_t) ∏_{t unlit} (θ/p)^{|E(Q_t)|}` (return multipliers have modulus `≤ 1`). -/
theorem pwx_center_abs_le {B : ℝ} {p : ℕ} (hpC : p ∉ coreBand B) (z : ℤ) :
    |locFac B n lab (pathOff h sg lab) p z| ≤
      ∏ t ∈ tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p),
        (if (p : ℤ) ∣ z + pathOff h sg lab t then
          uW (lineTree n (pathOff h sg lab)) B p
            (comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t)
        else (oaiTheta / p) ^
          ((comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p)
            t).card - 1)) := by
  have ho := pwx_treeOcc_subset (lineTree n (pathOff h sg lab)) lab p
  obtain ⟨hθ0, -⟩ := pwx_theta_div p
  rw [pwx_locFac_eq, abs_mul]
  have h1 := pwx_center_tree_le ho hpC (pathOff h sg lab) z (fun t ht v hv => pwx_act_comp z ht hv)
  have h2 : |∏ i ∈ returnSteps n (pathOff h sg lab), pwxM B lab (pathOff h sg lab) p z i| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      fun i _ => pwx_center_ret_le lab _ z hpC i
  have h3 : 0 ≤ ∏ t ∈ tops (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p),
      (if (p : ℤ) ∣ z + pathOff h sg lab t then
        uW (lineTree n (pathOff h sg lab)) B p
          (comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t)
      else (oaiTheta / p) ^
        ((comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p)
          t).card - 1)) :=
    Finset.prod_nonneg fun t _ => by
      split_ifs
      · exact pwx_uW_nonneg _ _ _ _
      · exact pow_nonneg hθ0 _
  calc _ ≤ _ * 1 := mul_le_mul h1 h2 (abs_nonneg _) h3
    _ = _ := mul_one _

/-- A component with an edge: `∑_t |E(Q_t)| ≥ 1` when `o ≠ ∅`. -/
theorem pwx_one_le_sum_card {T : RTree} {o : Finset ℕ} (ho : o ⊆ T.V.erase 0) (hocc : o.Nonempty) :
    1 ≤ ∑ t ∈ tops T o, ((comp T o t).card - 1) := by
  obtain ⟨c, hc⟩ := hocc
  have ht := pwx_compTop_mem_tops (T := T) hc
  refine le_trans ?_ (Finset.single_le_sum (f := fun t => (comp T o t).card - 1)
    (fun _ _ => Nat.zero_le _) ht)
  have h2 : 2 ≤ (comp T o (compTop T o c)).card := by
    have hsub : {c, compTop T o c} ⊆ comp T o (compTop T o c) :=
      Finset.insert_subset (pwx_mem_comp_compTop hc)
        (Finset.singleton_subset_iff.2 (pwx_mem_comp_self _))
    have hne : c ≠ compTop T o c := fun h =>
      pwx_tops_not_mem ho ht (h ▸ hc)
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    exact this
  show 1 ≤ (comp T o (compTop T o c)).card - 1
  omega

/-- OAI Lemma 16.4, a tagged residue of a fixed core prime. -/
theorem pwx_core_tagged {B : ℝ} {L : Finset (ℕ × PathSpec)} {U : Finset ℕ}
    (hU : U ⊆ goodOrigins n (pathOff h sg lab)) {lam : ℝ} (hlam : 1 ≤ lam) {p : ℕ}
    (hp : p.Prime) (hph : ¬ p ∣ h) (hpC : p ∈ coreBand B) (hpF : p ∈ fixedSet B n lab)
    (hocc : (treeOcc (lineTree n (pathOff h sg lab)) lab p).Nonempty) (z : ℤ)
    (hne : tokAt h B n sg lab L p z ≠ 0) :
    lam⁻¹ ^ tokAt h B n sg lab L p z *
        chFac lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p z *
        locFac B n lab (pathOff h sg lab) p z * listFac h (pathOff h sg lab) L p z ≤
      pwxW (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) B lam p
        (pwxLit (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) p
          (pathOff h sg lab) z) := by
  have hlam0 : 0 < lam := by linarith
  have hli0 : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam0.le
  have hli1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  by_cases hun : (unlitOcc n lab (pathOff h sg lab) p z).Nonempty
  · rw [pwx_locFac_eq_zero_core hpC hun, mul_zero, zero_mul]
    exact pwx_pwxW_nonneg _ _ _ hlam0 _ _
  rw [Finset.not_nonempty_iff_eq_empty] at hun
  have hall := pwx_act_of_unlit_empty hun
  have hS : pwxLit (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) p
      (pathOff h sg lab) z =
      tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) :=
    Finset.filter_true_of_mem fun t ht => pwx_act_top_of_all hall ht
  have hcard : (tops (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p)).card ≤ tokAt h B n sg lab L p z := by
    have := pwx_tok_ge (L := L) hp hph hpF z hne
    rw [Finset.filter_true_of_mem (fun t ht => pwx_act_top_of_all hall ht)] at this
    omega
  have htne : tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p)
      ≠ ∅ := by
    obtain ⟨c, hc⟩ := hocc
    exact Finset.nonempty_iff_ne_empty.1 (pwx_tops_nonempty hc)
  have hRHS : pwxW (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p)
      B lam p (tops (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p)) =
      ∏ t ∈ tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p),
        Real.exp oaiKappa * uW (lineTree n (pathOff h sg lab)) B p
          (comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t)
          / lam := by
    unfold pwxW
    simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, htne, ↓reduceIte]
  rw [hS, hRHS, pwx_prod_div]
  have hch0 := chFac_nonneg lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p z
  have hloc0 := pwx_locFac_nonneg_core hpC n lab (pathOff h sg lab) z
  have hfull := pwx_core_full_le hpC U hU z hun
  have hfull' : chFac lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p z *
      locFac B n lab (pathOff h sg lab) p z ≤
      ∏ t ∈ tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p),
        Real.exp oaiKappa * uW (lineTree n (pathOff h sg lab)) B p
          (comp (lineTree n (pathOff h sg lab))
            (treeOcc (lineTree n (pathOff h sg lab)) lab p) t) :=
    hfull.trans (Finset.prod_le_prod₀ (fun t _ => mul_nonneg
      (by split_ifs <;> linarith [pwx_one_le_exp]) (pwx_uW_nonneg _ _ _ _))
      fun t _ => mul_le_mul_of_nonneg_right (by split_ifs <;> linarith [pwx_one_le_exp])
        (pwx_uW_nonneg _ _ _ _))
  have hpow := pow_le_pow_of_le_one hli0 hli1 hcard
  have hl1 := listFac_le_one h (pathOff h sg lab) L p z
  have hl0 := listFac_nonneg h (pathOff h sg lab) L p z
  calc lam⁻¹ ^ tokAt h B n sg lab L p z *
        chFac lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p z *
        locFac B n lab (pathOff h sg lab) p z * listFac h (pathOff h sg lab) L p z ≤
      lam⁻¹ ^ tokAt h B n sg lab L p z *
        (chFac lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p z *
        locFac B n lab (pathOff h sg lab) p z) * 1 := by
        rw [mul_assoc (lam⁻¹ ^ tokAt h B n sg lab L p z)]
        exact mul_le_mul_of_nonneg_left hl1
          (mul_nonneg (pow_nonneg hli0 _) (mul_nonneg hch0 hloc0))
    _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul hpow hfull' (mul_nonneg hch0 hloc0) (pow_nonneg hli0 _)

/-- OAI Lemma 16.4, the untagged residue of a fixed core prime: its occurrence set has one
component, whose top is not in `U`; the factor is at most `u_C(Q) = ũ_C(o)`. -/
theorem pwx_core_untagged {B : ℝ} {L : Finset (ℕ × PathSpec)} {U : Finset ℕ}
    (hU : U ⊆ goodOrigins n (pathOff h sg lab)) (lam : ℝ) {p : ℕ}
    (hp : p.Prime) (hph : ¬ p ∣ h) (hpC : p ∈ coreBand B) (hpF : p ∈ fixedSet B n lab)
    (hocc : (treeOcc (lineTree n (pathOff h sg lab)) lab p).Nonempty)
    (hcore : ∀ u ∈ U, tops (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p) ≠ {u}) (z : ℤ)
    (h0 : tokAt h B n sg lab L p z = 0) :
    lam⁻¹ ^ tokAt h B n sg lab L p z *
        chFac lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p z *
        locFac B n lab (pathOff h sg lab) p z * listFac h (pathOff h sg lab) L p z ≤
      (if (tops (lineTree n (pathOff h sg lab))
          (treeOcc (lineTree n (pathOff h sg lab)) lab p)).card = 1 then
        ∑ t ∈ tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p),
          uTil n (pathOff h sg lab) B U p (treeOcc (lineTree n (pathOff h sg lab)) lab p) t
      else 0) := by
  obtain ⟨hun, -, t, htops, -⟩ := pwx_untagged (L := L) hp hph hpF z hocc h0
  have htU : t ∉ U := fun htU => hcore t htU htops
  have hfull := pwx_core_full_le hpC U hU z hun
  rw [htops, Finset.prod_singleton, pwx_comp_eq_of_tops_eq htops] at hfull
  simp only [htU, ↓reduceIte, one_mul] at hfull
  rw [h0, pow_zero, one_mul, htops, Finset.card_singleton, Finset.sum_singleton]
  simp only [↓reduceIte, uTil, hpC, htU]
  have hch0 := chFac_nonneg lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p z
  have hloc0 := pwx_locFac_nonneg_core hpC n lab (pathOff h sg lab) z
  calc _ ≤ chFac lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p z *
        locFac B n lab (pathOff h sg lab) p z * 1 :=
        mul_le_mul_of_nonneg_left (listFac_le_one _ _ _ _ _) (mul_nonneg hch0 hloc0)
    _ ≤ _ := by rw [mul_one]; exact hfull

/-- The algebra of a tagged center residue: with `|locFac| ≤ ∏_{S} u ∏_{T₀∖S} (θ/p)^{k}` and
`|S| + ∑_{T₀∖S} k ≤ tok`, the term `λ^{−tok} |locFac| listFac` is at most
`∏_{S} e^κ u/λ ∏_{T₀∖S} λ^{−k}`, times `1/p` if `S = ∅` (then `∑ k ≥ 1` gives `θ/p ≤ 1/p`). -/
theorem pwx_center_alg {p : ℕ} {lam θp : ℝ} (hlam : 1 ≤ lam) (hθ0 : 0 ≤ θp)
    (hθp : θp ≤ (p : ℝ)⁻¹) (hθ1 : θp ≤ 1) (T0 S : Finset ℕ) (u : ℕ → ℝ)
    (hu : ∀ t ∈ S, 0 ≤ u t) (k : ℕ → ℕ) (tok : ℕ) (F l : ℝ) (hF0 : 0 ≤ F) (hl1 : l ≤ 1)
    (hF : F ≤ (∏ t ∈ S, u t) * ∏ t ∈ T0 \ S, θp ^ k t)
    (htok : S.card + ∑ t ∈ T0 \ S, k t ≤ tok) (hk : S = ∅ → 1 ≤ ∑ t ∈ T0, k t) :
    lam⁻¹ ^ tok * F * l ≤ (∏ t ∈ S, Real.exp oaiKappa * u t / lam) *
      (∏ t ∈ T0 \ S, lam⁻¹ ^ k t) * (if S = ∅ then (p : ℝ)⁻¹ else 1) := by
  have hlam0 : 0 < lam := by linarith
  have hli0 : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam0.le
  have hli1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have hpow : lam⁻¹ ^ tok ≤ lam⁻¹ ^ S.card * ∏ t ∈ T0 \ S, lam⁻¹ ^ k t := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    exact pow_le_pow_of_le_one hli0 hli1 htok
  have step : lam⁻¹ ^ tok * F * l ≤
      (∏ t ∈ S, u t / lam) * ∏ t ∈ T0 \ S, (θp ^ k t * lam⁻¹ ^ k t) := by
    rw [pwx_prod_div, Finset.prod_mul_distrib]
    calc lam⁻¹ ^ tok * F * l ≤ lam⁻¹ ^ tok * F * 1 :=
          mul_le_mul_of_nonneg_left hl1 (mul_nonneg (pow_nonneg hli0 _) hF0)
      _ = lam⁻¹ ^ tok * F := mul_one _
      _ ≤ (lam⁻¹ ^ S.card * ∏ t ∈ T0 \ S, lam⁻¹ ^ k t) *
          ((∏ t ∈ S, u t) * ∏ t ∈ T0 \ S, θp ^ k t) :=
          mul_le_mul hpow hF hF0 (mul_nonneg (pow_nonneg hli0 _)
            (Finset.prod_nonneg fun t _ => pow_nonneg hli0 _))
      _ = _ := by ring
  refine step.trans ?_
  by_cases hS0 : S = ∅
  · subst hS0
    simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, ↓reduceIte]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have h1 : θp ^ (∑ t ∈ T0, k t) ≤ θp := by
      calc θp ^ (∑ t ∈ T0, k t) ≤ θp ^ 1 := pow_le_pow_of_le_one hθ0 hθ1 (hk rfl)
        _ = θp := pow_one _
    have h2 : 0 ≤ ∏ t ∈ T0, lam⁻¹ ^ k t := Finset.prod_nonneg fun t _ => pow_nonneg hli0 _
    calc θp ^ (∑ t ∈ T0, k t) * ∏ t ∈ T0, lam⁻¹ ^ k t ≤
        (p : ℝ)⁻¹ * ∏ t ∈ T0, lam⁻¹ ^ k t := mul_le_mul_of_nonneg_right (h1.trans hθp) h2
      _ = _ := mul_comm _ _
  · simp only [hS0, ↓reduceIte, mul_one]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun t _ =>
      mul_nonneg (pow_nonneg hθ0 _) (pow_nonneg hli0 _)) (Finset.prod_nonneg fun t ht =>
        div_nonneg (mul_nonneg (Real.exp_pos _).le (hu t ht)) hlam0.le)
    · exact Finset.prod_le_prod₀ (fun t ht => div_nonneg (hu t ht) hlam0.le) fun t ht =>
        div_le_div_of_nonneg_right (le_mul_of_one_le_left (hu t ht) pwx_one_le_exp) hlam0.le
    · exact Finset.prod_le_prod₀ (fun t _ => mul_nonneg (pow_nonneg hθ0 _) (pow_nonneg hli0 _))
        fun t _ => mul_le_of_le_one_left (pow_nonneg hli0 _) (pow_le_one₀ hθ0 hθ1)

/-- OAI Lemma 16.4, a tagged residue of a fixed center prime. -/
theorem pwx_center_tagged {B : ℝ} {L : Finset (ℕ × PathSpec)} {lam : ℝ} (hlam : 1 ≤ lam) {p : ℕ}
    (hp : p.Prime) (hph : ¬ p ∣ h) (hpC : p ∉ coreBand B) (hpF : p ∈ fixedSet B n lab)
    (hocc : (treeOcc (lineTree n (pathOff h sg lab)) lab p).Nonempty) (z : ℤ)
    (hne : tokAt h B n sg lab L p z ≠ 0) :
    lam⁻¹ ^ tokAt h B n sg lab L p z * |locFac B n lab (pathOff h sg lab) p z| *
        listFac h (pathOff h sg lab) L p z ≤
      pwxW (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) B lam p
        (pwxLit (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) p
          (pathOff h sg lab) z) := by
  have ho := pwx_treeOcc_subset (lineTree n (pathOff h sg lab)) lab p
  obtain ⟨hθ0, hθ1⟩ := pwx_theta_div p
  have hθp : oaiTheta / p ≤ (p : ℝ)⁻¹ := by
    unfold oaiTheta
    rw [div_eq_mul_inv]
    nlinarith [inv_nonneg.2 (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hloc := pwx_center_abs_le (h := h) (sg := sg) (lab := lab) (n := n) (B := B) hpC z
  rw [Finset.prod_ite, Finset.filter_not] at hloc
  have htok := pwx_tok_ge (L := L) hp hph hpF z hne
  rw [Finset.filter_not] at htok
  exact pwx_center_alg hlam hθ0 hθp (by linarith) _ _ _ (fun t _ => pwx_uW_nonneg _ _ _ _) _ _ _ _
    (abs_nonneg _) (listFac_le_one _ _ _ _ _) hloc htok
    (fun _ => pwx_one_le_sum_card ho hocc)

/-- OAI Lemma 16.4, the untagged residue of a fixed center prime: its occurrence set has one
component `Q` and the factor is at most `u_Z(Q) ≤ ũ_Z(o)` (a single good edge is impossible,
Lemma 16.3(iii)). -/
theorem pwx_center_untagged {B : ℝ} {L : Finset (ℕ × PathSpec)} (U : Finset ℕ) (lam : ℝ)
    {p : ℕ} (hp : p.Prime) (hph : ¬ p ∣ h) (hpC : p ∉ coreBand B) (hpF : p ∈ fixedSet B n lab)
    (hocc : (treeOcc (lineTree n (pathOff h sg lab)) lab p).Nonempty) (z : ℤ)
    (h0 : tokAt h B n sg lab L p z = 0) :
    lam⁻¹ ^ tokAt h B n sg lab L p z * |locFac B n lab (pathOff h sg lab) p z| *
        listFac h (pathOff h sg lab) L p z ≤
      (if (tops (lineTree n (pathOff h sg lab))
          (treeOcc (lineTree n (pathOff h sg lab)) lab p)).card = 1 then
        ∑ t ∈ tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p),
          uTil n (pathOff h sg lab) B U p (treeOcc (lineTree n (pathOff h sg lab)) lab p) t
      else 0) := by
  obtain ⟨hun, hn1, t, htops, hactt⟩ := pwx_untagged (L := L) hp hph hpF z hocc h0
  have hloc := pwx_center_abs_le (h := h) (sg := sg) (lab := lab) (n := n) (B := B) hpC z
  rw [htops, Finset.prod_singleton, pwx_comp_eq_of_tops_eq htops] at hloc
  simp only [hactt, ↓reduceIte] at hloc
  rw [h0, pow_zero, one_mul, htops, Finset.card_singleton, Finset.sum_singleton]
  simp only [↓reduceIte]
  have hu : uW (lineTree n (pathOff h sg lab)) B p
      (insert t (treeOcc (lineTree n (pathOff h sg lab)) lab p)) ≤
      uTil n (pathOff h sg lab) B U p (treeOcc (lineTree n (pathOff h sg lab)) lab p) t := by
    unfold uTil
    simp only [hpC, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
      exact pwx_not_good hp hph hpC hpF hun hn1 hc
        (h2 c (by rw [hc]; exact Finset.mem_singleton_self c))
    · have : (0 : ℝ) ≤ oaiTheta := by unfold oaiTheta; norm_num
      linarith
    · exact le_refl _
  calc _ ≤ |locFac B n lab (pathOff h sg lab) p z| * 1 :=
        mul_le_mul_of_nonneg_left (listFac_le_one _ _ _ _ _) (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hloc.trans hu

end Residue

/-! ### OAI Lemma 16.4 for fixed tree primes -/

/-- OAI Lemma 16.4, the primewise bound for a fixed tree prime `p` (core or center): its
primewise average (with the Rankin weights of its tokens, the charged cutoffs and the list
factors) is at most `optW p o_p = p⁻¹ (ũ_a(o_p) 1_{one component} + ∏_Q f(Q))`, where `o_p` is
its tree occurrence set. -/
theorem primeAvg_le_optW_fixed {h : ℕ} {B : ℝ} {n : ℕ} (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (U : Finset ℕ)
    (hU : U ⊆ goodOrigins n (pathOff h sg lab))
    {lam : ℝ} (hlam : 1 ≤ lam) {p : ℕ} (hp : p ∈ bandSet B) (hph : ¬ p ∣ h)
    (hpF : p ∈ fixedSet B n lab)
    (hocc : treeOcc (lineTree n (pathOff h sg lab)) lab p ≠ ∅)
    (hcore : p ∈ coreBand B → ∀ u ∈ U,
      tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) ≠ {u}) :
    primeAvg h B n sg lab L (chargeSet n (pathOff h sg lab) U) lam p ≤
      optW n (pathOff h sg lab) B U lam p (treeOcc (lineTree n (pathOff h sg lab)) lab p) := by
  have hpP := pwx_prime_of_mem_bandSet hp
  have hocc' : (treeOcc (lineTree n (pathOff h sg lab)) lab p).Nonempty :=
    Finset.nonempty_iff_ne_empty.2 hocc
  have hlam0 : 0 < lam := by linarith
  have hx : ∀ t ∈ tops (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p),
      0 ≤ Real.exp oaiKappa * uW (lineTree n (pathOff h sg lab)) B p
        (comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t) /
          lam :=
    fun t _ => div_nonneg (mul_nonneg (Real.exp_pos _).le (pwx_uW_nonneg _ _ _ _)) hlam0.le
  have hz : ∀ t ∈ tops (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p),
      0 ≤ lam⁻¹ ^ ((comp (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p) t).card - 1) :=
    fun t _ => pow_nonneg (inv_nonneg.2 hlam0.le) _
  have hY : 0 ≤ (if (tops (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p)).card = 1 then
        ∑ t ∈ tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p),
          uTil n (pathOff h sg lab) B U p (treeOcc (lineTree n (pathOff h sg lab)) lab p) t
      else 0) := by
    split_ifs
    · exact Finset.sum_nonneg fun t _ => pwx_uTil_nonneg _ _ _ _ _ _ _
    · exact le_refl 0
  have hS : ∀ a ∈ Finset.range p, pwxLit (lineTree n (pathOff h sg lab))
      (treeOcc (lineTree n (pathOff h sg lab)) lab p) p (pathOff h sg lab) (a : ℤ) ⊆
      tops (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) :=
    fun a _ => Finset.filter_subset _ _
  have huniq : ∀ a ∈ Finset.range p, ∀ a' ∈ Finset.range p,
      pwxLit (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) p
        (pathOff h sg lab) (a : ℤ) =
      pwxLit (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) p
        (pathOff h sg lab) (a' : ℤ) →
      pwxLit (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) p
        (pathOff h sg lab) (a : ℤ) ≠ ∅ → a = a' := by
    intro a ha a' ha' heq hne
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have ht' := heq ▸ ht
    exact pwx_res_unique (Finset.mem_range.1 ha) (Finset.mem_range.1 ha')
      (Finset.mem_filter.1 ht).2 (Finset.mem_filter.1 ht').2
  have h0uniq : ∀ a ∈ Finset.range p, ∀ a' ∈ Finset.range p,
      tokAt h B n sg lab L p (a : ℤ) = 0 → tokAt h B n sg lab L p (a' : ℤ) = 0 → a = a' := by
    intro a ha a' ha' h1 h2
    obtain ⟨-, -, t, ht, hat⟩ := pwx_untagged hpP hph hpF _ hocc' h1
    obtain ⟨-, -, t', ht', hat'⟩ := pwx_untagged hpP hph hpF _ hocc' h2
    have : t = t' := Finset.singleton_injective (ht.symm.trans ht')
    subst this
    exact pwx_res_unique (Finset.mem_range.1 ha) (Finset.mem_range.1 ha') hat hat'
  unfold optW primeAvg
  simp only [hocc, ↓reduceIte]
  by_cases hpC : p ∈ coreBand B
  · simp only [hpC, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg p))
    exact pwx_residue_sum _
      (fun a => pwxLit (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p) p (pathOff h sg lab) (a : ℤ))
      (fun a => tokAt h B n sg lab L p (a : ℤ))
      (fun a => lam⁻¹ ^ tokAt h B n sg lab L p (a : ℤ) *
        chFac lab (pathOff h sg lab) (chargeSet n (pathOff h sg lab) U) p (a : ℤ) *
        locFac B n lab (pathOff h sg lab) p (a : ℤ) * listFac h (pathOff h sg lab) L p (a : ℤ))
      (fun t => Real.exp oaiKappa * uW (lineTree n (pathOff h sg lab)) B p
        (comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t) /
          lam)
      (fun t => lam⁻¹ ^ ((comp (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p) t).card - 1))
      _ hx hz hY hS huniq h0uniq
      (fun a _ h0 => pwx_core_untagged hU lam hpP hph hpC hpF hocc' (hcore hpC) _ h0)
      (fun a _ hne => pwx_core_tagged hU hlam hpP hph hpC hpF hocc' _ hne)
  · simp only [hpC, hpF, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg p))
    exact pwx_residue_sum _
      (fun a => pwxLit (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p) p (pathOff h sg lab) (a : ℤ))
      (fun a => tokAt h B n sg lab L p (a : ℤ))
      (fun a => lam⁻¹ ^ tokAt h B n sg lab L p (a : ℤ) *
        |locFac B n lab (pathOff h sg lab) p (a : ℤ)| * listFac h (pathOff h sg lab) L p (a : ℤ))
      (fun t => Real.exp oaiKappa * uW (lineTree n (pathOff h sg lab)) B p
        (comp (lineTree n (pathOff h sg lab)) (treeOcc (lineTree n (pathOff h sg lab)) lab p) t) /
          lam)
      (fun t => lam⁻¹ ^ ((comp (lineTree n (pathOff h sg lab))
        (treeOcc (lineTree n (pathOff h sg lab)) lab p) t).card - 1))
      _ hx hz hY hS huniq h0uniq
      (fun a _ h0 => pwx_center_untagged U lam hpP hph hpC hpF hocc' _ h0)
      (fun a _ hne => pwx_center_tagged hlam hpP hph hpC hpF hocc' _ hne)

end

end GelfondSarnak.Morphic
