import GelfondSarnak.PisotNumeration.CUpUShape

/-!
# Indexed facts about the fixed tree of c:upper-tree

Paper: c:upper-tree, "The tree": coverage of every (group, family, height) by a leaf, the
pending frontier of every processed node, and the exponents `ν_u`, `γ_u` with their margins.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets
open scoped BigOperators

namespace CUpUPar

variable (p : CUpUPar)

theorem leaf_get (e : Fin p.K) :
    (parameterTree p.fixed).pending.get e = p.nd (p.leafNode e) := by
  have hmem : (parameterTree p.fixed).pending.get e ∈ (parameterTree p.fixed).pending :=
    List.get_mem _ _
  have hc := parameterTree_leaf_creation_at p.fixed e
  have hcr : (parameterTree p.fixed).pending.get e ∈ (parameterTree p.fixed).created := by
    rw [← parameterTree_queue_partition p.fixed]; exact List.mem_append.2 (Or.inr hmem)
  exact created_node_eq_of_creation_eq p.fixed hcr (p.nd_mem (p.leafNode e))
    (by rw [hc, p.nd_creation]; simp only [leafNode, P]; omega)

/-- Paper: c:upper-tree. The leaves cover every base and every shifted height. -/
theorem coverage (a : Fin p.shape.baseCount) (x : ℝ) (hx0 : 1 / 2 < x) (hx1 : x ≤ p.Lstar + 2) :
    ∃ e : Fin p.K, (p.nd (p.leafNode e)).base = a ∧
      (p.nd (p.leafNode e)).band.lower < x ∧ x ≤ (p.nd (p.leafNode e)).band.upper := by
  have h := (parameterTree_coverage p.fixed ⟨0, Nat.one_pos⟩ a x).2 ⟨hx0, hx1⟩
  obtain ⟨u, hu, _, hb, hx⟩ := h
  obtain ⟨e, rfl⟩ := List.mem_iff_get.1 hu
  rw [p.leaf_get] at hb hx
  exact ⟨e, hb, hx.1, hx.2⟩

/-- The number of pending nodes at a record. -/
def pend (u : Fin p.P) : ℕ := (p.recd u).pendingOther.length

/-- Paper: c:upper-tree. The pending nodes of a record are the next `pend u` creations,
and a node had been created before `u` was processed iff its parent precedes `u`. -/
theorem frontier (u : Fin p.P) :
    (p.recd u).earlier = List.range (u.val + 1) ∧
    (p.recd u).pendingOther = List.range' (u.val + 2) (p.pend u) ∧
    u.val + 1 + p.pend u ≤ p.n ∧
    ∀ j : Fin p.n, p.par j < u.val + 1 ↔ j.val + 1 ≤ u.val + 1 + p.pend u := by
  have hf := parameterTree_record_frontier p.fixed (p.recd_mem u)
  unfold RecordFrontier at hf
  rw [p.recd_creation] at hf
  refine ⟨hf.1, by simpa [pend] using hf.2.1, hf.2.2.1, fun j => ?_⟩
  have := hf.2.2.2 (p.nd j) (p.nd_mem j)
  rw [p.nd_creation] at this
  exact this

theorem child_after (u : Fin p.P) (j : Fin p.n) (hj : p.par j = u.val + 1) :
    u.val + 1 + p.pend u < j.val + 1 := by
  have h := ((p.frontier u).2.2.2 j)
  by_contra hc
  have := h.2 (by omega)
  omega

/-! ## Exponents -/

/-- The scale `ν` of an internal node, by creation number (`ν_o = 1`). -/
def nuI (c : ℕ) : ℝ := treeNodeScale p.fixed c

/-- The tree contraction `γ` of an internal node, by creation number. -/
def gamI (c : ℕ) : ℝ :=
  if h : c = 0 then rootGamma p.fixed
  else if h' : c ≤ p.P then (p.recd ⟨c - 1, by omega⟩).gamma p.fixed else 1

theorem nuI_zero : p.nuI 0 = 1 := treeNodeScale_zero p.fixed

theorem nuI_pos (c : ℕ) : 0 < p.nuI c := treeNodeScale_pos p.fixed c

theorem nuI_rec (u : Fin p.P) : p.nuI (u.val + 1) = (p.recd u).nu := by
  have h := treeNodeScale_record p.fixed (p.recd_mem u)
  rw [p.recd_creation] at h
  exact h

theorem gamI_rec (u : Fin p.P) : p.gamI (u.val + 1) = (p.recd u).gamma p.fixed := by
  unfold gamI
  rw [dif_neg (by omega), dif_pos (by omega)]
  rfl

theorem gamI_zero : p.gamI 0 = rootGamma p.fixed := by simp [gamI]

theorem parentGamma_eq (i : Fin p.n) : (p.nd i).parentGamma = p.gamI (p.par i) := by
  by_cases hp : p.par i = 0
  · rw [hp, gamI_zero]; exact (p.root_child i hp).1
  · obtain ⟨u, hu, hg, -⟩ := p.parent_record i hp
    rw [← hu, gamI_rec]; exact hg

theorem gamI_pos {c : ℕ} (hc : c ≤ p.P) : 0 < p.gamI c := by
  by_cases h0 : c = 0
  · subst h0; rw [gamI_zero]; exact rootGamma_pos p.fixed
  · have := p.gamI_rec ⟨c - 1, by omega⟩
    simp only [show c - 1 + 1 = c by omega] at this
    rw [this]; exact ProcessingRecord.gamma_pos p.fixed _

theorem minimumGamma_le_gamI {c : ℕ} (hc : c ≤ p.P) : minimumGamma p.fixed ≤ p.gamI c := by
  by_cases h0 : c = 0
  · subst h0; rw [gamI_zero]; exact minimumGamma_le_root p.fixed
  · have := p.gamI_rec ⟨c - 1, by omega⟩
    simp only [show c - 1 + 1 = c by omega] at this
    rw [this]; exact minimumGamma_le_record p.fixed (p.recd_mem _)

/-- The record contraction in terms of `ν`, the coefficient count and the order. -/
theorem gamI_rec_eq (u : Fin p.P) : p.gamI (u.val + 1) = nodeGamma p.fixed.kappa (p.nuI (u.val + 1))
    (coefficientCount (p.d * p.nS + 1) (p.pend u) p.s (p.recd u).node.order)
    (p.recd u).node.order := by
  rw [p.gamI_rec, p.nuI_rec]
  rfl

theorem gamI_le_nuI {c : ℕ} (hc : c ≤ p.P) : p.gamI c ≤ p.fixed.kappa * p.nuI c / 1000 := by
  by_cases h0 : c = 0
  · subst h0; rw [gamI_zero, nuI_zero]
    exact nodeGamma_le_kappa_nu (kappa_pos p.fixed).le (by norm_num) _ _
  · have := p.gamI_rec_eq ⟨c - 1, by omega⟩
    simp only [show c - 1 + 1 = c by omega] at this
    rw [this]
    exact nodeGamma_le_kappa_nu (kappa_pos p.fixed).le (p.nuI_pos c).le _ _

/-- Paper: c:upper-tree. The child margin `ν_v ≤ κ ν_u / 10^6` on every edge. -/
theorem nuI_child (i : Fin p.n) :
    p.nuI (i.val + 1) ≤ p.fixed.kappa * p.nuI (p.par i) / 1000000 := by
  have h := treeNodeScale_child_margin p.fixed p.hs (p.nd_mem i)
  rw [p.nd_creation] at h
  exact h

theorem nuI_le_one (c : ℕ) (hc : c ≤ p.n) : p.nuI c ≤ 1 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0; rw [nuI_zero]
    · · have hi := p.nuI_child ⟨c - 1, by omega⟩
        simp only [show c - 1 + 1 = c by omega] at hi
        have hpar := p.par_le ⟨c - 1, by omega⟩
        have h1 := ih (p.par ⟨c - 1, by omega⟩) (by simp only at hpar; omega) (by simp only at hpar; omega)
        have hk := kappa_le_one p.fixed
        have hk0 := (kappa_pos p.fixed).le
        have h2 := (p.nuI_pos (p.par ⟨c - 1, by omega⟩)).le
        have : p.fixed.kappa * p.nuI (p.par ⟨c - 1, by omega⟩) ≤ 1 := by nlinarith
        linarith

end CUpUPar

end GelfondSarnak.PisotNumeration
