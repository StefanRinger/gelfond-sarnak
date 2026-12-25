import GelfondSarnak.PisotNumeration.COstLTorus
import GelfondSarnak.Probability.Independent
import GelfondSarnak.Differencing.OneStep

/-!
# Ostrowski local estimate: the direction laws as finite laws

Paper, c:ostrowski-local (proof): "Use one direction from Lemma c:ostrowski-directions for each
discarded first window in a group `i ≠ g` and each intermediate window. … Apply shifted
Cauchy–Schwarz once per factor with independent draws."

A direction law of c:ostrowski-directions is the uniform probability on a nonempty
`E ⊆ [1, P]`; as a `FiniteLaw (Fin P)` it gives weight `1/#E` to `p` with `p + 1 ∈ E`
(`costlUnif`), so that the draw `drawStep p = p + 1` runs through `E`.

* `costl_unif_support`, `costl_unif_pair`: draws of positive weight lie in `E`, and their
  differences satisfy `‖(p − p') w‖ ≤ Δ`;
* `costl_unif_arc`: the arc probabilities of `(p − p') v` are those of `pairProb`;
* `costl_pairProb_double`: an arc of length `u ≤ 2Δ` has probability at most twice the bound
  for arcs of length `Δ`;
* `costl_real_le_of_support`, `costl_independent_support`: expectations are bounded by the
  supremum over the support.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak

/-- The uniform law on `E ⊆ [1, P]`, as a law on `Fin P` with the draw `p ↦ p + 1`. -/
def costlUnif {P : ℕ} (E : Finset ℕ) (hE : E.Nonempty) (hEP : E ⊆ Icc 1 P) :
    FiniteLaw (Fin P) where
  weight i := if i.val + 1 ∈ E then (E.card : ℝ)⁻¹ else 0
  nonneg i := by split_ifs <;> positivity
  total := by
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hc : (univ.filter fun i : Fin P => i.val + 1 ∈ E).card = E.card := by
      refine card_bij (fun i _ => i.val + 1) ?_ ?_ ?_
      · intro i hi; exact (mem_filter.1 hi).2
      · intro i _ j _ hij; exact Fin.ext (by simpa using hij)
      · intro p hp
        have := mem_Icc.1 (hEP hp)
        exact ⟨⟨p - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, by simpa [show p - 1 + 1 = p by omega]
          using hp⟩, by simp; omega⟩
    rw [hc]
    have : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
    field_simp

lemma costl_unif_support {P : ℕ} {E : Finset ℕ} {hE : E.Nonempty} {hEP : E ⊆ Icc 1 P}
    {i : Fin P} (hi : (costlUnif E hE hEP).weight i ≠ 0) : i.val + 1 ∈ E := by
  by_contra h
  exact hi (by simp [costlUnif, h])

lemma costl_drawDifference_cast {P : ℕ} (pp : Fin P × Fin P) :
    ((drawDifference pp : ℤ) : ℝ) = ((pp.1.val + 1 : ℕ) : ℝ) - ((pp.2.val + 1 : ℕ) : ℝ) := by
  simp [drawDifference, drawStep]

/-- Draw differences of positive weight satisfy the localization of the direction law. -/
lemma costl_unif_pair {κ : Type} {P : ℕ} {w : κ → ℝ} {v Δ B : ℝ} {E : Finset ℕ}
    (hE : E.Nonempty) (hEP : E ⊆ Icc 1 P)
    (hloc : ∀ p ∈ E, ∀ p' ∈ E, ∀ k, distZ (((p : ℝ) - p') * w k) ≤ Δ) {pp : Fin P × Fin P}
    (h1 : (costlUnif E hE hEP).weight pp.1 ≠ 0) (h2 : (costlUnif E hE hEP).weight pp.2 ≠ 0)
    (k : κ) : distZ (((drawDifference pp : ℤ) : ℝ) * w k) ≤ Δ := by
  rw [costl_drawDifference_cast]
  exact hloc _ (costl_unif_support h1) _ (costl_unif_support h2) k

open Classical in
/-- The arc probabilities of the draw difference. -/
lemma costl_unif_arc {P : ℕ} {E : Finset ℕ} (hE : E.Nonempty) (hEP : E ⊆ Icc 1 P) (v b ℓ : ℝ) :
    ((costlUnif E hE hEP).prod (costlUnif E hE hEP)).real (fun pp =>
      if Int.fract (((drawDifference pp : ℤ) : ℝ) * v - b) < ℓ then 1 else 0) ≤
      pairProb E v b ℓ := by
  have hE0 : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  unfold FiniteLaw.real FiniteLaw.prod pairProb
  simp only [costlUnif]
  have hpt : ∀ pp : Fin P × Fin P, ((if pp.1.val + 1 ∈ E then (E.card : ℝ)⁻¹ else 0) *
      (if pp.2.val + 1 ∈ E then (E.card : ℝ)⁻¹ else 0)) *
      (if Int.fract (((drawDifference pp : ℤ) : ℝ) * v - b) < ℓ then 1 else 0) =
      if (pp.1.val + 1 ∈ E ∧ pp.2.val + 1 ∈ E ∧
          Int.fract (((drawDifference pp : ℤ) : ℝ) * v - b) < ℓ) then ((E.card : ℝ) ^ 2)⁻¹
      else 0 := by
    intro pp
    by_cases h1 : pp.1.val + 1 ∈ E <;> by_cases h2 : pp.2.val + 1 ∈ E <;>
      by_cases h3 : Int.fract (((drawDifference pp : ℤ) : ℝ) * v - b) < ℓ <;>
      simp [h1, h2, h3, sq]
  have hinj : ((univ.filter (fun pp : Fin P × Fin P => pp.1.val + 1 ∈ E ∧ pp.2.val + 1 ∈ E ∧
      Int.fract (((drawDifference pp : ℤ) : ℝ) * v - b) < ℓ)).card) ≤
      ((E ×ˢ E).filter (fun pp : ℕ × ℕ => Int.fract (((pp.1 : ℝ) - pp.2) * v - b) < ℓ)).card := by
    refine card_le_card_of_injOn (fun pp => (pp.1.val + 1, pp.2.val + 1)) ?_ ?_
    · intro pp hpp
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hpp
      refine mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, ?_⟩
      rw [costl_drawDifference_cast] at h3
      simpa using h3
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [sum_congr rfl fun pp _ => hpt pp, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (sq_nonneg _))
  exact_mod_cast hinj

/-- An arc of length `u ≤ 2Δ` is covered by two arcs of length `Δ`. -/
lemma costl_pairProb_double (E : Finset ℕ) (v b : ℝ) {Δ u : ℝ} (hu : u ≤ 2 * Δ) :
    pairProb E v b u ≤ pairProb E v b Δ + pairProb E v (b + Δ) Δ := by
  unfold pairProb
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : (E ×ˢ E).filter (fun pp : ℕ × ℕ => Int.fract (((pp.1 : ℝ) - pp.2) * v - b) < u) ⊆
      (E ×ˢ E).filter (fun pp : ℕ × ℕ => Int.fract (((pp.1 : ℝ) - pp.2) * v - b) < Δ) ∪
      (E ×ˢ E).filter (fun pp : ℕ × ℕ => Int.fract (((pp.1 : ℝ) - pp.2) * v - (b + Δ)) < Δ) := by
    intro pp hpp
    obtain ⟨hm, hlt⟩ := mem_filter.1 hpp
    by_cases h : Int.fract (((pp.1 : ℝ) - pp.2) * v - b) < Δ
    · exact mem_union_left _ (mem_filter.2 ⟨hm, h⟩)
    · push Not at h
      refine mem_union_right _ (mem_filter.2 ⟨hm, ?_⟩)
      have hf : Int.fract (((pp.1 : ℝ) - pp.2) * v - (b + Δ)) =
          Int.fract (((pp.1 : ℝ) - pp.2) * v - b) - Δ := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith [Int.fract_lt_one (((pp.1 : ℝ) - pp.2) * v - b)],
          ⌊((pp.1 : ℝ) - pp.2) * v - b⌋, ?_⟩
        rw [Int.fract]; ring
      rw [hf]; linarith
  have := (card_le_card hsub).trans (card_union_le _ _)
  exact_mod_cast this

/-- An expectation is bounded by the supremum of the function over the support. -/
lemma costl_real_le_of_support {X : Type} [Fintype X] (p : FiniteLaw X) {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, p.weight x ≠ 0 → f x ≤ C) : p.real f ≤ C := by
  have : p.real f ≤ p.real (fun _ => C) := by
    unfold FiniteLaw.real
    refine sum_le_sum fun x _ => ?_
    by_cases hx : p.weight x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (hf x hx) (p.nonneg x)
  simpa using this

/-- A point of positive weight of an independent law has coordinates of positive weight. -/
lemma costl_independent_support {X κ : Type} [Fintype X] [Fintype κ] [DecidableEq κ]
    (p : κ → FiniteLaw X) {v : κ → X} (hv : (FiniteLaw.independent p).weight v ≠ 0) (j : κ) :
    (p j).weight (v j) ≠ 0 := by
  intro h
  apply hv
  simp only [FiniteLaw.independent]
  exact prod_eq_zero (mem_univ j) h

end GelfondSarnak.PisotNumeration.COst
