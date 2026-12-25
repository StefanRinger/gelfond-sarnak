import GelfondSarnak.SpectralGap.BinBases
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The torus and line cases for a powered binary substitution

Paper: e:binary-proof. All cases of the second eigenvalue of modulus at least three, equal to
one, or equal to zero.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

theorem bin_integerLineFrequency (v : Fin 2 → ℕ) (k : Fin 2 → ℤ) :
    integerLineFrequency (binDir v) k = binLineFreq v k := by
  simp [integerLineFrequency, binDir, binLineFreq, Fin.sum_univ_two]

theorem bin_eigen_pair (σ : Substitution (Fin 2)) (lam β : ℝ)
    (htr : lam + β = (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1)
    (hdet : lam * β = (incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
      incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0) :
    BinEigen σ lam ![(incidenceMatrix σ 0 1 : ℝ), lam - incidenceMatrix σ 0 0] := by
  unfold BinEigen
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hβ : β = (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1 - lam := by linarith
  rw [hβ] at hdet
  constructor
  · ring
  · linear_combination hdet

theorem bin_row_eq_zero (k : Fin 2 → ℤ) (b x y : ℝ) (hb : b ≠ 0) (hxy : x ≠ y)
    (h1 : (k 0 : ℝ) * b + k 1 * x = 0) (h2 : (k 0 : ℝ) * b + k 1 * y = 0) : k = 0 := by
  have h3 : (k 1 : ℝ) * (x - y) = 0 := by linarith
  have h4 : (k 1 : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hxy)
  rw [h4, zero_mul, add_zero] at h1
  have h5 : (k 0 : ℝ) = 0 := (mul_eq_zero.mp h1).resolve_right hb
  ext i
  fin_cases i
  · exact_mod_cast h5
  · exact_mod_cast h4

/-- Paper: e:binary-matrix-products on the full letter torus. -/
theorem bin_torus_case (σ : Substitution (Fin 2)) (lam β : ℝ) (h : BinData σ lam β)
    (hcase : 3 ≤ |β| ∨ β = 1 ∨ β = 0) :
    BaseSubproducts (letterTorusHaar 2) id σ lam := by
  have hb0 : (incidenceMatrix σ 0 1 : ℝ) ≠ 0 := by exact_mod_cast h.hb.ne'
  have hlb : lam ≠ β := by
    intro he; have := h.hβ; rw [← he] at this; exact absurd (le_abs_self lam) (not_le.mpr this)
  have hl3 : 3 ≤ |lam| := (by linarith [h.h4] : (3 : ℝ) ≤ lam).trans (le_abs_self _)
  have e1 := bin_eigen_pair σ lam β h.htr h.hdet
  have e2 := bin_eigen_pair σ β lam (by linarith [h.htr]) (by linarith [h.hdet])
  rcases hcase with h3 | hcase
  · refine bin_base_subproducts binTorusBase σ lam (by linarith [h.h4]) id id
      (fun k x => binTorusBase_char k x) (fun k => k = 0) Set.univ 0
      (bin_expanding_majorant σ lam β h h3) (fun _ _ _ => Set.mem_univ _) ?_
      (fun j => bin_small_row σ h.hb h.hc j)
    intro k hk
    by_cases hp : binPair ![(incidenceMatrix σ 0 1 : ℝ), lam - incidenceMatrix σ 0 0] k = 0
    · refine bin_torus_lacunary σ β _ e2 h3 k ?_
      intro hq
      apply hk
      simp only [binPair_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hp hq
      exact bin_row_eq_zero k _ _ _ hb0 (by intro he; exact hlb (by linarith)) hp hq
    · exact bin_torus_lacunary σ lam _ e1 hl3 k hp
  · obtain ⟨L, v, hL, hv, hev, ⟨hv0, hv1⟩, hcov⟩ := bin_exists_perron_direction σ lam β h hcase
    refine bin_base_subproducts binTorusBase σ lam (by linarith [h.h4]) id id
      (fun k x => binTorusBase_char k x) _ _ 1
      (bin_fibre_majorant σ lam h.perron h.h4 L hL v hv hev) (fun j hj z => hcov z j hj) ?_
      (fun j => bin_small_row σ h.hb h.hc j)
    intro k hk
    refine bin_torus_lacunary σ lam _ e1 hl3 k ?_
    intro hp
    apply hk
    rw [bin_integerLineFrequency]
    simp only [binPair_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hp
    rw [← hv0, ← hv1] at hp
    unfold binLineFreq
    exact_mod_cast hp

/-- A rational root of an integral monic quadratic is an integer. -/
theorem bin_rational_root (x : ℚ) (T D : ℤ) (h : x ^ 2 - T * x + D = 0) :
    ∃ L : ℤ, (L : ℚ) = x := by
  have hint : IsIntegral ℤ x := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C T * Polynomial.X + Polynomial.C D, ?_, ?_⟩
    · monicity!
    · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      exact h
  exact IsIntegrallyClosed.isIntegral_iff.mp hint

/-- Paper: e:binary-matrix-products on a positive integral output line. -/
theorem bin_line_case (σ : Substitution (Fin 2)) (lam β : ℝ) (h : BinData σ lam β)
    (hcase : 3 ≤ |β| ∨ β = 1 ∨ β = 0) (u : Fin 2 → ℕ) (hu : ∀ i, 0 < u i) :
    BaseSubproducts circleHaar (fun t i => u i • t) σ lam := by
  have hbR : (0 : ℝ) < incidenceMatrix σ 0 1 := by exact_mod_cast h.hb
  have hb0 : (incidenceMatrix σ 0 1 : ℝ) ≠ 0 := hbR.ne'
  have hlb : lam ≠ β := by
    intro he; have := h.hβ; rw [← he] at this; exact absurd (le_abs_self lam) (not_le.mpr this)
  obtain ⟨hla, hld⟩ := bin_perron_gt_diag σ lam h.perron h.hb h.hc
  have hu0 : (0 : ℝ) < u 0 := by exact_mod_cast hu 0
  have hu1 : (0 : ℝ) < u 1 := by exact_mod_cast hu 1
  have htr := h.htr
  have hX := (bin_eigen_component σ lam β h.htr h.hdet (fun i => (u i : ℝ))).1
  have hW := (bin_eigen_component σ β lam (by linarith) (by linarith [h.hdet])
    (fun i => (u i : ℝ))).1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hX hW
  set X0 := ((incidenceMatrix σ 0 0 : ℝ) - β) * u 0 + incidenceMatrix σ 0 1 * u 1 with hX0
  set X1 := (incidenceMatrix σ 1 0 : ℝ) * u 0 + ((incidenceMatrix σ 1 1 : ℝ) - β) * u 1 with hX1
  set W0 := ((incidenceMatrix σ 0 0 : ℝ) - lam) * u 0 + incidenceMatrix σ 0 1 * u 1 with hW0
  set W1 := (incidenceMatrix σ 1 0 : ℝ) * u 0 + ((incidenceMatrix σ 1 1 : ℝ) - lam) * u 1 with hW1
  have hXpos : 0 < X0 := by
    have h1 : 0 < ((incidenceMatrix σ 0 0 : ℝ) - β) := by linarith
    have := mul_pos h1 hu0
    have := mul_pos hbR hu1
    linarith
  -- the Perron component of a row on the line
  have hXk : ∀ k : Fin 2 → ℤ, (incidenceMatrix σ 0 1 : ℝ) * binPair ![X0, X1] k =
      X0 * ((k 0 : ℝ) * incidenceMatrix σ 0 1 + k 1 * (lam - incidenceMatrix σ 0 0)) := by
    intro k
    simp only [binPair_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (k 1 : ℝ) * hX
  have hWk : ∀ k : Fin 2 → ℤ, (incidenceMatrix σ 0 1 : ℝ) * binPair ![W0, W1] k =
      W0 * ((k 0 : ℝ) * incidenceMatrix σ 0 1 + k 1 * (β - incidenceMatrix σ 0 0)) := by
    intro k
    simp only [binPair_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (k 1 : ℝ) * hW
  rcases hcase with h3 | hcase
  · by_cases hWz : W0 = 0
    · -- the output column is itself a Perron column
      have hW1z : W1 = 0 := by
        rw [hWz] at hW
        have : (incidenceMatrix σ 0 1 : ℝ) * W1 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hb0
      have hlamq : ∃ L : ℤ, (L : ℝ) = lam := by
        let q : ℚ := ((incidenceMatrix σ 0 0 : ℚ) * u 0 + incidenceMatrix σ 0 1 * u 1) / u 0
        have hq : (q : ℝ) = lam := by
          simp only [q]; push_cast
          rw [div_eq_iff hu0.ne']
          rw [hW0] at hWz
          linarith
        have hroot : q ^ 2 - (((incidenceMatrix σ 0 0 : ℤ) + incidenceMatrix σ 1 1 : ℤ) : ℚ) * q +
            (((incidenceMatrix σ 0 0 : ℤ) * incidenceMatrix σ 1 1 -
              incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0 : ℤ) : ℚ) = 0 := by
          have : ((q ^ 2 - (((incidenceMatrix σ 0 0 : ℤ) + incidenceMatrix σ 1 1 : ℤ) : ℚ) * q +
            (((incidenceMatrix σ 0 0 : ℤ) * incidenceMatrix σ 1 1 -
              incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0 : ℤ) : ℚ) : ℚ) : ℝ) = 0 := by
            push_cast
            rw [hq]
            linear_combination lam * htr - h.hdet
          exact_mod_cast this
        obtain ⟨L, hL⟩ := bin_rational_root q _ _ hroot
        exact ⟨L, by rw [← hq, ← hL]; push_cast; rfl⟩
      obtain ⟨L, hL⟩ := hlamq
      have hev : ∀ i, ∑ j, (incidenceMatrix σ i j : ℤ) * u j = L * u i := by
        intro i
        rw [Fin.sum_univ_two]
        rw [hW0, ← hL] at hWz
        rw [hW1, ← hL] at hW1z
        fin_cases i
        · have : (incidenceMatrix σ 0 0 : ℝ) * u 0 + incidenceMatrix σ 0 1 * u 1 = L * u 0 := by
            linarith
          exact_mod_cast this
        · have : (incidenceMatrix σ 1 0 : ℝ) * u 0 + incidenceMatrix σ 1 1 * u 1 = L * u 1 := by
            linarith
          exact_mod_cast this
      have hzero : incidenceTorusAction σ 0 = 0 := by
        rw [← integerTorusHom_incidence]; exact map_zero _
      refine bin_base_subproducts binCircleBase σ lam (by linarith [h.h4]) _ (binLineFreq u)
        (binCircleBase_char u) _ _ 0
        (bin_fibre_majorant σ lam h.perron h.h4 L hL u hu hev) ?_ ?_
        (fun j => bin_small_line σ h.hb h.hc u hu j)
      · intro j _ t
        refine ⟨0, hzero, L ^ j • t, ?_⟩
        rw [← bin_action_iterate_affineLine σ L u hev 0 hzero j t]
        congr 1
        funext i
        simp [torusAffineLine, binDir]
      · intro k hk
        apply bin_line_lacunary σ lam β h.htr h.hdet h.h4 h.hβ u k
        left
        change binPair ![X0, X1] k ≠ 0
        rw [bin_integerLineFrequency] at hk
        have e0 : X0 = (lam - β) * u 0 := by rw [hX0]; rw [hW0] at hWz; linarith
        have e1 : X1 = (lam - β) * u 1 := by rw [hX1]; rw [hW1] at hW1z; linarith
        have : binPair ![X0, X1] k = (lam - β) * ((binLineFreq u k : ℤ) : ℝ) := by
          simp only [binPair_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, binLineFreq, e0, e1]
          push_cast; ring
        rw [this]
        exact mul_ne_zero (sub_ne_zero.mpr hlb) (by exact_mod_cast hk)
    · refine bin_base_subproducts binCircleBase σ lam (by linarith [h.h4]) _ (binLineFreq u)
        (binCircleBase_char u) (fun k => k = 0) Set.univ 0
        (bin_expanding_majorant σ lam β h h3) (fun _ _ _ => Set.mem_univ _) ?_
        (fun j => bin_small_line σ h.hb h.hc u hu j)
      intro k hk
      apply bin_line_lacunary σ lam β h.htr h.hdet h.h4 h.hβ u k
      change binPair ![X0, X1] k ≠ 0 ∨ (3 ≤ |β| ∧ binPair ![W0, W1] k ≠ 0)
      by_contra hcon
      simp only [not_or, not_and, not_not] at hcon
      obtain ⟨hp, hq⟩ := hcon
      have hq := hq h3
      have p1 := hXk k
      have p2 := hWk k
      rw [hp, mul_zero] at p1
      rw [hq, mul_zero] at p2
      apply hk
      exact bin_row_eq_zero k _ _ _ hb0 (by intro he; exact hlb (by linarith))
        ((mul_eq_zero.mp p1.symm).resolve_left hXpos.ne')
        ((mul_eq_zero.mp p2.symm).resolve_left hWz)
  · obtain ⟨L, v, hL, hv, hev, ⟨hv0, hv1⟩, hcov⟩ := bin_exists_perron_direction σ lam β h hcase
    refine bin_base_subproducts binCircleBase σ lam (by linarith [h.h4]) _ (binLineFreq u)
      (binCircleBase_char u) _ _ 1
      (bin_fibre_majorant σ lam h.perron h.h4 L hL v hv hev) (fun j hj t => hcov _ j hj) ?_
      (fun j => bin_small_line σ h.hb h.hc u hu j)
    intro k hk
    apply bin_line_lacunary σ lam β h.htr h.hdet h.h4 h.hβ u k
    left
    change binPair ![X0, X1] k ≠ 0
    intro hp
    apply hk
    have p1 := hXk k
    rw [hp, mul_zero] at p1
    have p2 := (mul_eq_zero.mp p1.symm).resolve_left hXpos.ne'
    rw [← hv0, ← hv1] at p2
    rw [bin_integerLineFrequency]
    unfold binLineFreq
    exact_mod_cast p2

end GelfondSarnak.Spectral
