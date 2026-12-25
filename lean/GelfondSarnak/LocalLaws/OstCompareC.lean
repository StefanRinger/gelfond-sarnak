import GelfondSarnak.LocalLaws.OstCompareB

/-!
# (cllt:o-compare), the expansion of the smoothed readouts

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions": "There are at most
`(3K)^{2D+1}` terms per residue after smoothing, of modulus at most `A_*^D`. […] The digit terms
with `λ = 0` coincide exactly with those on the `U` side, including all nontrivial
cancellations."

* `ost_expand_V`, `ost_expand_U`: the smoothed products as trigonometric sums in `V`, `U`;
* `ost_V_side`, `ost_U_side`: both sides against the common main term `A^r T₀`
  (`T₀ = ∑_{λ(k) = 0} ∏_l f̂_l(k_l)`), with explicit errors.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix UnitAddTorus
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_eR_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ∏ l ∈ s, eR (f l) = eR (∑ l ∈ s, f l) := by
  unfold eR; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]

theorem ost_mFourier_YA (k : Fin 1 → ℤ) (x : ℝ) :
    mFourier k (ostProj (fun _ : Fin 1 => x)) = eR ((k 0 : ℝ) * x) := by
  rw [ost_mFourier_proj]; simp

theorem ost_mFourier_YD (κ : Fin 2 → ℤ) (v : ℝ) (h : ℕ) :
    mFourier κ (ostProj (v • bvec a h)) = eR ((castZ2 κ ⬝ᵥ bvec a h) * v) := by
  rw [ost_mFourier_proj]; congr 1
  simp [dotProduct, Fin.sum_univ_two, castZ2]; ring

/-- The product of the smoothed digit readouts at `v b_{i_l+1}` as a trigonometric sum. -/
theorem ost_expand_digits {r : ℕ} (i : Fin r → ℕ) (fh : Fin r → (Fin 2 → ℤ) → ℂ)
    (fK : Fin r → UnitAddTorus (Fin 2) → ℂ) (Kb : Finset (Fin 2 → ℤ))
    (hfK : ∀ l y, fK l y = ∑ κ ∈ Kb, fh l κ * mFourier κ y) (v : ℝ) :
    ∏ l, fK l (ostProj (v • bvec a (i l + 1))) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin r => Kb),
        (∏ l, fh l (p l)) * eR (ostLam a i p * v) := by
  simp_rw [hfK, ost_mFourier_YD]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib, ost_eR_prod]
  congr 2
  unfold ostLam
  rw [Finset.sum_mul]

/-- The smoothed arc readout times the smoothed digit readouts at `V`. -/
theorem ost_expand_V {r : ℕ} (i : Fin r → ℕ) (gh : (Fin 1 → ℤ) → ℂ)
    (gK : UnitAddTorus (Fin 1) → ℂ) (Kb1 : Finset (Fin 1 → ℤ))
    (hgK : ∀ x, gK x = ∑ k ∈ Kb1, gh k * mFourier k x)
    (fh : Fin r → (Fin 2 → ℤ) → ℂ) (fK : Fin r → UnitAddTorus (Fin 2) → ℂ)
    (Kb : Finset (Fin 2 → ℤ)) (hfK : ∀ l y, fK l y = ∑ κ ∈ Kb, fh l κ * mFourier κ y)
    (d : ℕ) (V : ℝ) :
    gK (ostProj (fun _ : Fin 1 => alpha a * V / d)) *
        ∏ l, fK l (ostProj (V • bvec a (i l + 1))) =
      ∑ k ∈ Kb1, ∑ p ∈ Fintype.piFinset (fun _ : Fin r => Kb),
        gh k * (∏ l, fh l (p l)) * eR (((k 0 : ℝ) * alpha a / d + ostLam a i p) * V) := by
  rw [ost_expand_digits i fh fK Kb hfK, hgK, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ost_mFourier_YA]
  have : eR ((k 0 : ℝ) * (alpha a * V / d)) * eR (ostLam a i p * V) =
      eR (((k 0 : ℝ) * alpha a / d + ostLam a i p) * V) := by
    rw [← ost_eR_add]; congr 1; ring
  rw [← this]; ring

/-- The mass of the expanded digit coefficients. -/
theorem ost_mass_digits {r : ℕ} (fh : Fin r → (Fin 2 → ℤ) → ℂ) (Kb : Finset (Fin 2 → ℤ))
    {M : ℝ} (hM : ∀ l, ∑ κ ∈ Kb, ‖fh l κ‖ ≤ M) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin r => Kb), ‖∏ l, fh l (p l)‖ ≤ M ^ r := by
  simp_rw [norm_prod]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin r => Kb) (f := fun l κ => ‖fh l κ‖)]
  calc ∏ l, ∑ κ ∈ Kb, ‖fh l κ‖ ≤ ∏ _l : Fin r, M :=
        Finset.prod_le_prod₀ (fun l _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          fun l _ => hM l
    _ = M ^ r := by simp

end GelfondSarnak.LocalLaws
