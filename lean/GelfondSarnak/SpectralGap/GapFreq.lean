import GelfondSarnak.SpectralGap.GapReal
import GelfondSarnak.SpectralGap.GapTaylor
import GelfondSarnak.SpectralGap.GapFibre
import GelfondSarnak.Spectral.PerronParseval

/-!
# Frequencies of the Fourier products in eigenvector coordinates

Paper: e:prefix, e:gram. Pairing the prefix count rows of `σ^n(i)` with the eigenvectors gives
the velocities of the Taylor families: bounded for stable roots, bounded after division by
`α^n` for unstable roots. Translating by a real vector multiplies each position character by
the exponential of these pairings, so the Fourier product along a stable or unstable leaf is a
Taylor family. Parseval bounds the coefficient matrices.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate

variable {d : ℕ} (σ : Substitution (Fin d))

/-- The integral incidence matrix. -/
def gapM : Matrix (Fin d) (Fin d) ℤ := fun i j => (incidenceMatrix σ i j : ℤ)

theorem gap_det_ne_zero (hirr : IrreducibleIncidence σ) (hd : 2 ≤ d) : (gapM σ).det ≠ 0 := by
  intro h0
  apply gap_zero_not_mem σ hd hirr
  have hq : (rationalIncidence σ).det = 0 := by
    have h := (Int.castRingHom ℚ).map_det (gapM σ)
    rw [h0, map_zero] at h
    rw [h]; congr 1
  have h1 : ((rationalIncidence σ).charpoly).coeff 0 = 0 := by
    have := Matrix.det_eq_sign_charpoly_coeff (rationalIncidence σ)
    rw [hq] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact h
  rw [incidenceRoots, Multiset.mem_toFinset, Polynomial.mem_roots
    (Matrix.charpoly_monic _).ne_zero, gap_charpoly_map, Polynomial.IsRoot,
    Polynomial.eval_map, Polynomial.eval₂_at_zero, h1, map_zero]

theorem gap_det_pow_ne_zero (hirr : IrreducibleIncidence σ) (hd : 2 ≤ d) (n : ℕ) :
    (gapM σ ^ n).det ≠ 0 := by
  rw [Matrix.det_pow]; exact pow_ne_zero _ (gap_det_ne_zero σ hirr hd)

theorem integerTorusHom_gapM_pow (n : ℕ) :
    (integerTorusHom (gapM σ ^ n) : GapT d → GapT d) = (incidenceTorusAction σ)^[n] := by
  induction n with
  | zero =>
      funext x i
      simp [integerTorusHom, Matrix.one_apply, ite_smul]
  | succ n ih =>
      funext x
      rw [pow_succ', integerTorusHom_mul, Function.iterate_succ_apply', ih]
      congr 1

theorem gapLam_eq_count (v : Fin d → ℂ) (w : List (Fin d)) :
    gapLam v w = ∑ a, (w.count a : ℂ) * v a := by
  have := gapLam_eq_pre v w w.length
  rw [List.take_length] at this
  rw [this]; simp [gapPre]

/-- The eigenvector pairing transforms by the root under the substitution. -/
theorem gapLam_eigvec (α : GapRoot σ) (a : Fin d) :
    gapLam (gapEigvec σ α) (σ a) = (α : ℂ) * gapEigvec σ α a := by
  have h := congrFun (gapEigvec_spec σ α) a
  rw [gapLam_eq_count]
  simp only [Matrix.mulVec, dotProduct, complexIncidence, Matrix.map_apply, incidenceMatrix,
    Pi.smul_apply, smul_eq_mul] at h
  exact h

/-- A bound for the pairings of the prefixes of the images of letters. -/
def gapPreC (α : GapRoot σ) : ℝ :=
  ∑ a, ∑ s ∈ Finset.range (σ a).length, ‖gapLam (gapEigvec σ α) ((σ a).take s)‖

theorem gapPreC_spec (α : GapRoot σ) (a : Fin d) (s : ℕ) (hs : s < (σ a).length) :
    ‖gapLam (gapEigvec σ α) ((σ a).take s)‖ ≤ gapPreC σ α := by
  unfold gapPreC
  calc ‖gapLam (gapEigvec σ α) ((σ a).take s)‖
      ≤ ∑ s ∈ Finset.range (σ a).length, ‖gapLam (gapEigvec σ α) ((σ a).take s)‖ :=
        Finset.single_le_sum (f := fun s => ‖gapLam (gapEigvec σ α) ((σ a).take s)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hs)
    _ ≤ _ := Finset.single_le_sum
        (f := fun a => ∑ s ∈ Finset.range (σ a).length, ‖gapLam (gapEigvec σ α) ((σ a).take s)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)

theorem gapPreC_nonneg (α : GapRoot σ) : 0 ≤ gapPreC σ α :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem gap_prefix_bound (α : GapRoot σ) (n : ℕ) (i : Fin d) (r : ℕ)
    (hr : r < (iterateSubstitution σ n i).length) :
    ‖gapLam (gapEigvec σ α) ((iterateSubstitution σ n i).take r)‖ ≤
      gapPreC σ α * ∑ j ∈ Finset.range n, ‖(α : ℂ)‖ ^ j :=
  gap_prefix_pairing_bound σ _ _ (gapLam_eigvec σ α) _ (gapPreC_spec σ α) n i r hr

/-- Stable velocities are bounded. -/
theorem gap_stable_bound (α : GapRoot σ) (hα : ‖(α : ℂ)‖ < 1) (n : ℕ) (i : Fin d) (r : ℕ)
    (hr : r < (iterateSubstitution σ n i).length) :
    ‖gapLam (gapEigvec σ α) ((iterateSubstitution σ n i).take r)‖ ≤
      gapPreC σ α / (1 - ‖(α : ℂ)‖) := by
  refine (gap_prefix_bound σ α n i r hr).trans ?_
  rw [le_div_iff₀ (by linarith), mul_assoc]
  refine mul_le_of_le_one_right (gapPreC_nonneg σ α) ?_
  rw [geom_sum_mul_neg]
  have : 0 ≤ ‖(α : ℂ)‖ ^ n := by positivity
  linarith

/-- Unstable velocities are bounded after division by `α^n`. -/
theorem gap_unstable_bound (α : GapRoot σ) (hα : 1 < ‖(α : ℂ)‖) (n : ℕ) (i : Fin d) (r : ℕ)
    (hr : r < (iterateSubstitution σ n i).length) :
    ‖(α : ℂ) ^ n‖⁻¹ * ‖gapLam (gapEigvec σ α) ((iterateSubstitution σ n i).take r)‖ ≤
      gapPreC σ α / (‖(α : ℂ)‖ - 1) := by
  have hpos : 0 < ‖(α : ℂ)‖ ^ n := by positivity
  rw [norm_pow]
  calc (‖(α : ℂ)‖ ^ n)⁻¹ * ‖gapLam (gapEigvec σ α) ((iterateSubstitution σ n i).take r)‖
      ≤ (‖(α : ℂ)‖ ^ n)⁻¹ * (gapPreC σ α * ∑ j ∈ Finset.range n, ‖(α : ℂ)‖ ^ j) :=
        mul_le_mul_of_nonneg_left (gap_prefix_bound σ α n i r hr) (by positivity)
    _ ≤ gapPreC σ α / (‖(α : ℂ)‖ - 1) := by
        rw [le_div_iff₀ (by linarith)]
        have hg : (∑ j ∈ Finset.range n, ‖(α : ℂ)‖ ^ j) * (‖(α : ℂ)‖ - 1) =
            ‖(α : ℂ)‖ ^ n - 1 := geom_sum_mul _ _
        have h0 := gapPreC_nonneg σ α
        calc (‖(α : ℂ)‖ ^ n)⁻¹ * (gapPreC σ α * ∑ j ∈ Finset.range n, ‖(α : ℂ)‖ ^ j) *
              (‖(α : ℂ)‖ - 1) = gapPreC σ α * ((‖(α : ℂ)‖ ^ n - 1) / ‖(α : ℂ)‖ ^ n) := by
              rw [← hg]; field_simp
          _ ≤ gapPreC σ α * 1 := by
              gcongr; rw [div_le_one hpos]; linarith
          _ = gapPreC σ α := mul_one _

/-- A real translation pairs with a prefix row through eigenvector coordinates. -/
theorem gap_pre_dot (hirr : IrreducibleIncidence σ) (w : List (Fin d)) (r : ℕ)
    (y : Fin d → ℝ) :
    ∑ a, (gapPre w r a : ℂ) * (y a : ℂ) =
      ∑ α, gapXi hirr α (gapOfReal y) * gapLam (gapEigvec σ α) (w.take r) := by
  have h := gap_dot_eq hirr (fun a => (gapPre w r a : ℂ)) (gapOfReal y)
  simp only [dotProduct, gapOfReal] at h
  rw [h]
  apply Finset.sum_congr rfl; intro α _
  rw [gapLam_eq_pre]

/-- Paper: e:gram. Along a leaf the Fourier product is an exponential Taylor family. -/
theorem gap_product_leaf (hirr : IrreducibleIncidence σ) (p : GapRoot σ → Prop) [DecidablePred p]
    (n : ℕ) (u : GapT d) (y : Fin d → ℝ) (c : {α // p α} → ℂ)
    (hc : ∀ α : {α // p α}, ∀ i r, r < (iterateSubstitution σ n i).length →
      c α * gapLam (gapEigvec σ α.1) ((iterateSubstitution σ n i).take r) =
        gapXi hirr α.1 (gapOfReal y) * gapLam (gapEigvec σ α.1) ((iterateSubstitution σ n i).take r))
    (hy : ∀ α, ¬ p α → gapXi hirr α (gapOfReal y) = 0) (ζ : {α // p α} → ℂ)
    (vel : Fin d → ℕ → {α // p α} → ℂ)
    (hvel : ∀ i r α, vel i r α * ζ α =
      c α * gapLam (gapEigvec σ α.1) ((iterateSubstitution σ n i).take r)) :
    additiveFourierProduct σ n (u + gapPi y) = gapTaySum σ n vel u ζ := by
  apply gapTaySum_eq_product
  intro i r hr
  rw [gap_pre_dot σ hirr, ← Fintype.sum_subtype_add_sum_subtype p]
  have h2 : ∑ α : {α // ¬ p α}, gapXi hirr α.1 (gapOfReal y) *
      gapLam (gapEigvec σ α.1) ((iterateSubstitution σ n i).take r) = 0 :=
    Finset.sum_eq_zero fun α _ => by rw [hy α.1 α.2, zero_mul]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl; intro α _
  rw [hvel, hc α i r hr]

/-- A uniform weight for the coefficient bounds. -/
def gapWt {ι : Type} [Fintype ι] (R : ℝ) (b : ι → ℕ) : ℝ := ∏ α, R ^ b α / (b α).factorial

theorem gapWt_nonneg {ι : Type} [Fintype ι] {R : ℝ} (hR : 0 ≤ R) (b : ι → ℕ) : 0 ≤ gapWt R b :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem norm_gapExpCoef_le {ι : Type} [Fintype ι] (c : ι → ℂ) {R : ℝ}
    (hc : ∀ α, ‖c α‖ ≤ R) (b : ι → ℕ) : ‖gapExpCoef c b‖ ≤ gapWt R b := by
  rw [norm_gapExpCoef, gapWt]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun α _ =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc α) _) (by positivity)

theorem summable_gapWt {ι : Type} [Fintype ι] (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) :
    Summable fun b : ι → ℕ => x ^ gapDeg b * gapWt R b ^ 2 := by
  have hf : ∀ α : ι, Summable fun n : ℕ => ‖((x * R ^ 2) ^ n / ((n.factorial : ℝ) ^ 2) : ℝ)‖ := by
    intro α
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (Real.summable_pow_div_factorial (x * R ^ 2))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    nlinarith
  have h := (gap_pi_prod (𝕜 := ℝ) (fun _ n => (x * R ^ 2) ^ n / ((n.factorial : ℝ) ^ 2)) hf).2
  refine h.summable.congr fun b => ?_
  simp only [gapWt, gapDeg]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro α _
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; ring

end GelfondSarnak.Spectral
