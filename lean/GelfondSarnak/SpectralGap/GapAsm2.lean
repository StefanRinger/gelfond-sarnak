import GelfondSarnak.SpectralGap.GapAsm1
import GelfondSarnak.SpectralGap.GapSep
import GelfondSarnak.SpectralGap.GapTr
import GelfondSarnak.SpectralGap.GapFamH3
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The cone constant from the periodic test

Paper: e:period-test (proof), e:test. With `s_a = ∏ α^{q a_α}` over stable roots and
`u_b = ∏ α^{-q b_α}` over unstable roots, the test says that no product
`s_a u_b θ^{-q/2} ν` has modulus one for an eigenvalue `ν` of `B_q(z*)`. Hence there is
`0 < κ < 1/6` separating all these moduli from the annulus `1 - 4κ < |·| < 1 + 4κ`, with only
finitely many outside it; this holds for every list of eigenvalues.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix Polynomial
open scoped BigOperators ComplexConjugate

variable {d : ℕ} (σ : Substitution (Fin d))

/-- Stable multipliers `α^q`. -/
def gapSv (q : ℕ) : GapS σ → ℂ := fun α => ((α.1 : ℂ)) ^ q

/-- Unstable multipliers `α^{-q}`. -/
def gapUv (q : ℕ) : GapU σ → ℂ := fun α => (((α.1 : ℂ)) ^ q)⁻¹

/-- The normalization `θ^{-q/2}`. -/
def gapSθ (θ : ℝ) (q : ℕ) : ℝ := (Real.sqrt θ ^ q)⁻¹

/-- The normalized constant matrix `θ^{-q/2} B_q(z*)`. -/
def gapA0 (θ : ℝ) (q : ℕ) (z : GapT d) : Matrix (Fin d) (Fin d) ℂ :=
  ((gapSθ θ q : ℝ) : ℂ) • additiveFourierProduct σ q z

theorem norm_gapSv_lt (q : ℕ) (hq : 1 ≤ q) (α : GapS σ) : ‖gapSv σ q α‖ < 1 := by
  rw [gapSv, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) α.2 (by omega)

theorem norm_gapUv_lt (q : ℕ) (hq : 1 ≤ q) (α : GapU σ) : ‖gapUv σ q α‖ < 1 := by
  rw [gapUv, norm_inv, norm_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ α.2 (by omega))

/-- The exponent function of the test. -/
def gapMexp (a : GapS σ → ℕ) (b : GapU σ → ℕ) (β : ℂ) : ℕ :=
  if h : β ∈ incidenceRoots σ then
    (if h' : ‖β‖ < 1 then a ⟨⟨β, h⟩, h'⟩ else if h'' : 1 < ‖β‖ then b ⟨⟨β, h⟩, h''⟩ else 0)
  else 0

theorem gap_prod_conjFactor (hhyp : HyperbolicIncidence σ) (q : ℕ) (a : GapS σ → ℕ)
    (b : GapU σ → ℕ) :
    ∏ β ∈ incidenceRoots σ, conjFactor β ^ (q * gapMexp σ a b β) =
      ‖gapMono (gapSv σ q) a‖ * ‖gapMono (gapUv σ q) b‖ := by
  set F : ℂ → ℝ := fun β => conjFactor β ^ (q * gapMexp σ a b β)
  rw [← Finset.prod_coe_sort (incidenceRoots σ) F]
  change ∏ α : GapRoot σ, F α = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun α : GapRoot σ => ‖(α : ℂ)‖ < 1)]
  have hU : ∀ α : GapRoot σ, ¬ (‖(α : ℂ)‖ < 1) ↔ 1 < ‖(α : ℂ)‖ := fun α =>
    ⟨fun h => lt_of_le_of_ne (not_lt.1 h) (hhyp α.1 α.2).symm, fun h => not_lt.2 h.le⟩
  rw [show (∏ α : {α : GapRoot σ // ¬ ‖(α : ℂ)‖ < 1}, F α.1) = ∏ α : GapU σ, F α.1 from
    Fintype.prod_equiv (Equiv.subtypeEquivRight hU) _ _ (fun _ => rfl)]
  congr 1
  · rw [norm_gapMono]
    refine Fintype.prod_congr _ _ fun α => ?_
    have hα := α.2
    simp only [F, gapMexp, dif_pos α.1.2, dif_pos hα, gapSv, norm_pow, conjFactor]
    have : min ‖(α.1 : ℂ)‖ ‖(α.1 : ℂ)‖⁻¹ = ‖(α.1 : ℂ)‖ := by
      apply min_eq_left
      rcases (norm_nonneg ((α.1 : ℂ))).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact le_trans hα.le ((one_le_inv₀ h0).2 hα.le)
    rw [this, pow_mul]
  · rw [norm_gapMono]
    refine Fintype.prod_congr _ _ fun α => ?_
    have hα : 1 < ‖(α.1 : ℂ)‖ := α.2
    have hn : ¬ ‖(α.1 : ℂ)‖ < 1 := not_lt.2 hα.le
    simp only [F, gapMexp, dif_pos α.1.2, dif_neg hn, dif_pos hα, gapUv, norm_inv, norm_pow,
      conjFactor]
    have : min ‖(α.1 : ℂ)‖ ‖(α.1 : ℂ)‖⁻¹ = ‖(α.1 : ℂ)‖⁻¹ := by
      apply min_eq_right
      exact le_trans (inv_le_one_of_one_le₀ hα.le) hα.le
    rw [this, pow_mul, inv_pow]

theorem gapSθ_pos (θ : ℝ) (hθ : 0 < θ) (q : ℕ) : 0 < gapSθ θ q := by
  unfold gapSθ; have := Real.sqrt_pos.2 hθ; positivity

/-- Paper: e:test. No product `s_a u_b ν` has modulus one for an eigenvalue `ν` of
`θ^{-q/2} B_q(z*)`. -/
theorem gap_test_ne (hhyp : HyperbolicIncidence σ) (θ : ℝ) (hθ : 0 < θ) (q : ℕ) (z : GapT d)
    (htest : PeriodTest σ θ q z) (ν : ℂ) (hν : (gapA0 σ θ q z - Matrix.scalar (Fin d) ν).det = 0)
    (a : GapS σ → ℕ) (b : GapU σ → ℕ) :
    ‖gapMono (gapSv σ q) a * gapMono (gapUv σ q) b * ν‖ ≠ 1 := by
  set s := gapSθ θ q
  have hs := gapSθ_pos θ hθ q
  set μ := ν / (s : ℂ)
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hνμ : ν = (s : ℂ) * μ := by rw [mul_div_cancel₀ _ hsc]
  have hdet : (Matrix.scalar (Fin d) μ - additiveFourierProduct σ q z).det = 0 := by
    have : gapA0 σ θ q z - Matrix.scalar (Fin d) ν =
        (-(s : ℂ)) • (Matrix.scalar (Fin d) μ - additiveFourierProduct σ q z) := by
      rw [gapA0, hνμ]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [this, Matrix.det_smul] at hν
    rcases mul_eq_zero.1 hν with h | h
    · exact absurd (pow_eq_zero_iff'.1 h).1 (neg_ne_zero.2 hsc)
    · exact h
  have hspec : μ ∈ spectrum ℂ (additiveFourierProduct σ q z) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot, Matrix.eval_charpoly]
    exact hdet
  have ht := htest μ hspec (gapMexp σ a b)
  rw [gap_prod_conjFactor σ hhyp q a b] at ht
  intro h1
  apply ht
  rw [hνμ, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at h1
  rw [gap_rpow_half hθ.le]
  have hs' : s * (Real.sqrt θ ^ q) = 1 := by
    simp only [s, gapSθ]
    exact inv_mul_cancel₀ (by have := Real.sqrt_pos.2 hθ; positivity)
  generalize ‖gapMono (gapSv σ q) a‖ = X at h1 ⊢
  generalize ‖gapMono (gapUv σ q) b‖ = Y at h1 ⊢
  generalize Real.sqrt θ ^ q = W at hs' ⊢
  calc ‖μ‖ * (X * Y) = (X * Y * (s * ‖μ‖)) * W := by
        calc ‖μ‖ * (X * Y) = ‖μ‖ * (X * Y) * (s * W) := by rw [hs', mul_one]
          _ = _ := by ring
    _ = W := by rw [show X * Y * (s * ‖μ‖) = 1 by rw [← h1], one_mul]

/-- Paper: e:period-test. The cone constant. -/
theorem gap_test_kappa (hhyp : HyperbolicIncidence σ) (θ : ℝ) (hθ : 0 < θ) (q : ℕ)
    (hq : 1 ≤ q) (z : GapT d) (htest : PeriodTest σ θ q z) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 6 ∧ ∀ δ : Fin d → ℂ,
      (∀ i, (gapA0 σ θ q z - Matrix.scalar (Fin d) (δ i)).det = 0) →
      (∀ a b i, ‖gapMono (gapSv σ q) a * gapMono (gapUv σ q) b * δ i‖ ≤ 1 - 4 * κ ∨
        1 + 4 * κ ≤ ‖gapMono (gapSv σ q) a * gapMono (gapUv σ q) b * δ i‖) ∧
      {p : GapTrIdx (GapS σ) (GapU σ) d | 1 + 4 * κ ≤
        ‖gapMono (gapSv σ q) p.1 * gapMono (gapUv σ q) p.2.1 * δ p.2.2‖}.Finite := by
  classical
  set A0 := gapA0 σ θ q z
  set T : Finset ℂ := A0.charpoly.roots.toFinset
  have hmemT : ∀ ν, (A0 - Matrix.scalar (Fin d) ν).det = 0 → ν ∈ T := by
    intro ν hν
    rw [Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic A0).ne_zero, IsRoot,
      Matrix.eval_charpoly, ← neg_sub, Matrix.det_neg, hν, mul_zero]
  have hTdet : ∀ ν ∈ T, (A0 - Matrix.scalar (Fin d) ν).det = 0 := by
    intro ν hν
    rw [Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic A0).ne_zero, IsRoot,
      Matrix.eval_charpoly] at hν
    rw [← neg_sub, Matrix.det_neg, hν, mul_zero]
  set ν : Fin T.card → ℂ := fun i => (T.equivFin.symm i : ℂ)
  have hν : ∀ a b i, ‖gapMono (gapSv σ q) a * gapMono (gapUv σ q) b * ν i‖ ≠ 1 :=
    fun a b i => gap_test_ne σ hhyp θ hθ q z htest _ (hTdet _ (T.equivFin.symm i).2) a b
  obtain ⟨κ, hκ0, hκ1, hdich, hfin⟩ := gap_separation (gapSv σ q) (norm_gapSv_lt σ q hq)
    (gapUv σ q) (norm_gapUv_lt σ q hq) ν hν
  refine ⟨κ, hκ0, hκ1, fun δ hδ => ?_⟩
  have hj : ∀ i, ν (T.equivFin ⟨δ i, hmemT _ (hδ i)⟩) = δ i := fun i => by simp [ν]
  refine ⟨fun a b i => by rw [← hj i]; exact hdich a b _, ?_⟩
  refine (Set.finite_iUnion fun i : Fin d => hfin.image fun p => (p.1, (p.2.1, i))).subset ?_
  intro p hp
  refine Set.mem_iUnion.2 ⟨p.2.2, ⟨(p.1, (p.2.1, T.equivFin ⟨δ p.2.2, hmemT _ (hδ _)⟩)), ?_, rfl⟩⟩
  show 1 + 4 * κ ≤ ‖gapMono (gapSv σ q) p.1 * gapMono (gapUv σ q) p.2.1 * ν _‖
  rw [hj]; exact hp

end GelfondSarnak.Spectral
