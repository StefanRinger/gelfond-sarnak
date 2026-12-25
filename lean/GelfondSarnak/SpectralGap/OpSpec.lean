import GelfondSarnak.SpectralGap.OpDim
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectral facts for e:operator

Paper: e:operator. Two ingredients:

* a finite-dimensional complex operator all of whose eigenvalues have modulus `< 1` has
  powers tending to zero pointwise (Gelfand's formula);
* an almost-eigenvector `L y = μ y + ν` with `ν ∈ N` and `|μ| ≤ 1` lies in `N`
  (its orbit is bounded); hence the eigenvalues of `π ∘ L` on `Nᗮ` have modulus `> 1`.

We also record a basis bound for finite-dimensional subspaces.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Filter Topology Module

open scoped NNReal ENNReal

/-- Paper: e:operator (contracting inverse). Powers of a finite-dimensional complex operator
whose eigenvalues all have modulus `< 1` tend to zero pointwise. -/
theorem Op_tendsto_pow_apply_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (G : Module.End ℂ V)
    (hG : ∀ μ : ℂ, G.HasEigenvalue μ → ‖μ‖ < 1) (x : V) :
    Tendsto (fun n : ℕ => (G ^ n) x) atTop (𝓝 0) := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp only [Subsingleton.elim x 0, map_zero]
    exact tendsto_const_nhds
  let Gc : V →L[ℂ] V := LinearMap.toContinuousLinearMap G
  have hcoe : ∀ (n : ℕ) (v : V), (Gc ^ n) v = (G ^ n) v := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
        intro v
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih]
        rfl
  have hspec : spectralRadius ℂ Gc < (1 : ℝ≥0) := by
    refine spectrum.spectralRadius_lt_of_forall_lt Gc fun z hz => ?_
    rw [ContinuousLinearMap.spectrum_eq] at hz
    have hz' : z ∈ spectrum ℂ G := by
      convert hz using 2
      exact (LinearMap.coe_toContinuousLinearMap G).symm
    have := hG z (Module.End.hasEigenvalue_iff_mem_spectrum.2 hz')
    rw [← NNReal.coe_lt_coe]
    simpa using this
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hspec
  have hev := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius Gc).eventually
    (gt_mem_nhds hr1)
  have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr2
  have hbound : ∀ᶠ n : ℕ in atTop, ‖(G ^ n) x‖ ≤ (r : ℝ) ^ n * ‖x‖ := by
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn0 : n ≠ 0 := by omega
    have h3 : ‖Gc ^ n‖₊ < r ^ n := by
      rw [one_div, ← ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_lt_coe] at hn
      rw [← NNReal.rpow_inv_natCast_pow (‖Gc ^ n‖₊) hn0]
      exact pow_lt_pow_left₀ hn (by positivity) hn0
    have h2 : ‖Gc ^ n‖ ≤ (r : ℝ) ^ n := by
      have h4 : (‖Gc ^ n‖₊ : ℝ) < ((r ^ n : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 h3
      simp only [coe_nnnorm, NNReal.coe_pow] at h4
      exact h4.le
    calc ‖(G ^ n) x‖ = ‖(Gc ^ n) x‖ := by rw [hcoe]
      _ ≤ ‖Gc ^ n‖ * ‖x‖ := (Gc ^ n).le_opNorm x
      _ ≤ (r : ℝ) ^ n * ‖x‖ := by gcongr
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.2 hr1').mul_const ‖x‖

section Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Coordinates in a finite-dimensional subspace: a uniform bound for all continuous linear
maps by their values on a basis. -/
theorem Op_basis_bound (V : Submodule ℂ E) [FiniteDimensional ℂ V] :
    ∃ (k : ℕ) (b : Fin k → E) (K : ℝ), (∀ i, b i ∈ V) ∧ 0 ≤ K ∧
      ∀ (T : E →L[ℂ] F) (y : E), y ∈ V → ‖T y‖ ≤ K * ‖y‖ * ∑ i, ‖T (b i)‖ := by
  let bas := Module.finBasis ℂ V
  let e : V →L[ℂ] (Fin (finrank ℂ V) → ℂ) :=
    LinearMap.toContinuousLinearMap bas.equivFun.toLinearMap
  refine ⟨finrank ℂ V, fun i => (bas i : E), ‖e‖, fun i => (bas i).2, norm_nonneg e, ?_⟩
  intro T y hy
  have hsum : y = ∑ i, (bas.equivFun ⟨y, hy⟩ i) • (bas i : E) := by
    calc y = ((⟨y, hy⟩ : V) : E) := rfl
      _ = ((∑ i, (bas.equivFun ⟨y, hy⟩ i) • bas i : V) : E) := by rw [bas.sum_equivFun]
      _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul]
  have hc : ∀ i, ‖bas.equivFun ⟨y, hy⟩ i‖ ≤ ‖e‖ * ‖y‖ := by
    intro i
    calc ‖bas.equivFun ⟨y, hy⟩ i‖ ≤ ‖e ⟨y, hy⟩‖ := norm_le_pi_norm (e ⟨y, hy⟩) i
      _ ≤ ‖e‖ * ‖(⟨y, hy⟩ : V)‖ := e.le_opNorm _
      _ = ‖e‖ * ‖y‖ := rfl
  calc ‖T y‖ = ‖∑ i, (bas.equivFun ⟨y, hy⟩ i) • T (bas i : E)‖ := by
        conv_lhs => rw [hsum]
        simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖(bas.equivFun ⟨y, hy⟩ i) • T (bas i : E)‖ := norm_sum_le _ _
    _ = ∑ i, ‖bas.equivFun ⟨y, hy⟩ i‖ * ‖T (bas i : E)‖ := by simp [norm_smul]
    _ ≤ ∑ i, ‖e‖ * ‖y‖ * ‖T (bas i : E)‖ := by
        gcongr with i
        exact hc i
    _ = ‖e‖ * ‖y‖ * ∑ i, ‖T (bas i : E)‖ := by rw [Finset.mul_sum]

end Basis

namespace OpConeData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : OpConeData E)

/-- The orbit formula `L ^ n y = μ ^ n y + ∑_{k<n} μ ^ (n-1-k) L ^ k ν` when `L y = μ y + ν`. -/
theorem Op_orbit_formula {y ν : E} {μ : ℂ} (h : D.L y = μ • y + ν) (n : ℕ) :
    (D.L ^ n) y = μ ^ n • y + ∑ k ∈ Finset.range n, μ ^ (n - (k + 1)) • (D.L ^ k) ν := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_add, map_smul, h, map_sum,
        Finset.sum_range_succ', smul_add, smul_smul, ← pow_succ]
      simp only [map_smul, pow_zero, ContinuousLinearMap.one_apply]
      have : ∀ k ∈ Finset.range n, μ ^ (n - (k + 1)) • D.L ((D.L ^ k) ν) =
          μ ^ (n + 1 - (k + 1 + 1)) • (D.L ^ (k + 1)) ν := by
        intro k _
        rw [pow_succ' D.L, ContinuousLinearMap.mul_apply,
          show n + 1 - (k + 1 + 1) = n - (k + 1) by omega]
      rw [Finset.sum_congr rfl this, show n + 1 - 1 = n by omega]
      abel

/-- Paper: e:operator. An almost-eigenvector with eigenvalue of modulus `≤ 1` modulo `N`
lies in `N`. -/
theorem Op_mem_N_of_eigen {y ν : E} {μ : ℂ} (hν : ν ∈ D.N) (h : D.L y = μ • y + ν)
    (hμ : ‖μ‖ ≤ 1) : y ∈ D.N := by
  apply D.bdd_mem_N
  refine ⟨‖y‖ + D.C * ‖ν‖ / (1 - D.β), ?_⟩
  rintro _ ⟨n, rfl⟩
  show ‖(D.L ^ n) y‖ ≤ _
  have hβ := D.β_pos
  have hβ1 := D.β_lt_one
  have hC := D.C_pos
  rw [D.Op_orbit_formula h n]
  have hgeom : ∑ k ∈ Finset.range n, D.β ^ k ≤ 1 / (1 - D.β) := by
    rw [geom_sum_eq hβ1.ne n, le_div_iff₀ (by linarith)]
    have : 0 ≤ D.β ^ n := pow_nonneg hβ.le n
    rw [div_mul_eq_mul_div, div_le_one_of_neg (by linarith)]; nlinarith
  calc ‖μ ^ n • y + ∑ k ∈ Finset.range n, μ ^ (n - (k + 1)) • (D.L ^ k) ν‖
      ≤ ‖μ ^ n • y‖ + ‖∑ k ∈ Finset.range n, μ ^ (n - (k + 1)) • (D.L ^ k) ν‖ :=
        norm_add_le _ _
    _ ≤ ‖y‖ + ∑ k ∈ Finset.range n, D.C * ‖ν‖ * D.β ^ k := by
        gcongr
        · rw [norm_smul, norm_pow]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hμ)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_smul, norm_pow]
          calc ‖μ‖ ^ (n - (k + 1)) * ‖(D.L ^ k) ν‖ ≤ 1 * ‖(D.L ^ k) ν‖ := by
                gcongr
                exact pow_le_one₀ (norm_nonneg _) hμ
            _ ≤ D.C * ‖ν‖ * D.β ^ k := by
                rw [one_mul]
                have := D.decay_of_mem_N hν k
                linarith [show D.C * D.β ^ k * ‖ν‖ = D.C * ‖ν‖ * D.β ^ k by ring]
    _ = ‖y‖ + D.C * ‖ν‖ * ∑ k ∈ Finset.range n, D.β ^ k := by rw [Finset.mul_sum]
    _ ≤ ‖y‖ + D.C * ‖ν‖ * (1 / (1 - D.β)) := by gcongr
    _ = ‖y‖ + D.C * ‖ν‖ / (1 - D.β) := by ring

end OpConeData

end GelfondSarnak.Spectral
