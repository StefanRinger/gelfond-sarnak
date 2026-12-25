import GelfondSarnak.Spectral.MatrixFourierTransfer
import GelfondSarnak.Spectral.InverseFrequencyBounds
import GelfondSarnak.Spectral.BinaryExample
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Summable inverse powers from a spectral radius bound

The finite inverse-frequency construction needs summable operator norms.
Gelfand's formula supplies a contracting finite power whenever the spectral
radius is below one. Splitting every exponent into its quotient and
remainder then proves the required summability in the original norm.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open Filter
open scoped Topology

/-- Paper: e:scalar. A strict contraction at one positive power
implies summability of all power norms, with every remainder included. -/
theorem summable_norm_powers_of_positive_power_lt_one {R : Type*} [NormedRing R]
    (r : R) (m : ℕ) (hm : 0 < m) (h : ‖r ^ m‖ < 1) :
    Summable (fun n : ℕ => ‖r ^ n‖) := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hblocks : Summable (fun n : ℕ => ‖(r ^ m) ^ n‖) :=
    summable_norm_geometric_of_norm_lt_one h
  have hfinite : Summable (fun i : Fin m => ‖r ^ i.val‖) := Summable.of_finite
  have hproduct := hblocks.mul_norm hfinite
  have hall : Summable (fun p : ℕ × Fin m => ‖r ^ ((Nat.divModEquiv m).symm p)‖) := by
    apply hproduct.congr
    intro p
    rw [← pow_mul, ← pow_add]
    congr 2
    simp only [Nat.divModEquiv_symm_apply, Nat.mul_comm]
  exact (Nat.divModEquiv m).symm.summable_iff.mp hall

/-- Paper: e:scalar. A complex Banach-algebra element with spectral
radius below one has a strictly contracting positive power in the
original norm, by the proved Gelfand formula. -/
theorem exists_positive_power_norm_lt_one_of_spectralRadius_lt_one
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (r : R) (hr : spectralRadius ℂ r < 1) :
    ∃ m : ℕ, 0 < m ∧ ‖r ^ m‖ < 1 := by
  have hevent : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (‖r ^ n‖ ^ (1 / (n : ℝ))) < 1 :=
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius r).eventually_lt_const hr
  obtain ⟨m, hm, hroot⟩ := ((eventually_ge_atTop 1).and hevent).exists
  have hmpos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hreal : ‖r ^ m‖ ^ (1 / (m : ℝ)) < 1 := by
    exact ENNReal.ofReal_lt_one.mp hroot
  refine ⟨m, hmpos, ?_⟩
  exact (Real.rpow_lt_one_iff' (norm_nonneg _) (one_div_pos.mpr (by exact_mod_cast hmpos))).mp hreal

/-- Paper: e:scalar. The original power norms are summable whenever
the complex spectral radius is strictly below one. No choice of an
equivalent contracting norm is required. -/
theorem summable_norm_powers_of_spectralRadius_lt_one
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (r : R) (hr : spectralRadius ℂ r < 1) :
    Summable (fun n : ℕ => ‖r ^ n‖) := by
  obtain ⟨m, hm, hcontract⟩ :=
    exists_positive_power_norm_lt_one_of_spectralRadius_lt_one r hr
  exact summable_norm_powers_of_positive_power_lt_one r m hm hcontract

/-- Paper: e:scalar. If every complex spectral value has modulus
strictly below one, the original power norms are summable. Compactness
of the spectrum provides one common strict spectral radius bound. -/
theorem summable_norm_powers_of_spectrum_inside_unit_disc
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [Nontrivial R]
    (r : R) (hr : ∀ z ∈ spectrum ℂ r, ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖r ^ n‖) := by
  apply summable_norm_powers_of_spectralRadius_lt_one r
  apply spectrum.spectralRadius_lt_of_forall_lt r (r := 1)
  intro z hz
  exact_mod_cast hr z hz

/-- Paper: e:scalar. Expanding complex spectral values give summable
norms of the actual inverse powers of an invertible operator. -/
theorem summable_norm_inverse_powers_of_expanding_spectrum
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [Nontrivial R]
    (r : Rˣ) (hr : ∀ z ∈ spectrum ℂ (r : R), 1 < ‖z‖) :
    Summable (fun n : ℕ => ‖(↑r⁻¹ : R) ^ n‖) := by
  apply summable_norm_powers_of_spectrum_inside_unit_disc
  intro z hz
  have hzinv : z⁻¹ ∈ spectrum ℂ (r : R) := spectrum.inv₀_mem_iff.mpr hz
  have hlarge : 1 < ‖z‖⁻¹ := by simpa only [norm_inv] using hr z⁻¹ hzinv
  have hzpos : 0 < ‖z‖ := by
    by_contra h
    have heq : ‖z‖ = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg z)
    rw [heq, inv_zero] at hlarge
    exact (not_lt_of_ge zero_le_one) hlarge
  exact (one_lt_inv₀ hzpos).mp hlarge

end GelfondSarnak.Spectral
