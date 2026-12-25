import GelfondSarnak.Morphic.JointLimits
import GelfondSarnak.Morphic.ProofInputs
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Invariance of joint empirical limits (Appendix E, `d:joint-limit`)

"Every subsequential limit is `T^D × S`-invariant, by telescoping between the
exceptions." We prove this for the joint limits of `d:transfer-section`:
the empirical averages of `φ ∘ (T^D × S)` and of `φ` differ by a telescoping sum
plus at most `2‖φ‖` per reset, which is `o(N_j)`, while the windows have length
`≫ N_j`. Two finite Borel measures on a metrizable space with the same
integrals of bounded continuous functions coincide.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

variable {P : MorphicPresentation}

theorem shift2_weightPoint (b : ℕ → ℂ) (n : ℕ) :
    shift2 (weightPoint b n) = weightPoint b (n + 1) := by
  funext k
  simp only [shift2, weightPoint]
  congr 1
  push_cast
  ring

/-- Telescoping over an integer interval. -/
theorem sum_Icc_telescope {E : Type*} [AddCommGroup E] (g : ℕ → E) (a b : ℕ) (h : a ≤ b + 1) :
    ∑ n ∈ Finset.Icc a b, (g (n + 1) - g n) = g (b + 1) - g a := by
  induction b with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl
    · simp
    · simp
  | succ b ih =>
    rcases Nat.lt_or_ge (b + 1) a with hlt | hge
    · have : a = b + 2 := by omega
      subst this
      simp
    · rw [Finset.sum_Icc_succ_top hge, ih (by omega)]
      abel

namespace EmpiricalData

variable (d : EmpiricalData P)

/-- The sample point `z_{j,n} = (x_{j,n}, S^n b_j)` of the joint system. -/
def sample (j n : ℕ) : P.JointPoint := (d.point j n, weightPoint (d.weight j) n)

open Classical in
/-- The number of resets `#{1 ≤ n ≤ N_j : x_{j,n+1} ≠ (T^D x_{j,n}, tag)}`. -/
def resetCount (D j : ℕ) : ℕ :=
  ((Finset.Icc 1 (d.N j)).filter
    (fun n => d.point j (n + 1) ≠ P.sysStep D (d.point j n))).card

open Classical in
theorem sum_jointStep_sub_le (D : ℕ) (φ : P.JointPoint →ᵇ ℂ) (j : ℕ) (hlo : 1 ≤ d.lo j)
    (hhi : d.hi j ≤ d.N j) :
    ‖∑ n ∈ d.window j, (φ (P.jointStep D (d.sample j n)) - φ (d.sample j n))‖ ≤
      2 * ‖φ‖ * (1 + d.resetCount D j) := by
  set R := (Finset.Icc 1 (d.N j)).filter
    (fun n => d.point j (n + 1) ≠ P.sysStep D (d.point j n)) with hR
  have hsplit : ∀ n, φ (P.jointStep D (d.sample j n)) - φ (d.sample j n) =
      (φ (d.sample j (n + 1)) - φ (d.sample j n)) +
        (φ (P.jointStep D (d.sample j n)) - φ (d.sample j (n + 1))) := by
    intro n; abel
  have hreset : ∀ n, n ∉ R → 1 ≤ n → n ≤ d.N j →
      φ (P.jointStep D (d.sample j n)) - φ (d.sample j (n + 1)) = 0 := by
    intro n hn h1 h2
    have hpt : d.point j (n + 1) = P.sysStep D (d.point j n) := by
      by_contra hne
      exact hn (by rw [hR, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h1, h2⟩, hne⟩)
    have : P.jointStep D (d.sample j n) = d.sample j (n + 1) := by
      simp only [MorphicPresentation.jointStep, sample, hpt, shift2_weightPoint]
    rw [this, sub_self]
  have hbound : ∀ x y : P.JointPoint, ‖φ x - φ y‖ ≤ 2 * ‖φ‖ := by
    intro x y
    calc ‖φ x - φ y‖ ≤ ‖φ x‖ + ‖φ y‖ := norm_sub_le _ _
      _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (φ.norm_coe_le_norm x) (φ.norm_coe_le_norm y)
      _ = 2 * ‖φ‖ := by ring
  rw [Finset.sum_congr rfl fun n _ => hsplit n, Finset.sum_add_distrib]
  -- telescoping part
  have htel : ‖∑ n ∈ d.window j, (φ (d.sample j (n + 1)) - φ (d.sample j n))‖ ≤ 2 * ‖φ‖ := by
    rcases Nat.lt_or_ge (d.hi j + 1) (d.lo j) with hlt | hge
    · have : d.window j = ∅ := by
        simp only [window]; exact Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, norm_zero]
      positivity
    · rw [window, sum_Icc_telescope (fun n => φ (d.sample j n)) _ _ hge]
      exact hbound _ _
  -- reset part
  have hres : ‖∑ n ∈ d.window j, (φ (P.jointStep D (d.sample j n)) - φ (d.sample j (n + 1)))‖ ≤
      2 * ‖φ‖ * d.resetCount D j := by
    calc _ ≤ ∑ n ∈ d.window j, ‖φ (P.jointStep D (d.sample j n)) - φ (d.sample j (n + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ R, 2 * ‖φ‖ := by
          rw [← Finset.sum_filter_add_sum_filter_not (d.window j) (fun n => n ∈ R)]
          have h0 : ∑ n ∈ (d.window j).filter (fun n => n ∉ R),
              ‖φ (P.jointStep D (d.sample j n)) - φ (d.sample j (n + 1))‖ = 0 := by
            refine Finset.sum_eq_zero fun n hn => ?_
            rw [Finset.mem_filter, window, Finset.mem_Icc] at hn
            rw [hreset n hn.2 (hlo.trans hn.1.1) (hn.1.2.trans hhi), norm_zero]
          rw [h0, add_zero]
          calc _ ≤ ∑ n ∈ (d.window j).filter (fun n => n ∈ R), 2 * ‖φ‖ :=
                Finset.sum_le_sum fun n _ => hbound _ _
            _ ≤ ∑ n ∈ R, 2 * ‖φ‖ := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro n hn; exact (Finset.mem_filter.mp hn).2
                · intro _ _ _; positivity
      _ = 2 * ‖φ‖ * d.resetCount D j := by
          rw [Finset.sum_const, nsmul_eq_mul, resetCount, ← hR]; ring
  calc _ ≤ ‖∑ n ∈ d.window j, (φ (d.sample j (n + 1)) - φ (d.sample j n))‖ +
        ‖∑ n ∈ d.window j, (φ (P.jointStep D (d.sample j n)) - φ (d.sample j (n + 1)))‖ :=
        norm_add_le _ _
    _ ≤ 2 * ‖φ‖ + 2 * ‖φ‖ * d.resetCount D j := add_le_add htel hres
    _ = 2 * ‖φ‖ * (1 + d.resetCount D j) := by ring

theorem average_eq (φ : P.JointPoint → ℂ) (j : ℕ) :
    d.average φ j = ((d.window j).card : ℂ)⁻¹ * ∑ n ∈ d.window j, φ (d.sample j n) := rfl

/-- The averages of `φ ∘ (T^D × S)` and of `φ` are asymptotically equal. -/
theorem tendsto_average_jointStep_sub (D : ℕ) (hst : d.Standing) (hres : d.FewResets D)
    (φ : P.JointPoint →ᵇ ℂ) :
    Tendsto (fun j => d.average (fun z => φ (P.jointStep D z)) j - d.average φ j)
      atTop (𝓝 0) := by
  obtain ⟨c, hc, hwin⟩ := hst.window_large
  -- the majorant `2‖φ‖ (1 + R_j) / (c N_j)` tends to zero
  have hRN : Tendsto (fun j => (d.resetCount D j : ℝ) / d.N j) atTop (𝓝 0) := by
    simpa [resetCount, FewResets] using hres
  have hinvN : Tendsto (fun j => (1 : ℝ) / d.N j) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat).comp hst.tendsto_N
  have hmaj : Tendsto (fun j => 2 * ‖φ‖ / c * ((1 : ℝ) / d.N j + (d.resetCount D j : ℝ) / d.N j))
      atTop (𝓝 0) := by
    simpa using (hinvN.add hRN).const_mul (2 * ‖φ‖ / c)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [hwin, hst.tendsto_N.eventually (eventually_ge_atTop 1)] with j hj hN1
  have hNpos : (0 : ℝ) < d.N j := by exact_mod_cast hN1
  have hcard : (0 : ℝ) < (d.window j).card := lt_of_lt_of_le (mul_pos hc hNpos) hj
  rw [average_eq, average_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
    Complex.norm_natCast]
  have hsum := d.sum_jointStep_sub_le D φ j (hst.one_le_lo j) (hst.hi_le_N j)
  calc ((d.window j).card : ℝ)⁻¹ *
        ‖∑ n ∈ d.window j, (φ (P.jointStep D (d.sample j n)) - φ (d.sample j n))‖
      ≤ ((d.window j).card : ℝ)⁻¹ * (2 * ‖φ‖ * (1 + d.resetCount D j)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard.le)
    _ ≤ (c * d.N j)⁻¹ * (2 * ‖φ‖ * (1 + d.resetCount D j)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact inv_anti₀ (mul_pos hc hNpos) hj
    _ = 2 * ‖φ‖ / c * ((1 : ℝ) / d.N j + (d.resetCount D j : ℝ) / d.N j) := by
        field_simp

end EmpiricalData

/-- Paper: d:joint-limit, invariance. Every joint empirical limit with `o(N)` resets is invariant
under `T^D × S`. This proves `JointLimitInvariance`. -/
theorem jointLimitInvariance : JointLimitInvariance := by
  intro P D d hst hres ξ hξ
  haveI := hξ.1
  refine ⟨P.measurable_jointStep D, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  set fC : P.JointPoint →ᵇ ℂ := f.comp ((↑) : ℝ → ℂ) Complex.isometry_ofReal.lipschitz with hfC
  have h1 := hξ.2 fC
  have h2 := hξ.2 (fC.compContinuous ⟨P.jointStep D, P.continuous_jointStep D⟩)
  have h3 := d.tendsto_average_jointStep_sub D hst hres fC
  have hlim : ∫ z, fC (P.jointStep D z) ∂ξ = ∫ z, fC z ∂ξ := by
    have h4 := h2.sub h1
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h4
    have h5 : Tendsto (fun j => d.average (fun z => fC (P.jointStep D z)) j - d.average fC j)
        atTop (𝓝 (∫ z, fC (P.jointStep D z) ∂ξ - ∫ z, fC z ∂ξ)) := h4
    exact sub_eq_zero.mp (tendsto_nhds_unique h5 h3)
  rw [integral_map (P.measurable_jointStep D).aemeasurable
    f.continuous.aestronglyMeasurable]
  have hre : ∀ g : P.JointPoint → ℝ, ∫ z, (g z : ℂ) ∂ξ = ((∫ z, g z ∂ξ : ℝ) : ℂ) :=
    fun g => integral_ofReal
  have := hlim
  simp only [hfC, BoundedContinuousFunction.comp_apply] at this
  rw [hre (fun z => f (P.jointStep D z)), hre (fun z => f z)] at this
  exact_mod_cast this

end

end GelfondSarnak.Morphic
