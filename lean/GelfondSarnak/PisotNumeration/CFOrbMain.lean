import GelfondSarnak.PisotNumeration.CFOrbSplitMain
import GelfondSarnak.PisotNumeration.CFOrbSplitQual

/-!
# Assembly of Theorem `c:finite-state-orbit`, case 1

Paper, Theorem `c:finite-state-orbit` (case 1: genuine nonnegative greedy digits of `v/c`,
nonintegral Pisot `β`, `c ∈ ℚ(β)`, `c > 0`), the route to `master:C` (ii).

* `finiteStateOrbitCase1_of_orbitSum`: `FiniteStateOrbitCase1` from `WeakFiniteness`,
  `GRHDirichlet`, the comparison `CFCmpStatement` (Proposition `c:finite-state-comparison`) and
  the orbit sums `CFOrbOrbitSum`. Constant `P`: Theorem `a:polynomial-twist`
  (`cfOrb_const_power`). Nonconstant `P`: truncation and normalization of the cylinder to the
  finite value set, the three-term decomposition on the shifts (`cfOrb_split_power`) and the
  density of the shift orbit in `X_a` (`cfOrb_sum_closure`).
* `finiteStateOrbitQualCase1_of_orbitSum`: `FiniteStateOrbitQualCase1` from `WeakFiniteness`,
  `CFCmpQualStatement` and `CFOrbOrbitSumQual`, without GRH. Constant `P`: mean zero on
  progressions (`cfOrb_const_qual`). Otherwise: uniform cylinder approximation of the continuous
  `F` on the compact `X_a` (`cfOrb_cyl_approx`), the qualitative decomposition on the shifts
  (`cfOrb_split_qual`, the sample limit taken before the approximation limit) and density.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-- Paper: c:finite-state-orbit, case 1, quantitative part, from `WeakFiniteness` (Barge),
`GRHDirichlet`, the centred comparison `CFCmpStatement` (`c:finite-state-comparison`) and the
evaluation of the orbit-expectation sums `CFOrbOrbitSum` (`c:finite-tail`, `c:marker-failure`,
`c:ray-tori`, `c:table-modes`, `a:polynomial-twist`). -/
theorem finiteStateOrbitCase1_of_orbitSum (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) → CFCmpStatement β)
    (hOrb : CFOrbOrbitSum) : FiniteStateOrbitCase1 := by
  intro β hP hβ c hc S _ _ A o dir z h Φ P hint hnn k
  haveI : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  by_cases hdeg : P.natDegree = 0
  · exact cfOrb_const_power hGRH β c A o dir z Φ hdeg k
  have hdeg1 : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
  set V := cfOrbVals A o z with hVdef
  set Bt := cfOrbTruncBound Φ V with hBtdef
  have hBt : 0 ≤ Bt := cfOrb_truncBound_nonneg Φ V
  set Φ₁ : (Fin h → ℂ) → ℂ := fun y => cfOrbTrunc Φ V y / ((Bt + 1 : ℝ) : ℂ) with hΦ₁def
  have hBt1 : ‖((Bt + 1 : ℝ) : ℂ)‖ = Bt + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hΦ₁ : ∀ y, ‖Φ₁ y‖ ≤ 1 := fun y => by
    rw [hΦ₁def, norm_div, hBt1, div_le_one (by linarith)]
    exact (cfOrb_trunc_le Φ V y).trans (by linarith)
  obtain ⟨η, C, hη, hsplit⟩ := cfOrb_split_power hW hCmp hOrb hP hβ c hc A o dir z Φ₁ hΦ₁ P
    hint hdeg1 hnn k
  refine ⟨η, (Bt + 1) * C, hη, fun X hX x hx u hu cut hcut Q₀ hQ₀ => ?_⟩
  have hxV : ∀ m i, cfOrbShift m x i ∈ V := fun m i =>
    cfOrb_closure_vals β (c : ℝ) A o dir z hx _
  have hcyl : ∀ n, cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) =
      ((Bt + 1 : ℝ) : ℂ) * cfOrbCyl Φ₁ (cfOrbShift (intEval P n).toNat x) := fun n => by
    have hne : ((Bt + 1 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; linarith
    simp only [cfOrbCyl, hΦ₁def]
    rw [mul_div_cancel₀ _ hne]
    exact (cfOrb_trunc_eq Φ fun j => hxV _ _).symm
  have hcl := cfOrb_sum_closure (cfOrb_creadSeq_finite β (c : ℝ) A o dir z) (cut.indices ⌊X⌋₊)
    (fun n => (u.value n : ℂ) * eR (Q₀.eval (n : ℝ))) (fun n => (intEval P n).toNat) Φ₁
    (fun b => hsplit X hX b u hu cut hcut Q₀ hQ₀) hx
  simp_rw [hcyl]
  have hrw : ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
      (((Bt + 1 : ℝ) : ℂ) * cfOrbCyl Φ₁ (cfOrbShift (intEval P n).toNat x)) =
      ((Bt + 1 : ℝ) : ℂ) * ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        cfOrbCyl Φ₁ (cfOrbShift (intEval P n).toNat x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, norm_mul, hBt1, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcl (by linarith)

/-- Paper: c:finite-state-orbit, case 1, qualitative part, from `WeakFiniteness` (Barge),
the `o(X)` comparison `CFCmpQualStatement` (`c:finite-state-comparison`) and the evaluation of
the orbit-expectation sums at fixed `w`, `CFOrbOrbitSumQual` (`c:finite-tail`,
`c:marker-failure`, the mean approximation of the tables, `ccost:aperiodic-phase`). No GRH. -/
theorem finiteStateOrbitQualCase1_of_orbitSum (hW : WeakFiniteness)
    (hCmpQ : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CFCmpQualStatement β)
    (hOrbQ : CFOrbOrbitSumQual) : FiniteStateOrbitQualCase1 := by
  intro β hP hβ c hc S _ _ A o dir z P hint hnn u hu hap F hF ε hε
  haveI : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  by_cases hdeg : P.natDegree = 0
  · exact cfOrb_const_qual β (c : ℝ) A o dir z hdeg hu hap hF hε
  have hdeg1 : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
  set a := creadSeq β (c : ℝ) A o dir z with hadef
  have ha := cfOrb_creadSeq_finite β (c : ℝ) A o dir z
  obtain ⟨Cu, hCu⟩ := hap.1
  set Bu := max Cu 1 with hBudef
  have hBu : 0 < Bu := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hu' : ∀ n, ‖u n‖ ≤ Bu := fun n => (hCu n).trans (le_max_left _ _)
  obtain ⟨BF, hBF⟩ := (cfOrb_isCompact ha).exists_bound_of_continuousOn hF
  set B := max BF 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ x ∈ cfOrbClosure a, ‖F x‖ ≤ B := fun x hx => (hBF x hx).trans (le_max_left _ _)
  obtain ⟨H, Φ, hΦB, hΦ⟩ := cfOrb_cyl_approx ha hF hB hB0 (η := ε / (2 * Bu)) (by positivity)
  set Φ₁ : (Fin H → ℂ) → ℂ := fun y => Φ y / ((B + 1 : ℝ) : ℂ) with hΦ₁def
  have hB1 : ‖((B + 1 : ℝ) : ℂ)‖ = B + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hne : ((B + 1 : ℝ) : ℂ) ≠ 0 := by rw [Ne, Complex.ofReal_eq_zero]; linarith
  have hΦ₁ : ∀ y, ‖Φ₁ y‖ ≤ 1 := fun y => by
    rw [hΦ₁def, norm_div, hB1, div_le_one (by linarith)]
    exact (hΦB y).trans (by linarith)
  obtain ⟨X₀, hX₀⟩ := cfOrb_split_qual hW hCmpQ hOrbQ hP hβ c hc A o dir z Φ₁ hΦ₁ P hint hdeg1
    hnn hu hap (ε := ε / (2 * (B + 1))) (by positivity)
  refine ⟨max X₀ 1, fun X hX x hx m₁ m₂ hm₁ hm₂ => ?_⟩
  have hXX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 ≤ X := le_trans zero_le_one ((le_max_right _ _).trans hX)
  set idx := Finset.Icc m₁ m₂ with hidx
  have hcard : (idx.card : ℝ) ≤ X := by
    rw [hidx, Nat.card_Icc]
    have : m₂ + 1 - m₁ ≤ m₂ := by omega
    exact (Nat.cast_le.2 this).trans hm₂
  have hsplit : ∑ n ∈ idx, u n * F (cfOrbShift (intEval P n).toNat x) =
      ∑ n ∈ idx, u n * (F (cfOrbShift (intEval P n).toNat x) -
        cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)) +
      ((B + 1 : ℝ) : ℂ) * ∑ n ∈ idx, u n * cfOrbCyl Φ₁ (cfOrbShift (intEval P n).toNat x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [cfOrbCyl, hΦ₁def]
    field_simp
    ring
  have h1 : ‖∑ n ∈ idx, u n * (F (cfOrbShift (intEval P n).toNat x) -
      cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x))‖ ≤ ε / 2 * X := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _n ∈ idx, Bu * (ε / (2 * Bu)) := Finset.sum_le_sum fun n _ => by
          rw [norm_mul]
          exact mul_le_mul (hu' n) (hΦ _ (cfOrb_shift_mem hx _)) (norm_nonneg _) hBu.le
      _ = idx.card * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ ≤ X * (ε / 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ε / 2 * X := by ring
  have h2 : ‖∑ n ∈ idx, u n * cfOrbCyl Φ₁ (cfOrbShift (intEval P n).toNat x)‖ ≤
      ε / (2 * (B + 1)) * X :=
    cfOrb_sum_closure ha idx u (fun n => (intEval P n).toNat) Φ₁
      (fun b => hX₀ X hXX₀ b m₁ m₂ hm₁ hm₂) hx
  rw [hsplit]
  calc _ ≤ ‖∑ n ∈ idx, u n * (F (cfOrbShift (intEval P n).toNat x) -
        cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x))‖ +
        ‖((B + 1 : ℝ) : ℂ) * ∑ n ∈ idx, u n * cfOrbCyl Φ₁ (cfOrbShift (intEval P n).toNat x)‖ :=
        norm_add_le _ _
    _ ≤ ε / 2 * X + (B + 1) * (ε / (2 * (B + 1)) * X) := by
        rw [norm_mul, hB1]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ = ε * X := by field_simp; ring

end GelfondSarnak.PisotNumeration
