import GelfondSarnak.AutomaticOrbits.StrongMulApprox
import GelfondSarnak.GRH.PolynomialBase
import GelfondSarnak.PisotNumeration.CFPrmPower
import GelfondSarnak.PisotNumeration.CFOrbDensity

/-!
# `b:z1-one-a` and `b:aperiodic-orbit` (b) from the monomial estimates

Paper: proof of `b:z1-one-a` ("By linearity consider a nonconstant monomial … Stone–Weierstrass
and `|μ|, |λ_L| ≤ 1` give the assertion for all continuous functions") and of
`b:aperiodic-orbit` (b) ("For a single strongly `q`-multiplicative function repeat the monomial
reduction of Theorem `b:z1-one-a` … Continuity at each fixed `X` and Stone–Weierstrass finish the
proof on the closed orbit").

* `smObs_eq_sum`: a polynomial observable is a combination of monomials.
* `zOneOneA_of : StrongMulMonomialRateStatement → ZOneOneAStatement`.
* `strongMulAper_of : StrongMulMonomialAperStatement → …` (`b:aperiodic-orbit` (b)).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Filter Topology
open GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped ComplexConjugate

/-- A polynomial observable is the combination of its monomials. -/
theorem smObs_eq_sum {h : ℕ} (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ) (y : ℕ → ℂ) :
    smObs obs y = ∑ k ∈ obs.support, obs.coeff k * smObs (MvPolynomial.monomial k 1) y := by
  unfold smObs
  conv_lhs => rw [MvPolynomial.as_sum obs]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]

/-- A power saving beats any fixed proportion: `C X^{1−η} ≤ εX` for large real `X`. -/
theorem sm_rpow_eventually {η : ℝ} (hη : 0 < η) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → C * X ^ (1 - η) ≤ ε * X := by
  have hlim : Tendsto (fun X : ℝ => X ^ (-η)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hη
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (|C| + 1) by positivity)))
  refine ⟨max X₁ 1, le_max_right _ _, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have h := hX₁ X ((le_max_left _ _).trans hX)
  have hsplit : X ^ (1 - η) = X * X ^ (-η) := by
    rw [show 1 - η = 1 + -η by ring, Real.rpow_add hX0, Real.rpow_one]
  rw [hsplit]
  have hpow0 : 0 ≤ X ^ (-η) := Real.rpow_nonneg hX0.le _
  have h1 : |C| * X ^ (-η) ≤ ε := by
    have h2 : (|C| + 1) * X ^ (-η) ≤ (|C| + 1) * (ε / (|C| + 1)) :=
      mul_le_mul_of_nonneg_left h.le (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    nlinarith
  calc C * (X * X ^ (-η)) ≤ |C| * (X * X ^ (-η)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ = X * (|C| * X ^ (-η)) := by ring
    _ ≤ X * ε := mul_le_mul_of_nonneg_left h1 hX0.le
    _ = ε * X := by ring

/-- Paper: proof of `b:z1-one-a` ("By linearity"): the power saving for every polynomial
observable from the monomials. -/
theorem sm_poly_rate (hrate : StrongMulMonomialRateStatement) {q : ℕ} (hq : 2 ≤ q)
    {g : ℕ → ℂ} (hg : Morphic.BoundedSeq g) (hsm : StronglyQMultiplicative q g)
    (P : Polynomial ℚ) (hP : IntegerValued P) (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (h : ℕ) (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ) :
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure g,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) *
            smObs obs (cfOrbShift (intEval P n).toNat x)‖ ≤ C * X ^ (1 - η) := by
  have hk := fun k => hrate q hq g hg hsm P hP hPn h k
  choose ηk Ck hηk hbk using hk
  set η : ℝ := 1 / (1 + ∑ k ∈ obs.support, 1 / ηk k) with hηdef
  have hsum0 : 0 ≤ ∑ k ∈ obs.support, 1 / ηk k :=
    Finset.sum_nonneg fun k _ => (one_div_pos.mpr (hηk k)).le
  have hη : 0 < η := by positivity
  have hηle : ∀ k ∈ obs.support, η ≤ ηk k := by
    intro k hk
    have h1 : 1 / ηk k ≤ 1 + ∑ k ∈ obs.support, 1 / ηk k := by
      have := Finset.single_le_sum (fun j _ => (one_div_pos.mpr (hηk j)).le) hk
      linarith
    rw [hηdef, div_le_iff₀ (by positivity)]
    have hk0 := hηk k
    rw [div_le_iff₀ hk0] at h1
    linarith
  refine ⟨η, ∑ k ∈ obs.support, ‖obs.coeff k‖ * |Ck k|, hη,
    fun X hX x hx u hu m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hrw : ∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) *
      smObs obs (cfOrbShift (intEval P n).toNat x) =
      ∑ k ∈ obs.support, obs.coeff k * ∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) *
        smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat x) := by
    simp_rw [smObs_eq_sum obs, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc _ ≤ Ck k * X ^ (1 - ηk k) := hbk k X hX x hx u hu m₁ m₂ hm₁ hm₂
    _ ≤ |Ck k| * X ^ (1 - ηk k) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
    _ ≤ |Ck k| * X ^ (1 - η) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηle k hk])

/-- Paper: Theorem `b:z1-one-a` from the monomial estimates (linearity, Stone–Weierstrass,
`|μ|, |λ| ≤ 1`). -/
theorem zOneOneA_of (hrate : StrongMulMonomialRateStatement) : ZOneOneAStatement := by
  intro q hq g hg hsm
  refine ⟨?_, fun P hP hPn h obs => sm_poly_rate hrate hq hg hsm P hP hPn h obs⟩
  intro P hP hPn u hu F hF ε hε
  obtain ⟨w, hw, rfl⟩ := hu
  obtain ⟨h, obs, hobs⟩ := sm_poly_approx hg hF (η := ε / 2) (by positivity)
  obtain ⟨η, C, hη, hb⟩ := sm_poly_rate hrate hq hg hsm P hP hPn h obs
  obtain ⟨X₀, hX₀1, hX₀⟩ := sm_rpow_eventually hη C (ε := ε / 2) (by positivity)
  refine ⟨max X₀ 2, fun X hX x hx m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hXX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hw1 : ∀ n, ‖(w.value n : ℂ)‖ ≤ 1 := fun n => GRH.signedWeight_norm_le_one w hw n
  have hsplit : ∑ n ∈ Finset.Icc m₁ m₂, (w.value n : ℂ) * F (cfOrbShift (intEval P n).toNat x) =
      ∑ n ∈ Finset.Icc m₁ m₂, (w.value n : ℂ) * (F (cfOrbShift (intEval P n).toNat x) -
        smObs obs (cfOrbShift (intEval P n).toNat x)) +
      ∑ n ∈ Finset.Icc m₁ m₂, (w.value n : ℂ) * smObs obs (cfOrbShift (intEval P n).toNat x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  have h1 : ‖∑ n ∈ Finset.Icc m₁ m₂, (w.value n : ℂ) * (F (cfOrbShift (intEval P n).toNat x) -
      smObs obs (cfOrbShift (intEval P n).toNat x))‖ ≤ ε / 2 * X := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _n ∈ Finset.Icc m₁ m₂, ε / 2 := Finset.sum_le_sum fun n _ => by
          rw [norm_mul]
          calc _ ≤ 1 * (ε / 2) := mul_le_mul (hw1 n) (hobs _ (cfOrb_shift_mem hx _))
                (norm_nonneg _) zero_le_one
            _ = ε / 2 := one_mul _
      _ = ((Finset.Icc m₁ m₂).card : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * (ε / 2) := mul_le_mul_of_nonneg_right (cfprm_card_Icc_le hm₁ hm₂) (by positivity)
      _ = ε / 2 * X := by ring
  have h2 := (hb X hX2 x hx w hw m₁ m₂ hm₁ hm₂).trans (hX₀ X hXX₀)
  calc _ ≤ ε / 2 * X + ε / 2 * X := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = ε * X := by ring

/-- Paper: Theorem `b:aperiodic-orbit` (b) (a single bounded strongly `q`-multiplicative
sequence) from the monomial estimates against aperiodic weights (linearity, Stone–Weierstrass). -/
theorem strongMulAper_of (haper : StrongMulMonomialAperStatement) :
    ∀ q : ℕ, 2 ≤ q → ∀ g : ℕ → ℂ, Morphic.BoundedSeq g → StronglyQMultiplicative q g →
      CXStmtOrbQual g := by
  intro q hq g hg hsm P hP hPn u hu hap F hF ε hε
  obtain ⟨Cu, hCu⟩ := hap.1
  set Bu := max Cu 1 with hBudef
  have hBu : 0 < Bu := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hu' : ∀ n, ‖u n‖ ≤ Bu := fun n => (hCu n).trans (le_max_left _ _)
  obtain ⟨h, obs, hobs⟩ := sm_poly_approx hg hF (η := ε / (2 * Bu)) (by positivity)
  set Cs := ∑ k ∈ obs.support, ‖obs.coeff k‖ with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun k _ => norm_nonneg _
  set ε' := ε / (2 * (Cs + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hk := fun k => haper q hq g hg hsm P hP hPn u hu hap h k ε' hε'0
  choose Xk hXk using hk
  refine ⟨∑ k ∈ obs.support, |Xk k| + 1, fun X hX x hx m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX0 : 0 ≤ X := by
    have := Finset.sum_nonneg (s := obs.support) fun k _ => abs_nonneg (Xk k)
    linarith
  have hsplit : ∑ n ∈ Finset.Icc m₁ m₂, u n * F (cfOrbShift (intEval P n).toNat x) =
      ∑ n ∈ Finset.Icc m₁ m₂, u n * (F (cfOrbShift (intEval P n).toNat x) -
        smObs obs (cfOrbShift (intEval P n).toNat x)) +
      ∑ k ∈ obs.support, obs.coeff k * ∑ n ∈ Finset.Icc m₁ m₂, u n *
        smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat x) := by
    have hrw : ∑ n ∈ Finset.Icc m₁ m₂, u n * smObs obs (cfOrbShift (intEval P n).toNat x) =
        ∑ k ∈ obs.support, obs.coeff k * ∑ n ∈ Finset.Icc m₁ m₂, u n *
          smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat x) := by
      simp_rw [smObs_eq_sum obs, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring
    rw [← hrw, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  have h1 : ‖∑ n ∈ Finset.Icc m₁ m₂, u n * (F (cfOrbShift (intEval P n).toNat x) -
      smObs obs (cfOrbShift (intEval P n).toNat x))‖ ≤ ε / 2 * X := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _n ∈ Finset.Icc m₁ m₂, Bu * (ε / (2 * Bu)) := Finset.sum_le_sum fun n _ => by
          rw [norm_mul]
          exact mul_le_mul (hu' n) (hobs _ (cfOrb_shift_mem hx _)) (norm_nonneg _) hBu.le
      _ = ((Finset.Icc m₁ m₂).card : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ ≤ X * (ε / 2) := mul_le_mul_of_nonneg_right (cfprm_card_Icc_le hm₁ hm₂) (by positivity)
      _ = ε / 2 * X := by ring
  have h2 : ‖∑ k ∈ obs.support, obs.coeff k * ∑ n ∈ Finset.Icc m₁ m₂, u n *
      smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat x)‖ ≤ ε / 2 * X := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ obs.support, ‖obs.coeff k‖ * (ε' * X) := Finset.sum_le_sum fun k hk => by
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hXk' : Xk k ≤ X := by
            have := Finset.single_le_sum (f := fun k => |Xk k|) (fun k _ => abs_nonneg _) hk
            have := le_abs_self (Xk k)
            linarith
          exact hXk k X hXk' x hx m₁ m₂ hm₁ hm₂
      _ = Cs * (ε' * X) := by rw [← Finset.sum_mul]
      _ ≤ ε / 2 * X := by
          rw [hε']
          have : Cs * (ε / (2 * (Cs + 1))) ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          nlinarith
  calc _ ≤ ε / 2 * X + ε / 2 * X := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = ε * X := by ring

end GelfondSarnak.AutomaticOrbits
