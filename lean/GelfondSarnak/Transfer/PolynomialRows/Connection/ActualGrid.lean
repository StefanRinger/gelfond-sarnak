module

public import GelfondSarnak.Transfer.PolynomialActualScalarGeometry
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.LocalGridScalarResidues
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ActualTestBudgets

@[expose] public section

/-! # The scalar geometry of the actual polynomial grid

The lower-grid quotients used by the static scalar family and the
polynomial-transfer quotients are identified literally. The same grid
then supplies every small, large and marginal residue bound, the exact
integral complements, and the original frequency and target-log caps.
All statements are independent of the number of original groups.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Filter Parameters TestGeometry Targets

/-- Paper: b:mb-commonmodulus. On the actual rounded grid the selected
bottom modulus is the original polynomial-transfer bottom modulus. -/
theorem gridScalarBottom_eq_polynomialBottomModuli {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hlower : ∀ a, grid.lowerHeight a =
      ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) :
    gridScalarBottom grid = polynomialBottomModuli fixed epsilon N fixed.reference.2.1 := by
  simp only [gridScalarBottom, hlower, polynomialBottomModuli]

/-- Paper: b:mb-residue. The two original residue definitions agree
at every lower height of the same actual grid. -/
theorem gridScalarResidue_eq_polynomialBottomResidue {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hlower : ∀ a, grid.lowerHeight a =
      ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a))
    (a : Fin shape.baseCount) (h : ℕ) :
    gridScalarResidue grid a h = polynomialBottomResidue
      (polynomialBottomModuli fixed epsilon N) fixed.reference.2.1 a
      (localBaseRadix fixed epsilon N a ^ h) := by
  by_cases ha : a = fixed.reference.2.1
  · simp only [gridScalarResidue, polynomialBottomResidue, if_pos ha,
      gridScalarBottom_eq_polynomialBottomModuli grid hlower]
  · simp only [gridScalarResidue, polynomialBottomResidue, if_neg ha]

/-- Paper: b:mb-targetrange. The target residue uses the identical
selected ceiling and the identical retained height. -/
theorem gridScalarTargetResidue_eq_polynomialTargetResidue {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N alpha beta : ℝ}
    (grid : LocalGrid fixed epsilon N)
    (hlower : ∀ a, grid.lowerHeight a =
      ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a))
    (htarget : grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N alpha beta) :
    gridScalarTargetResidue grid = polynomialBottomModuli fixed epsilon N fixed.reference.2.1 /
      localRadix fixed epsilon N ^ selectedHeight (localRadix fixed epsilon N) N alpha beta := by
  simp only [gridScalarTargetResidue, gridScalarBottom_eq_polynomialBottomModuli grid hlower,
    LocalGrid.targetModulus, htarget]

/-- Paper: b:mb-residue. Each actual lower residue is bounded by the
same original common modulus, without introducing a second grid. -/
theorem gridScalarResidue_le_commonModulus {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (a : Fin shape.baseCount) (h : ℕ) :
    gridScalarResidue grid a h ≤ grid.commonModulus := by
  unfold gridScalarResidue
  split_ifs
  · exact (Nat.div_le_self _ _).trans
      (Nat.le_of_dvd grid.commonModulus_pos (grid.lowerModulus_dvd fixed.reference.2.1))
  · exact Nat.zero_le _

/-- Paper: b:mb-residue. At the selected retained height the original
lower residue is exactly the target residue on the same grid. -/
theorem gridScalarResidue_reference_retained {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) :
    gridScalarResidue grid fixed.reference.2.1 grid.retainedHeight =
      gridScalarTargetResidue grid := by
  simp only [gridScalarResidue, ite_true, gridScalarTargetResidue,
    polynomialGrid_selected_radix, LocalGrid.targetModulus]

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. One threshold gives
all three scalar alternatives on the literal local grid; the near
condition is the unchanged condition from the local window theorem. -/
theorem eventually_actual_grid_residue_cases {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {epsilon separation beta : ℝ} (hepsilon : 0 < epsilon)
    (hsep : 0 < separation) (hbeta : 0 ≤ beta)
    (heps : epsilon ≤ testOmega shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p) separation ^ 4)
    (hheight : fixed.heightScale fixed.reference.2.1 = beta +
      testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed epsilon N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N
        (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta →
      let rho := testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p)
      let alpha := testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)
      let R := p ^ primeScaleHeight p N rho
      (gridScalarTargetResidue grid : ℝ) / R ≤ N ^ (-3 * alpha) ∧
      (∀ a h, h ≤ grid.lowerHeight a →
        ((gridScalarResidue grid a h : ℝ) ≤ N ^ (rho / 2) →
          (gridScalarResidue grid a h : ℝ) / R ≤ N ^ (-3 * alpha)) ∧
        (N ^ (rho / 2) < (gridScalarResidue grid a h : ℝ) →
          ((R / Nat.gcd R (gridScalarResidue grid a h) : ℕ) : ℝ) *
            gridScalarTargetResidue grid / R ≤
              (localRadix fixed epsilon N : ℝ) * N ^ (-3 * alpha))) ∧
      (∀ label h, h ≤ grid.lowerHeight label.2.1 → LocalNear grid label h →
        (gridScalarResidue grid label.2.1 h : ℝ) ≤ N ^ (rho / 2)) := by
  filter_upwards [eventually_polynomial_actual_residue_cases fixed hs hp hpdvd
    hepsilon hsep hbeta heps hheight] with N hcases
  intro grid hlower htarget
  dsimp only at hcases ⊢
  have hresidue := gridScalarResidue_eq_polynomialBottomResidue grid hlower
  have hstar := gridScalarTargetResidue_eq_polynomialTargetResidue grid hlower htarget
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hstar] using hcases.1
  · intro a h hh
    have hc := hcases.2 a h (by simpa only [hlower a] using hh)
    constructor
    · simpa only [hresidue a h] using hc.1
    · simpa only [hresidue a h, hstar] using hc.2.1
  · intro label h hh hnear
    have hc := hcases.2 label.2.1 h (by simpa only [hlower label.2.1] using hh)
    have hbound : grid.retainedHeight ≤ h + 8 := by
      have h := (abs_le.mp hnear.2).1
      omega
    have hsmall := hc.2.2 (by simpa only [htarget] using hbound)
    simpa only [hresidue label.2.1 h] using hsmall.le

/-- Paper: b:mb-residue. The original common-modulus choice supplies
the exact bounded integral complement at every actual lower height. -/
theorem eventually_actual_grid_integral_complements {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {epsilon separation beta : ℝ} (hepsilon : 0 < epsilon)
    (hsep : 0 < separation) (hbeta : (1 / 10 : ℝ) ≤ beta)
    (heps : epsilon ≤ testOmega shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p) separation ^ 4)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
      (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta a) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed epsilon N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      let R := p ^ primeScaleHeight p N
        (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      let M := polynomialBottomModuli fixed epsilon N
      ∀ L : ℕ, 1 ≤ L → grid.commonModulus = L * bottomLCM M →
        Nat.ModEq R (L * (bottomLCM M / M fixed.reference.2.1)) 1 →
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) →
        ∀ a h, h ≤ grid.lowerHeight a → ∃ c : ℤ,
          ((grid.commonModulus / R : ℕ) : ℝ) /
              (localBaseRadix fixed epsilon N a : ℝ) ^ h =
            c + (gridScalarResidue grid a h : ℝ) / R ∧
          |(c : ℝ)| ≤ grid.commonModulus := by
  filter_upwards [eventually_polynomial_actual_integral_complements fixed hs hp hpdvd
    hepsilon hsep hbeta heps hheight] with N hcomplements
  intro grid hlower
  dsimp only at hcomplements ⊢
  intro L hL hcommon hmod hforeign a h hh
  have hf : ∀ a, a ≠ fixed.reference.2.1 →
      polynomialBottomModuli fixed epsilon N a ∣
        (L * bottomLCM (polynomialBottomModuli fixed epsilon N)) /
          p ^ primeScaleHeight p N
            (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) := by
    simpa only [hcommon] using hforeign
  obtain ⟨c, hc, hbound⟩ := hcomplements L (by omega) hmod hf a h
    (by simpa only [hlower a] using hh)
  refine ⟨c, ?_, ?_⟩
  · simpa only [hcommon, gridScalarResidue_eq_polynomialBottomResidue grid hlower,
      Nat.cast_pow] using hc
  · simpa only [hcommon] using hbound

/-- Paper: b:mb-residue. One family of exact integral complements
serves every original lower test and its target term simultaneously. -/
theorem actual_grid_integral_complement_family {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (R : ℕ)
    (hcomplements : ∀ a h, h ≤ grid.lowerHeight a → ∃ c : ℤ,
      ((grid.commonModulus / R : ℕ) : ℝ) / (localBaseRadix fixed epsilon N a : ℝ) ^ h =
        c + (gridScalarResidue grid a h : ℝ) / R ∧ |(c : ℝ)| ≤ grid.commonModulus) :
    ∃ c : Fin shape.baseCount → ℕ → ℤ,
      (∀ a h, h ≤ grid.lowerHeight a →
        ((grid.commonModulus / R : ℕ) : ℝ) / (localBaseRadix fixed epsilon N a : ℝ) ^ h =
          c a h + (gridScalarResidue grid a h : ℝ) / R ∧ |(c a h : ℝ)| ≤ grid.commonModulus) ∧
      ((grid.commonModulus / R : ℕ) : ℝ) / grid.targetModulus =
        c fixed.reference.2.1 grid.retainedHeight + (gridScalarTargetResidue grid : ℝ) / R ∧
      |(c fixed.reference.2.1 grid.retainedHeight : ℝ)| ≤ grid.commonModulus := by
  let c : Fin shape.baseCount → ℕ → ℤ := fun a h =>
    if hh : h ≤ grid.lowerHeight a then (hcomplements a h hh).choose else 0
  have hc (a h) (hh : h ≤ grid.lowerHeight a) :
      ((grid.commonModulus / R : ℕ) : ℝ) / (localBaseRadix fixed epsilon N a : ℝ) ^ h =
        c a h + (gridScalarResidue grid a h : ℝ) / R ∧ |(c a h : ℝ)| ≤ grid.commonModulus := by
    simpa only [c, dif_pos hh] using (hcomplements a h hh).choose_spec
  refine ⟨c, hc, ?_, (hc fixed.reference.2.1 grid.retainedHeight grid.retainedHeight_le).2⟩
  have htarget := (hc fixed.reference.2.1 grid.retainedHeight grid.retainedHeight_le).1
  simpa only [polynomialGrid_selected_radix, gridScalarResidue_reference_retained,
    LocalGrid.targetModulus, Nat.cast_pow] using htarget

/-- Paper: b:mb-parameters, b:mb-nonzero. The explicit fourth-power
grid cap is small enough for all eighth-power mixed-test frequencies. -/
theorem eight_testOmega_fourth_le_testNu {degree : ℕ} (hs : 2 ≤ degree)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) :
    8 * testOmega degree lambda separation ^ 4 ≤ testNu degree lambda separation := by
  obtain ⟨ho, honear, hnuAlpha, horho, ho1⟩ := testOmega_bounds hs hlambda hlambda1 hsep
  have hnu := (testNu_bounds hs hlambda hsep).1
  have hsreal : (2 : ℝ) ≤ degree := by exact_mod_cast hs
  have hsquareDegree : (4 : ℝ) ≤ (degree : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((degree : ℝ) - 2)]
  have hfour : (1 : ℝ) ≤ 4 ^ degree := one_le_pow₀ (by norm_num)
  have hproduct := mul_le_mul_of_nonneg_left hfour
    (show (0 : ℝ) ≤ (10 : ℝ) ^ 8 * (degree : ℝ) ^ 2 by positivity)
  have hden : 8 ≤ (10 : ℝ) ^ 8 * (degree : ℝ) ^ 2 * 4 ^ degree := by nlinarith
  have hsmall : testOmega degree lambda separation ≤ testNu degree lambda separation / 8 := by
    exact div_le_div_of_nonneg_left hnu.le (by norm_num) hden
  have hsquare : testOmega degree lambda separation ^ 2 ≤ testOmega degree lambda separation := by
    nlinarith
  have hfourth : testOmega degree lambda separation ^ 4 ≤ testOmega degree lambda separation := by
    nlinarith [sq_nonneg (testOmega degree lambda separation),
      mul_self_le_mul_self (sq_nonneg (testOmega degree lambda separation)) hsquare]
  linarith

/-- Paper: b:mb-nonzero. The actual grid cap implies the mixed-test
frequency range before any particular lower test is selected. -/
theorem actual_grid_eighth_frequency_bound {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N lambda separation : ℝ} (hs : 2 ≤ shape.degree)
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hN : 1 ≤ N) (heps : epsilon ≤ testOmega shape.degree lambda separation ^ 4)
    (hQsize : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon) :
    (localRadix fixed epsilon N : ℝ) ^ 8 ≤ N ^ testNu shape.degree lambda separation := by
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (localRadix fixed epsilon N)) hQsize 8
  have he : 8 * epsilon ≤ testNu shape.degree lambda separation :=
    (mul_le_mul_of_nonneg_left heps (by norm_num)).trans
      (eight_testOmega_fourth_le_testNu hs hlambda hlambda1 hsep)
  apply (show (localRadix fixed epsilon N : ℝ) ^ 8 ≤ N ^ (8 * epsilon) by
    simpa only [rpow_nat_power (zero_le_one.trans hN), Nat.cast_ofNat, mul_comm epsilon] using hp).trans
  exact Real.rpow_le_rpow_of_exponent_le hN he

/-- Paper: b:mb-targetrange, b:mb-nonzero. The original selected height
on the actual grid has the target-log lower bound used in prime separation. -/
theorem actual_grid_target_log_lower {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N alpha beta : ℝ} (grid : LocalGrid fixed epsilon N)
    (htarget : grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N alpha beta)
    (hQ : 2 ≤ localRadix fixed epsilon N) (hN : 1 < N) (ha : 0 ≤ alpha)
    (hb : (1 / 10 : ℝ) ≤ beta) (heps : epsilon ≤ 1 / 1000)
    (hQsize : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon) :
    (99 / 1000 : ℝ) * Real.log N ≤ Real.log (grid.targetModulus : ℝ) := by
  simpa only [LocalGrid.targetModulus, htarget] using
    selected_target_log_lower hQ hN ha hb heps hQsize

end
end GelfondSarnak.Transfer.PolynomialRows.Connection
