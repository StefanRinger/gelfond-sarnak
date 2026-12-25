module

public import GelfondSarnak.Geometry.PrimeScale
public import GelfondSarnak.Parameters.PowerBudgets

@[expose] public section

/-! # The actual repeated floor choice of the base radices -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Filter

/-- Paper: b:local-window, b:mb-parameters. The selected radix is the exact lower base power at the
real scale. -/
def selectedRadix (q : ℕ) (N epsilon : ℝ) : ℕ := q ^ primeScaleHeight q N epsilon

/-- Paper: b:local-window, b:mb-parameters. The foreign radix exponent is the exact logarithmic
floor. -/
def radixExponent (q Q : ℕ) : ℕ := ⌊Real.logb (q : ℝ) (Q : ℝ)⌋₊

/-- Paper: b:local-window, b:mb-parameters. All base radices are obtained from the same selected
radix. -/
def repeatedRadix (q selected : ℕ) (N epsilon : ℝ) : ℕ :=
  q ^ radixExponent q (selectedRadix selected N epsilon)

/-- Paper: b:local-window. The original signed floor followed by `toNat` agrees exactly with the
natural floor. -/
theorem selectedRadix_integer_floor (q : ℕ) (N epsilon : ℝ) :
    selectedRadix q N epsilon = q ^ (Int.floor (epsilon * (Real.log N / Real.log q))).toNat := by
  simp only [selectedRadix, primeScaleHeight, Real.logb, Int.floor_toNat]

/-- Paper: b:local-window. -/
theorem radixExponent_integer_floor (q Q : ℕ) :
    radixExponent q Q = (Int.floor (Real.log (Q : ℝ) / Real.log q)).toNat := by
  simp only [radixExponent, Real.logb, Int.floor_toNat]

/-- Paper: b:local-window. Reading an exact selected-base power leaves its exponent unchanged. -/
theorem radixExponent_pow {q : ℕ} (hq : 2 ≤ q) (r : ℕ) : radixExponent q (q ^ r) = r := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqone : (q : ℝ) ≠ 1 := by exact_mod_cast (show q ≠ 1 by omega)
  unfold radixExponent
  have hqlog : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  rw [Nat.cast_pow, Real.logb_pow]
  simp only [Real.logb, div_self hqlog, mul_one]
  simp

/-- Paper: b:local-window. The selected entry satisfies `Q_* = Q` exactly. -/
theorem repeatedRadix_selected {q : ℕ} (hq : 2 ≤ q) (N epsilon : ℝ) :
    repeatedRadix q q N epsilon = selectedRadix q N epsilon := by
  unfold repeatedRadix selectedRadix
  rw [radixExponent_pow hq]

/-- Paper: b:local-window. The second floor loses at most one factor of its own base. -/
theorem radix_power_bounds {q Q : ℕ} (hq : 2 ≤ q) (hQ : 1 ≤ Q) :
    (Q : ℝ) / q ≤ ((q ^ radixExponent q Q : ℕ) : ℝ) ∧
      ((q ^ radixExponent q Q : ℕ) : ℝ) ≤ Q := by
  have h := primeScale_bounds (N := (Q : ℝ)) (rho := 1) hq (by exact_mod_cast hQ) (by norm_num)
  simpa only [Real.rpow_one, primeScaleHeight, one_mul, radixExponent] using h

/-- Paper: b:local-window, b:mb-parameters. Both actual floors together cost only the product of the
selected and current bases. -/
theorem repeatedRadix_bounds {q selected : ℕ} (hq : 2 ≤ q) (hselected : 2 ≤ selected)
    {N epsilon : ℝ} (hN : 1 ≤ N) (hepsilon : 0 ≤ epsilon) :
    N ^ epsilon / ((selected : ℝ) * q) ≤ (repeatedRadix q selected N epsilon : ℝ) ∧
      (repeatedRadix q selected N epsilon : ℝ) ≤ N ^ epsilon := by
  have hQ : 1 ≤ selectedRadix selected N epsilon :=
    one_le_pow₀ (show 1 ≤ selected by omega)
  have hfirst := primeScale_bounds hselected hN hepsilon
  have hsecond := radix_power_bounds hq hQ
  constructor
  · have h := div_le_div_of_nonneg_right hfirst.1 (show (0 : ℝ) ≤ q by positivity)
    apply le_trans ?_ hsecond.1
    simpa only [selectedRadix, div_div] using h
  · exact hsecond.2.trans hfirst.2

/-- Paper: b:local-window. The actual radices lie between `N^(epsilon/2)` and `N^epsilon`
eventually. -/
theorem eventual_repeatedRadix_bounds {q selected : ℕ} (hq : 2 ≤ q) (hselected : 2 ≤ selected)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in atTop,
      N ^ (epsilon / 2) ≤ (repeatedRadix q selected N epsilon : ℝ) ∧
        (repeatedRadix q selected N epsilon : ℝ) ≤ N ^ epsilon := by
  have hc : 0 < ((selected : ℝ) * q)⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_rpow_le_const_mul_rpow hc (by linarith : epsilon / 2 < epsilon)]
      with N hN hpow
  obtain ⟨hlower, hupper⟩ := repeatedRadix_bounds hq hselected hN hepsilon.le
  refine ⟨?_, hupper⟩
  apply le_trans ?_ hlower
  simpa only [div_eq_mul_inv, mul_comm] using hpow

/-- Paper: b:local-window. Every radix and its exponent are admissible eventually, uniformly over a
finite base family. -/
theorem eventual_family_radix_bounds {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, 2 ≤ q i) (star : ι) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in atTop, ∀ i,
      N ^ (epsilon / 2) ≤ (repeatedRadix (q i) (q star) N epsilon : ℝ) ∧
        (repeatedRadix (q i) (q star) N epsilon : ℝ) ≤ N ^ epsilon ∧
        4 ≤ repeatedRadix (q i) (q star) N epsilon ∧
        0 < radixExponent (q i) (selectedRadix (q star) N epsilon) := by
  have heach (i : ι) := eventual_repeatedRadix_bounds (hq i) (hq star) hepsilon
  filter_upwards [Filter.eventually_all.mpr heach,
    Parameters.eventually_constant_le_rpow (by positivity : 0 < epsilon / 2) 4] with N hN hfour
  intro i
  have hfour' : 4 ≤ repeatedRadix (q i) (q star) N epsilon := by
    exact_mod_cast hfour.trans (hN i).1
  refine ⟨(hN i).1, (hN i).2, hfour', ?_⟩
  by_contra hn
  have hz : radixExponent (q i) (selectedRadix (q star) N epsilon) = 0 := by omega
  simp only [repeatedRadix, hz, pow_zero] at hfour'
  omega

/-- Paper: b:mb-upper. A uniform positive radix exponent bounds the number of retained heights. -/
theorem ceilingHeight_uniform_bound {Q : ℕ} (hQ : 2 ≤ Q) {N epsilon length : ℝ}
    (hN : 1 < N) (hepsilon : 0 < epsilon) (hlength : 0 ≤ length)
    (hQlower : N ^ (epsilon / 2) ≤ (Q : ℝ)) :
    ceilingHeight Q N length ≤ ⌈2 * length / epsilon⌉₊ := by
  have hNpos := zero_lt_one.trans hN
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos (epsilon / 2)) hQlower
  rw [Real.log_rpow hNpos] at hlog
  have hratio : Real.log N / Real.log Q ≤ 2 / epsilon := by
    apply (div_le_div_iff₀ hlogQ hepsilon).mpr
    nlinarith
  apply Nat.ceil_mono
  unfold Real.logb
  have h := mul_le_mul_of_nonneg_left hratio hlength
  convert h using 1 <;> ring

end GelfondSarnak.TestGeometry
