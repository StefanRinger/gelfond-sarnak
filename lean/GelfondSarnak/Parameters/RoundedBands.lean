module

public import GelfondSarnak.Parameters.Epsilon
public import GelfondSarnak.Geometry.GridScales

@[expose] public section

/-! # Exact rounded height ranges and the width inequality on every digit grid -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical
open scoped BigOperators

/-- The rounded upper endpoint of a real height band. -/
def roundedHeight (Q : ℕ) (N endpoint : ℝ) : ℕ := ⌈endpoint * Real.logb (Q : ℝ) N⌉₊

/-- Paper: `b:sp-width`, ceiling endpoints differ from their real heights by at most one. -/
theorem roundedHeight_bounds {Q : ℕ} (hQ : 2 ≤ Q) {N endpoint : ℝ}
    (hN : 1 ≤ N) (hendpoint : 0 ≤ endpoint) :
    endpoint * Real.logb (Q : ℝ) N ≤ (roundedHeight Q N endpoint : ℝ) ∧
      (roundedHeight Q N endpoint : ℝ) < endpoint * Real.logb (Q : ℝ) N + 1 := by
  have hnonneg : 0 ≤ endpoint * Real.logb (Q : ℝ) N := by
    apply mul_nonneg hendpoint
    exact div_nonneg (Real.log_nonneg hN) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q by omega)))
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hnonneg⟩

/-- Paper: `b:sp-width`, the ratio of logarithms is uniformly at least `1/epsilon`. -/
theorem logb_lower_of_radix_upper {Q : ℕ} (hQ : 2 ≤ Q) {N epsilon : ℝ}
    (hN : 1 < N) (hepsilon : 0 < epsilon) (hQupper : (Q : ℝ) ≤ N ^ epsilon) :
    1 / epsilon ≤ Real.logb (Q : ℝ) N := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
  have hlog := Real.log_le_log hQpos hQupper
  rw [Real.log_rpow (zero_lt_one.trans hN)] at hlog
  apply (div_le_div_iff₀ hepsilon hlogQ).2
  simpa only [one_mul, mul_comm] using hlog

/-- Paper: `b:sp-width`, rounding leaves a nonempty half-open integer range, including the shifted
bottom endpoint. -/
theorem roundedBand_nonempty {Q lowerHeight : ℕ} (hQ : 2 ≤ Q) {N lower upper error : ℝ}
    (hN : 1 ≤ N) (hupper : 0 ≤ upper)
    (hlower : (lowerHeight : ℝ) ≤ lower * Real.logb (Q : ℝ) N + error)
    (hwidth : error < (upper - lower) * Real.logb (Q : ℝ) N) :
    lowerHeight < roundedHeight Q N upper := by
  have hh := (roundedHeight_bounds hQ hN hupper).1
  have hlt : (lowerHeight : ℝ) < (roundedHeight Q N upper : ℝ) := by nlinarith
  exact_mod_cast hlt

/-- Paper: `b:sp-width`, all powers in a rounded band divide its largest power exactly. -/
theorem roundedBand_power_dvd {Q lower upper h : ℕ} (hh : h ∈ Finset.Ioc lower upper) :
    Q ^ h ∣ Q ^ upper := pow_dvd_pow Q (Finset.mem_Ioc.1 hh).2

/-- Paper: `b:sp-width`, the quotient of powers is bounded before any exponent absorption. -/
theorem roundedBand_power_ratio {Q lowerHeight h : ℕ} (hQ : 2 ≤ Q)
    {N lower upper error : ℝ} (hN : 1 < N) (hupper : 0 ≤ upper)
    (herror : 0 ≤ error)
    (hlower : lower * Real.logb (Q : ℝ) N - error ≤ (lowerHeight : ℝ))
    (hh : h ∈ Finset.Ioc lowerHeight (roundedHeight Q N upper)) :
    (Q : ℝ) ^ roundedHeight Q N upper / (Q : ℝ) ^ h ≤
      (Q : ℝ) ^ (error + 1) * N ^ (upper - lower) := by
  have hQone : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < Q := zero_lt_one.trans hQone
  have hh' := Finset.mem_Ioc.1 hh
  have hhlo : (lowerHeight : ℝ) < h := by exact_mod_cast hh'.1
  have hhupper := (roundedHeight_bounds hQ hN.le hupper).2
  have hexp : (roundedHeight Q N upper : ℝ) - h ≤
      error + 1 + (upper - lower) * Real.logb (Q : ℝ) N := by nlinarith
  calc
    _ = (Q : ℝ) ^ ((roundedHeight Q N upper : ℝ) - h) := by
      rw [Real.rpow_sub hQpos, Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ (Q : ℝ) ^ (error + 1 + (upper - lower) * Real.logb (Q : ℝ) N) :=
      Real.rpow_le_rpow_of_exponent_le hQone.le hexp
    _ = (Q : ℝ) ^ (error + 1) * N ^ (upper - lower) := by
      rw [Real.rpow_add hQpos]
      congr 1
      rw [mul_comm (upper - lower), Real.rpow_mul hQpos.le,
        Real.rpow_logb hQpos hQone.ne' (zero_lt_one.trans hN)]

/-- Paper: `b:sp-width`, the paper's `Q^(s+7) N^(gamma/20)` bound follows from the actual shifted
bottom-height tolerance. -/
theorem roundedBand_paper_width {Q Qmax lowerHeight h s : ℕ} (hQ : 2 ≤ Q)
    (hQQ : Q ≤ Qmax) {N lower upper gamma : ℝ} (hN : 1 < N) (hupper : 0 ≤ upper)
    (hlower : |(lowerHeight : ℝ) - lower * Real.logb (Q : ℝ) N| ≤ (s : ℝ) + 5)
    (hwidth : upper - lower ≤ gamma / 20)
    (hh : h ∈ Finset.Ioc lowerHeight (roundedHeight Q N upper)) :
    (Q : ℝ) ^ roundedHeight Q N upper / (Q : ℝ) ^ h ≤
      (Qmax : ℝ) ^ (s + 7) * N ^ (gamma / 20) := by
  have hl := (abs_le.1 hlower).1
  have hratio := roundedBand_power_ratio hQ hN hupper (show (0 : ℝ) ≤ s + 5 by positivity)
    (by linarith : lower * Real.logb (Q : ℝ) N - ((s : ℝ) + 5) ≤ lowerHeight) hh
  apply hratio.trans
  apply mul_le_mul
  · have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    have hQmax : (Q : ℝ) ≤ Qmax := by exact_mod_cast hQQ
    calc
      (Q : ℝ) ^ ((s : ℝ) + 5 + 1) ≤ (Q : ℝ) ^ ((s + 7 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hQone (by push_cast; linarith)
      _ = (Q : ℝ) ^ (s + 7) := Real.rpow_natCast _ _
      _ ≤ (Qmax : ℝ) ^ (s + 7) := pow_le_pow_left₀ (by positivity) hQmax _
  · exact Real.rpow_le_rpow_of_exponent_le hN.le hwidth
  · exact Real.rpow_nonneg (zero_lt_one.trans hN).le _
  · positivity

/-- Paper: `b:sp-width`, the final width absorption is a direct consequence of the epsilon budget.
-/
theorem width_power_absorption {N epsilon gamma : ℝ} {Q s : ℕ}
    (hN : 1 ≤ N) (hQ : (Q : ℝ) ≤ N ^ epsilon)
    (hbudget : epsilon * (s + 7 : ℕ) ≤ gamma / 20) :
    (Q : ℝ) ^ (s + 7) * N ^ (gamma / 20) ≤ N ^ (gamma / 10) := by
  have hNpos := zero_lt_one.trans_le hN
  calc
    _ ≤ (N ^ epsilon) ^ (s + 7) * N ^ (gamma / 20) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ _) (by positivity)
    _ = N ^ (epsilon * (s + 7 : ℕ) + gamma / 20) := by
      rw [rpow_nat_power hNpos.le, Real.rpow_add hNpos]
    _ ≤ N ^ (gamma / 10) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)

end GelfondSarnak.Parameters
