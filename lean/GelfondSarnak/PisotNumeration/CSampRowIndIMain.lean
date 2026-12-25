import GelfondSarnak.PisotNumeration.CSampRowIndI
import GelfondSarnak.PisotNumeration.CSampReserved
import GelfondSarnak.Transfer.RowBudget
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

/-!
# `c:row-independence`, Type I

Paper, proof of Proposition `c:arithmetic-sampling`, "Independence of the finite polynomial
rows", Type I. For a vector `α ∈ ℝ^r` with a Liouville bound `c_L ≤ ‖k·α‖ ‖k‖^r`
(for the Pisot row `α = (β, …, β^{d−1})`, `calg_liouville`), all but
`L N^{−10K}` of the integers `y` of any interval of length `L ≥ N^{K^{11}}` satisfy the
inequality of `c:row-independence` for the Type I rows `{α_c y^ρ : ρ < s}`.

The proof is the paper's: for each nonzero array through `N^{K²}`, either the nonconstant
part vanishes and the norm (Liouville) gives the gap, or Weyl's inequality in `y`
(`csampTI_mode`) gives means `N^{−K⁴}` through `N^{2K⁴}` and one tent counts the small values
(`csampTI_count_one`); a union over the `(3N^{K²})^{r(s+1)²}` arrays finishes.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Parameters Filter

/-- The natural-number consequences of the Type I condition on `K`. -/
theorem csampTI_K_facts {r s K : ℕ} (hK : 10 ^ 6 * (r + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    r * (s + 1) ^ 2 ≤ K ∧ 2 ^ s ≤ K ∧ s ≤ K ∧ r ≤ K ∧ 10 ^ 6 ≤ K := by
  have h4 : s + 1 ≤ 4 ^ s := Nat.lt_pow_self (by norm_num)
  have h24 : 2 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by norm_num) s
  have hw : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have hz : 1 ≤ (s + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hP : (r + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K := by
    refine le_trans ?_ hK
    calc (r + 1) * (s + 1) ^ 3 * 4 ^ s = 1 * ((r + 1) * (s + 1) ^ 3 * 4 ^ s) := by ring
      _ ≤ 10 ^ 6 * ((r + 1) * (s + 1) ^ 3 * 4 ^ s) := by gcongr; norm_num
      _ = 10 ^ 6 * (r + 1) * (s + 1) ^ 3 * 4 ^ s := by ring
  have hP1 : 1 ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hP
    calc r * (s + 1) ^ 2 ≤ (r + 1) * (s + 1) ^ 3 * 1 := by
          rw [mul_one]; gcongr
          · omega
          · omega
      _ ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := by gcongr
  · refine le_trans ?_ hP
    calc 2 ^ s ≤ 1 * 1 * 4 ^ s := by rw [one_mul, one_mul]; exact h24
      _ ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := by gcongr <;> omega
  · refine le_trans ?_ hP
    calc s ≤ 1 * 1 * 4 ^ s := by omega
      _ ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := by gcongr <;> omega
  · refine le_trans ?_ hP
    calc r ≤ (r + 1) * 1 * 1 := by omega
      _ ≤ (r + 1) * (s + 1) ^ 3 * 4 ^ s := by gcongr
  · refine le_trans ?_ hK
    calc 10 ^ 6 = 10 ^ 6 * 1 := by ring
      _ ≤ 10 ^ 6 * ((r + 1) * (s + 1) ^ 3 * 4 ^ s) := by gcongr
      _ = 10 ^ 6 * (r + 1) * (s + 1) ^ 3 * 4 ^ s := by ring

/-- The real exponent inequalities of the Type I count. -/
theorem csampTI_exp_facts {r s K : ℕ} (hK : 10 ^ 6 * (r + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K)
    (Kr E X : ℝ) (hKr : Kr = K) (hE : E = Kr ^ 4 * 2 ^ s + 1)
    (hX : X = E * s + 2 * Kr ^ 4 + Kr ^ 2 + 1) :
    -E < -(Kr ^ 4 * 2 ^ s) ∧ E - Kr ^ 11 < -(Kr ^ 4 * 2 ^ s) ∧
      (r : ℝ) * X - Kr ^ 11 < -(Kr ^ 4 * 2 ^ s) ∧ -(Kr ^ 4) < -((r : ℝ) * Kr ^ 2) ∧
      Kr ^ 2 * ((r * (s + 1) ^ 2 : ℕ) : ℝ) - Kr ^ 4 < -(10 * Kr) ∧
      0 < E ∧ 0 < Kr ∧ 0 < X := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := csampTI_K_facts hK
  have hK6 : (10 : ℝ) ^ 6 ≤ Kr := by rw [hKr]; exact_mod_cast h5
  have hK1 : (1 : ℝ) ≤ Kr := le_trans (by norm_num) hK6
  have hK0 : (0 : ℝ) < Kr := by linarith
  have hnB : ((r * (s + 1) ^ 2 : ℕ) : ℝ) ≤ Kr := by rw [hKr]; exact_mod_cast h1
  have ht : (2 : ℝ) ^ s ≤ Kr := by rw [hKr]; exact_mod_cast h2
  have hsK : (s : ℝ) ≤ Kr := by rw [hKr]; exact_mod_cast h3
  have hrK : (r : ℝ) ≤ Kr := by rw [hKr]; exact_mod_cast h4
  have ht0 : (0 : ℝ) < 2 ^ s := by positivity
  have hp : ∀ a b : ℕ, a ≤ b → Kr ^ a ≤ Kr ^ b := fun a b hab => pow_le_pow_right₀ hK1 hab
  have hK4t : Kr ^ 4 * 2 ^ s ≤ Kr ^ 5 := by
    calc Kr ^ 4 * 2 ^ s ≤ Kr ^ 4 * Kr := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = Kr ^ 5 := by ring
  have hK5 : 1 ≤ Kr ^ 5 := one_le_pow₀ hK1
  have hbig : ∀ a : ℕ, 7 * Kr ^ a < Kr ^ (a + 4) := fun a => by
    have h7 : (7 : ℝ) < Kr ^ 4 := by
      have : (10 : ℝ) ^ 6 ≤ Kr ^ 4 := le_trans hK6 (by
        calc Kr = Kr ^ 1 := (pow_one _).symm
          _ ≤ Kr ^ 4 := hp 1 4 (by norm_num))
      linarith
    have hpa : 0 < Kr ^ a := by positivity
    calc 7 * Kr ^ a < Kr ^ 4 * Kr ^ a := by nlinarith
      _ = Kr ^ (a + 4) := by ring
  have hE0 : 0 < E := by rw [hE]; positivity
  have hEle : E ≤ 2 * Kr ^ 5 := by rw [hE]; linarith
  have hXle : X ≤ 6 * Kr ^ 6 := by
    have hEs : E * s ≤ 2 * Kr ^ 6 := by
      calc E * s ≤ 2 * Kr ^ 5 * Kr := mul_le_mul hEle hsK (Nat.cast_nonneg _) (by positivity)
        _ = 2 * Kr ^ 6 := by ring
    have := hp 4 6 (by norm_num)
    have := hp 2 6 (by norm_num)
    have : (1 : ℝ) ≤ Kr ^ 6 := one_le_pow₀ hK1
    rw [hX]; linarith
  have hX0 : 0 < X := by rw [hX]; have := hE0.le; positivity
  refine ⟨by rw [hE]; linarith, ?_, ?_, ?_, ?_, hE0, hK0, hX0⟩
  · have h11 : 7 * Kr ^ 7 < Kr ^ 11 := hbig 7
    have := hp 5 7 (by norm_num)
    linarith
  · have hrX : (r : ℝ) * X ≤ 6 * Kr ^ 7 := by
      calc (r : ℝ) * X ≤ Kr * (6 * Kr ^ 6) := mul_le_mul hrK hXle hX0.le hK0.le
        _ = 6 * Kr ^ 7 := by ring
    have h11 : 7 * Kr ^ 7 < Kr ^ 11 := hbig 7
    have := hp 5 7 (by norm_num)
    linarith
  · have h3 : (r : ℝ) * Kr ^ 2 ≤ Kr ^ 3 := by
      calc (r : ℝ) * Kr ^ 2 ≤ Kr * Kr ^ 2 := mul_le_mul_of_nonneg_right hrK (by positivity)
        _ = Kr ^ 3 := by ring
    have := hbig 0
    have : Kr ^ 3 < Kr ^ 4 := by
      have : Kr ^ 4 = Kr * Kr ^ 3 := by ring
      nlinarith [pow_pos hK0 3]
    linarith
  · have h3 : Kr ^ 2 * ((r * (s + 1) ^ 2 : ℕ) : ℝ) ≤ Kr ^ 3 := by
      calc Kr ^ 2 * ((r * (s + 1) ^ 2 : ℕ) : ℝ) ≤ Kr ^ 2 * Kr :=
            mul_le_mul_of_nonneg_left hnB (by positivity)
        _ = Kr ^ 3 := by ring
    have h10 : 10 * Kr ≤ Kr ^ 3 := by
      have : (10 : ℝ) ≤ Kr ^ 2 := le_trans (by norm_num) (le_trans hK6 (by
        calc Kr = Kr ^ 1 := (pow_one _).symm
          _ ≤ Kr ^ 2 := hp 1 2 (by norm_num)))
      calc 10 * Kr ≤ Kr ^ 2 * Kr := mul_le_mul_of_nonneg_right this hK0.le
        _ = Kr ^ 3 := by ring
    have h7 : 7 * Kr ^ 3 < Kr ^ 7 := hbig 3
    have : Kr ^ 3 * 2 < Kr ^ 4 := by
      have hk3 : 0 < Kr ^ 3 := pow_pos hK0 3
      have : 2 * Kr ^ 3 ≤ Kr * Kr ^ 3 := mul_le_mul_of_nonneg_right (by linarith) hk3.le
      have h4 : Kr ^ 4 = Kr * Kr ^ 3 := by ring
      nlinarith
    linarith

/-- `(N^{−a})^{2^s} = N^{−a 2^s}`. -/
theorem csamp_rpow_neg_pow {N : ℝ} (hN : 0 < N) (a : ℝ) (s : ℕ) :
    (N ^ (-a)) ^ (2 ^ s) = N ^ (-(a * 2 ^ s)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1
  push_cast; ring

/-- A Liouville bound gives the row tests `RowNonresonance α F (c_L F^{−r})`. -/
theorem csamp_liouville_nonres {r : ℕ} (α : Fin r → ℝ) {cL : ℝ}
    (hLiou : ∀ k : Fin r → ℤ, k ≠ 0 → cL ≤ circleNorm (∑ c, (k c : ℝ) * α c) * ‖k‖ ^ r)
    {F : ℝ} (hF : 1 ≤ F) : RowNonresonance α F (cL / F ^ r) := by
  intro f hf hcoeff
  have hn : ‖f‖ ≤ F := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun c => ?_
    rw [Int.norm_eq_abs]
    exact_mod_cast hcoeff c
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have h := hLiou f hf
  have hFr : 0 < F ^ r := by positivity
  rw [div_le_iff₀ hFr]
  calc cL ≤ circleNorm (∑ c, (f c : ℝ) * α c) * ‖f‖ ^ r := h
    _ ≤ circleNorm (∑ c, (f c : ℝ) * α c) * F ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hn r) (by unfold circleNorm; positivity)

/-- `|z| ≤ x` for an integer gives `|z| ≤ ⌊x⌋₊`. -/
theorem csamp_abs_le_floor {z : ℤ} {x : ℝ} (h : |(z : ℝ)| ≤ x) : |z| ≤ (⌊x⌋₊ : ℤ) := by
  have h1 : (z.natAbs : ℝ) ≤ x := by rw [Nat.cast_natAbs, Int.cast_abs]; exact h
  have h2 : z.natAbs ≤ ⌊x⌋₊ := Nat.le_floor h1
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2

end GelfondSarnak.PisotNumeration
