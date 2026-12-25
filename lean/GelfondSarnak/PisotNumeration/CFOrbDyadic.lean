import GelfondSarnak.PisotNumeration.CFOrbInterval

/-!
# The dyadic decomposition of the orbit-expectation sum

Paper, proof of Theorem `c:finite-state-orbit`: Lemma `c:marker-failure` (3) holds on the
dyadic blocks `[Y, 2Y)`; the blocks with `√X ≤ Y ≤ X` cover `[⌈Y₀⌉, ⌊X⌋]`, `Y₀ = X/2^J ≤ 4√X`,
`J = ⌊log₂ ⌊√X⌋⌋`, and the initial range is trivial.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- Paper, c:finite-state-orbit (proof): the dyadic decomposition, with a uniform block
bound `B_d` on the blocks `[Y, 2Y)`, `√X ≤ Y ≤ X`. -/
theorem cfOrb_dyadic {X : ℝ} (hX : 4 ≤ X) (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hF0 : ∀ n, ⌊X⌋₊ < n → F n = 0) (Bd : ℝ)
    (hB : ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X → ‖∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, F n‖ ≤ Bd) :
    ‖∑ n ∈ range (⌊X⌋₊ + 1), F n‖ ≤
      4 * Real.sqrt X + 1 + ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * Bd := by
  have hX0 : 0 < X := by linarith
  have hsq : 2 ≤ Real.sqrt X := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX
  have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  set J := Nat.log 2 ⌊Real.sqrt X⌋₊ with hJ
  have hfl : ⌊Real.sqrt X⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have h2J : ((2 ^ J : ℕ) : ℝ) ≤ Real.sqrt X :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hfl : ((2 ^ J : ℕ) : ℝ) ≤ ⌊Real.sqrt X⌋₊).trans
      (Nat.floor_le (by positivity))
  have h2J' : Real.sqrt X / 4 < ((2 ^ J : ℕ) : ℝ) := by
    have h1 : ⌊Real.sqrt X⌋₊ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : Real.sqrt X - 1 < ⌊Real.sqrt X⌋₊ := Nat.sub_one_lt_floor _
    have h3 : (⌊Real.sqrt X⌋₊ : ℝ) < ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3 ⊢
    rw [pow_succ] at h3
    linarith
  push_cast at h2J h2J'
  have hpJ : (0 : ℝ) < 2 ^ J := by positivity
  set Y₀ : ℝ := X / 2 ^ J with hY₀
  have hY₀0 : 0 < Y₀ := by positivity
  have hY₀sq : Real.sqrt X ≤ Y₀ := by
    rw [hY₀, le_div_iff₀ hpJ]
    calc Real.sqrt X * 2 ^ J ≤ Real.sqrt X * Real.sqrt X :=
          mul_le_mul_of_nonneg_left h2J (by positivity)
      _ = X := hsqX
  have hY₀4 : Y₀ ≤ 4 * Real.sqrt X := by
    rw [hY₀, div_le_iff₀ hpJ]
    nlinarith
  set a : ℕ → ℕ := fun i => ⌈Y₀ * 2 ^ i⌉₊ with ha
  have hamono : Monotone a := by
    intro i j hij
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hY₀0.le)
  have haJ : a (J + 1) = ⌈2 * X⌉₊ := by
    simp only [ha]
    congr 1
    rw [hY₀, pow_succ]
    field_simp
  have hXa : ⌊X⌋₊ + 1 ≤ a (J + 1) := by
    rw [haJ]
    have : (⌊X⌋₊ : ℝ) < ⌈2 * X⌉₊ :=
      (Nat.floor_le hX0.le).trans_lt ((by linarith : X < 2 * X).trans_le (Nat.le_ceil _))
    exact_mod_cast this
  have hsum : ∑ n ∈ range (⌊X⌋₊ + 1), F n = ∑ n ∈ range (a (J + 1)), F n := by
    refine Finset.sum_subset (range_subset_range.2 hXa) fun n hn hn' => ?_
    exact hF0 n (by rw [mem_range] at hn'; omega)
  rw [hsum, ← Finset.sum_range_add_sum_Ico _ (hamono (Nat.zero_le (J + 1))),
    cfOrb_sum_Ico_mono a hamono F (J + 1)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun n _ => hF n).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    have : (a 0 : ℝ) ≤ Y₀ + 1 := by
      simp only [ha, pow_zero, mul_one]
      exact (Nat.ceil_lt_add_one hY₀0.le).le
    linarith
  · refine (norm_sum_le _ _).trans ?_
    have hb : ∀ i ∈ range (J + 1), ‖∑ n ∈ Ico (a i) (a (i + 1)), F n‖ ≤ Bd := by
      intro i hi
      have hi' : i ≤ J := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hY1 : Y₀ ≤ Y₀ * 2 ^ i := le_mul_of_one_le_right hY₀0.le (one_le_pow₀ (by norm_num))
      have hY2 : Y₀ * 2 ^ i ≤ X := by
        calc Y₀ * 2 ^ i ≤ Y₀ * 2 ^ J :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi') hY₀0.le
          _ = X := by rw [hY₀]; field_simp
      have e : a (i + 1) = ⌈2 * (Y₀ * 2 ^ i)⌉₊ := by
        simp only [ha]; congr 1; rw [pow_succ]; ring
      rw [e]
      exact hB _ (hY₀sq.trans hY1) hY2
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]

end GelfondSarnak.PisotNumeration
