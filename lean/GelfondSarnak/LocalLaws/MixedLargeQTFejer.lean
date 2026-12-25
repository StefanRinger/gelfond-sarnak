import GelfondSarnak.LocalLaws.MixedLargeQSDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Mixed character bounds, case Q: the weighted mass of one slope test

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Slope and
original-offset tests in case Q": "Write `l = 0` for the first test and take an extra nonzero
multiplier `a` … The multiplied phase is `uβ` … On all other tuples (`cllt:jointweight`) for
normalized weights gives discrepancy `O(Q^{-60} + Q^{120} N^{-20K})` in the testing phase as `u`
varies. Summing over `O(Q^{30})` tests and using (`cllt:jointweight`) also on the exceptions
gives total failure mass `O(Q^{-10})`."

The Fejér step is done with the nonnegative majorant
`1[‖θ‖ < η] ≤ (4/A²) |∑_{j<A} e(jθ)|²` (valid for `2πAη ≤ 1`, since then every
`cos(2πj(θ − round θ)) ≥ 1/2`), whose Fourier coefficients are the pair counts
`#{(j, j') : j − j' = a}`. The mean property `cllt:jointweight` at the frequencies `(j − j')β`
(all with denominator dividing `M_b`) gives

`∑_{u ∈ [1, U]} W(u) 1[‖uβ‖ < η] ≤ U (4/A²) ∑_{j, j' < A} (1[(j − j')β ∈ ℤ] + ν)`

(`qt_fejer_mass`). The exceptional frequencies (`(j − j')β ∈ ℤ` with `j ≠ j'`) are counted by the
congruence estimate (file `MixedLargeQTCong.lean`); `j = j'` gives the main term `U · 4/A`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration

open scoped ComplexConjugate

/-- Reindexing `∑_{u ∈ [1, U]} = ∑_{n < U}` with `u = 1 + n`. -/
theorem qt_sum_Icc_eq_range {M : Type*} [AddCommMonoid M] (U : ℕ) (V : ℤ → M) :
    ∑ u ∈ Finset.Icc (1 : ℤ) U, V u = ∑ n ∈ Finset.range U, V (1 + (n : ℤ)) := by
  refine Finset.sum_nbij' (fun u => (u - 1).toNat) (fun n => 1 + (n : ℤ)) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
  · omega
  · omega
  · omega
  · omega
  · congr 1; omega

theorem qt_eR_add (a b : ℝ) : eR (a + b) = eR a * eR b := by
  unfold eR; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem qt_conj_eR (a : ℝ) : conj (eR a) = eR (-a) := by
  unfold eR
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

theorem qt_eR_re (a : ℝ) : (eR a).re = Real.cos (2 * Real.pi * a) := by
  unfold eR
  have : (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- Paper: `cllt:mixed-tests`, case Q, the Fejér majorant: if `‖θ‖ < η` and `2πAη ≤ 1`, then
`|∑_{j<A} e(jθ)| ≥ A/2`. -/
theorem qt_fejer_lower {A : ℕ} {η θ : ℝ} (hAη : 2 * Real.pi * A * η ≤ 1)
    (hθ : distZ θ < η) :
    (A : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range A, eR ((j : ℝ) * θ)‖ := by
  set r : ℝ := θ - (round θ : ℝ) with hr
  have hr' : |r| < η := hθ
  have hre : ∀ j ∈ Finset.range A, (1 : ℝ) / 2 ≤ (eR ((j : ℝ) * θ)).re := by
    intro j hj
    have hjA : (j : ℝ) ≤ A := by exact_mod_cast (Finset.mem_range.1 hj).le
    rw [qt_eR_re]
    have e1 : 2 * Real.pi * ((j : ℝ) * θ) =
        2 * Real.pi * ((j : ℝ) * r) + ((j * round θ : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hr]; push_cast; ring
    rw [e1, Real.cos_add_int_mul_two_pi]
    have hx : |2 * Real.pi * ((j : ℝ) * r)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_mul,
        Nat.abs_cast]
      calc 2 * Real.pi * ((j : ℝ) * |r|) ≤ 2 * Real.pi * ((A : ℝ) * η) := by
            gcongr
        _ = 2 * Real.pi * A * η := by ring
        _ ≤ 1 := hAη
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ((j : ℝ) * r))
    have h2 : (2 * Real.pi * ((j : ℝ) * r)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (2 * Real.pi * ((j : ℝ) * r))]
    linarith
  have hsum : (A : ℝ) / 2 ≤ (∑ j ∈ Finset.range A, eR ((j : ℝ) * θ)).re := by
    rw [Complex.re_sum]
    calc (A : ℝ) / 2 = ∑ _j ∈ Finset.range A, (1 : ℝ) / 2 := by simp; ring
      _ ≤ _ := Finset.sum_le_sum hre
  exact hsum.trans (Complex.re_le_norm _)

/-- `|∑_{j<A} e(jθ)|² = ∑_{j,j'<A} e((j − j')θ)`. -/
theorem qt_normSq_sum_eR (A : ℕ) (θ : ℝ) :
    ((‖∑ j ∈ Finset.range A, eR ((j : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, eR (((j : ℝ) - j') * θ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [qt_conj_eR, ← qt_eR_add]
  congr 1; ring

/-- Paper: `cllt:mixed-tests`, case Q, one slope test with the mean property
`cllt:jointweight`: for a rational phase `β` with `β M_b ∈ ℤ` and a nonnegative weight `W(u)` whose
twisted means at all rationals with denominator dividing `M_b` are `1[γ ∈ ℤ] + O(ν)`,

`∑_{u ∈ [1, U]} W(u) 1[‖uβ‖ < η] ≤ U (4/A²) ∑_{j, j' < A} (1[(j − j')β ∈ ℤ] + ν)`

whenever `2πAη ≤ 1`. -/
theorem qt_fejer_mass {U A : ℕ} (hA : 1 ≤ A) {η ν : ℝ}
    (hAη : 2 * Real.pi * A * η ≤ 1) {Mb : ℕ} (β : ℚ) (hβ : (β * Mb).den = 1)
    (W : ℤ → ℝ) (hW : ∀ u, 0 ≤ W u)
    (hmean : ∀ γ : ℚ, (γ * Mb).den = 1 →
      ‖intervalMean 1 U (fun u => (W u : ℂ) * eR ((u : ℝ) * γ)) -
        (if γ.den = 1 then 1 else 0)‖ ≤ ν) :
    ∑ u ∈ Finset.Icc (1 : ℤ) U, (if distZ ((u : ℝ) * β) < η then W u else 0) ≤
      U * (4 / (A : ℝ) ^ 2) * ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A,
        ((if (((j : ℚ) - j') * β).den = 1 then 1 else 0 : ℝ) + ν) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  set S : ℤ → ℝ := fun u => ‖∑ j ∈ Finset.range A, eR ((j : ℝ) * ((u : ℝ) * β))‖ ^ 2 with hS
  -- pointwise majorant
  have hpt : ∀ u ∈ Finset.Icc (1 : ℤ) U, (if distZ ((u : ℝ) * β) < η then W u else 0) ≤
      (4 / (A : ℝ) ^ 2) * (W u * S u) := by
    intro u _
    split_ifs with h
    · have hl := qt_fejer_lower hAη h
      have hsq : (A : ℝ) ^ 2 / 4 ≤ S u := by
        rw [hS]; simp only
        nlinarith [hl, norm_nonneg (∑ j ∈ Finset.range A, eR ((j : ℝ) * ((u : ℝ) * β)))]
      have : W u * ((A : ℝ) ^ 2 / 4) ≤ W u * S u := mul_le_mul_of_nonneg_left hsq (hW u)
      calc W u = (4 / (A : ℝ) ^ 2) * (W u * ((A : ℝ) ^ 2 / 4)) := by field_simp
        _ ≤ (4 / (A : ℝ) ^ 2) * (W u * S u) := mul_le_mul_of_nonneg_left this (by positivity)
    · exact mul_nonneg (by positivity) (mul_nonneg (hW u) (by rw [hS]; positivity))
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, mul_comm (U : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- expand the square
  have hexp : ∀ u : ℤ, ((W u * S u : ℝ) : ℂ) = ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A,
      (W u : ℂ) * eR ((u : ℝ) * ((((j : ℚ) - j') * β : ℚ) : ℝ)) := by
    intro u
    rw [Complex.ofReal_mul, hS]
    simp only
    rw [qt_normSq_sum_eR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    congr 2
    push_cast; ring
  -- the mean at each frequency
  have hfreq : ∀ j ∈ Finset.range A, ∀ j' ∈ Finset.range A,
      (∑ u ∈ Finset.Icc (1 : ℤ) U,
        (W u : ℂ) * eR ((u : ℝ) * ((((j : ℚ) - j') * β : ℚ) : ℝ))).re ≤
        U * ((if (((j : ℚ) - j') * β).den = 1 then 1 else 0 : ℝ) + ν) := by
    intro j _ j' _
    set γ : ℚ := ((j : ℚ) - j') * β with hγ
    have hγM : (γ * Mb).den = 1 := by
      have e1 : γ * Mb = ((j : ℚ) - j') * (β * Mb) := by rw [hγ]; ring
      rw [e1]
      have e2 : ((j : ℚ) - j') * (β * Mb) = ((((j : ℤ) - j') * (β * Mb).num : ℤ) : ℚ) := by
        push_cast; rw [Rat.coe_int_num_of_den_eq_one hβ]
      rw [e2]; exact Rat.den_intCast _
    have hm := hmean γ hγM
    rw [qt_sum_Icc_eq_range]
    by_cases hU : U = 0
    · subst hU; simp
    have hUc : (U : ℂ) ≠ 0 := by exact_mod_cast hU
    have hsum : ∑ n ∈ Finset.range U, (W (1 + (n : ℤ)) : ℂ) *
        eR (((1 + (n : ℤ) : ℤ) : ℝ) * (γ : ℝ)) =
        (U : ℂ) * intervalMean 1 U (fun u => (W u : ℂ) * eR ((u : ℝ) * γ)) := by
      rw [intervalMean, intervalSum, ← mul_assoc, mul_inv_cancel₀ hUc, one_mul]
    rw [hsum]
    set z := intervalMean 1 U (fun u => (W u : ℂ) * eR ((u : ℝ) * γ)) with hz
    have hre : z.re ≤ (if γ.den = 1 then 1 else 0 : ℝ) + ν := by
      have h1 : z.re - (if γ.den = 1 then (1 : ℂ) else 0).re ≤ ν := by
        rw [← Complex.sub_re]
        exact (Complex.re_le_norm _).trans hm
      have h2 : (if γ.den = 1 then (1 : ℂ) else 0).re = (if γ.den = 1 then 1 else 0 : ℝ) := by
        split_ifs <;> simp
      linarith
    have hUz : ((U : ℂ) * z).re = (U : ℝ) * z.re := by simp [Complex.mul_re]
    rw [hUz]
    exact mul_le_mul_of_nonneg_left hre (Nat.cast_nonneg _)
  calc ∑ u ∈ Finset.Icc (1 : ℤ) U, W u * S u
      = (∑ u ∈ Finset.Icc (1 : ℤ) U, ((W u * S u : ℝ) : ℂ)).re := by
        rw [Complex.re_sum]; simp
    _ = ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A, (∑ u ∈ Finset.Icc (1 : ℤ) U,
        (W u : ℂ) * eR ((u : ℝ) * ((((j : ℚ) - j') * β : ℚ) : ℝ))).re := by
        simp_rw [hexp]
        rw [Finset.sum_comm, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, Complex.re_sum]
    _ ≤ ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A,
        U * ((if (((j : ℚ) - j') * β).den = 1 then 1 else 0 : ℝ) + ν) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun j' hj' => hfreq j hj j' hj'
    _ = U * ∑ j ∈ Finset.range A, ∑ j' ∈ Finset.range A,
        ((if (((j : ℚ) - j') * β).den = 1 then 1 else 0 : ℝ) + ν) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]

end GelfondSarnak.LocalLaws
