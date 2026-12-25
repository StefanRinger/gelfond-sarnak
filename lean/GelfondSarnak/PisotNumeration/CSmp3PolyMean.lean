import GelfondSarnak.PisotNumeration.CSmp3MonoCount

/-!
# Weyl means of a polynomial from separated leading multiples

Paper, proof of Proposition `c:arithmetic-sampling`, the original offsets: "Differencing in
`y` through `N^{υ/(2s)}` uses combined multipliers at most `N^υ` and gives character means
`O(N^{−υ/(2s2^{s−2})}) = O(Q^{−10})` on the whole `[Y, 2Y)`. For `s = 2` this is a geometric
sum."

`csmp3_poly_mean`: let `P` have degree at most `s' ≥ 1`, let `0 < b ≤ 1/100`, and suppose every
combined multiple `q P_{s'}` with `1 ≤ q ≤ s'! N^{b(s'−1)}` has distance at least `N^{−1/2}`
from the integers. Then on every interval of length `L ≥ N²` the mean of `e(P)` is at most
`N^{−b/2^{s'}}` (differences through `N^b`).
`csmp3_sep_of_abs`: the separation hypothesis holds when `N^{−1/2} ≤ |P_{s'}|` and
`s'! N^{b(s'−1)} |P_{s'}| ≤ 1/2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter GelfondSarnak.Parameters Polynomial

/-- Separation from absolute values. -/
theorem csmp3_sep_of_abs {s' : ℕ} {N b a : ℝ} (hlo : N ^ (-(1 / 2 : ℝ)) ≤ |a|)
    (hup : (s'.factorial : ℝ) * N ^ (b * ((s' - 1 : ℕ) : ℝ)) * |a| ≤ 1 / 2) :
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ s'.factorial * N ^ (b * ((s' - 1 : ℕ) : ℝ)) →
      N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (q * a) := by
  intro q hq1 hq
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have habs : |(q : ℝ) * a| ≤ 1 / 2 := by
    rw [abs_mul, Nat.abs_cast]
    nlinarith [abs_nonneg a]
  rw [GelfondSarnak.TestGeometry.circleNorm_eq_abs_of_abs_le_half habs, abs_mul, Nat.abs_cast]
  nlinarith [abs_nonneg a]

/-- Paper: c:arithmetic-sampling (original offsets). Weyl means from separated multiples. -/
theorem csmp3_poly_mean {s' : ℕ} (hs : 1 ≤ s') {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 100) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ P : ℝ[X], P.natDegree ≤ s' →
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ s'.factorial * N ^ (b * ((s' - 1 : ℕ) : ℝ)) →
        N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (q * P.coeff s')) →
      ∀ L : ℕ, N ^ (2 : ℝ) ≤ L → ∀ A : ℤ,
        ‖intervalMean A L (fun n => e (P.eval (n : ℝ)))‖ ≤ N ^ (-(b / 2 ^ s')) := by
  have hs1 : (1 : ℝ) ≤ s' := by exact_mod_cast hs
  have ev := (eventually_ge_atTop (1 : ℝ)).and <|
    (eventually_constant_le_rpow hb 2).and <|
    (csamp_ev_mul_le (4 * s') (p := -b) (q := -(b / 2)) (by linarith)).and <|
    (csamp_ev_mul_le (4 * (6 * 2 ^ s' + 1)) (p := -1) (q := -(b / 2)) (by linarith)).and
    (csamp_ev_mul_le 1 (p := 1 / 2 + -2) (q := -(b / 2 ^ s')) (by
      have : b / 2 ^ s' ≤ b := div_le_self hb.le (one_le_pow₀ (by norm_num))
      linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN P hP hsep L hL A => ?_⟩
  obtain ⟨hN1, eB, e2, e3, e4⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN0 : 0 < N := by linarith
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hL0' : 0 < L := by exact_mod_cast hL0
  have hgap : 0 < N ^ (-(1 / 2 : ℝ)) := by positivity
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  have hlin : 1 / (2 * L * N ^ (-(1 / 2 : ℝ))) ≤ N ^ (1 / 2 + -2 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = N ^ (1 / 2 + -2 : ℝ) * N ^ (2 : ℝ) * N ^ (-(1 / 2 : ℝ)) := by
          rw [hNa, hNa]; norm_num
      _ ≤ N ^ (1 / 2 + -2 : ℝ) * L * N ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ _ := by
          have h0 : 0 ≤ N ^ (1 / 2 + -2 : ℝ) * L * N ^ (-(1 / 2 : ℝ)) := by positivity
          linarith
  rcases Nat.lt_or_ge s' 2 with hs2 | hs2
  · have hs1' : s' = 1 := by omega
    subst hs1'
    have hfun : (fun n : ℤ => e (P.eval (n : ℝ))) = fun n : ℤ => e (P.coeff 1 * n + P.coeff 0) := by
      funext n
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hP]
      simp
    rw [hfun]
    have h1 := hsep 1 le_rfl (by simp)
    rw [Nat.cast_one, one_mul] at h1
    refine (norm_intervalMean_linear_le_of_lower hL0' A _ _ _ hgap h1).trans (hlin.trans ?_)
    linarith
  · set B : ℕ := ⌊N ^ b⌋₊ with hB
    have hBlo : N ^ b / 2 ≤ (B : ℝ) := half_le_floor eB
    have hBhi : (B : ℝ) ≤ N ^ b := Nat.floor_le (by positivity)
    have hB0 : 0 < B := by
      have : (1 : ℝ) ≤ B := by linarith
      exact_mod_cast this
    have hsep' : ∀ h : Fin (s' - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
        N ^ (-(1 / 2 : ℝ)) ≤ circleNorm ((s'.factorial : ℝ) * P.coeff s' * ∏ i, (h i : ℝ)) := by
      intro h hh
      have hq := hsep (s'.factorial * ∏ i, h i)
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
          (Finset.prod_ne_zero_iff.mpr fun i _ => by have := (hh i).1; omega))) (by
          push_cast
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc (∏ i, (h i : ℝ)) ≤ ∏ _i : Fin (s' - 1), (N ^ b) :=
                Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
                  (fun i _ => (Nat.cast_le.mpr (hh i).2).trans hBhi)
            _ = N ^ (b * ((s' - 1 : ℕ) : ℝ)) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  ← Real.rpow_natCast, ← Real.rpow_mul hN0.le])
      push_cast at hq
      convert hq using 2
      ring
    have hw := interval_weyl hs2 hB0 hL0' P hP A _ hgap hsep'
    have hE : (N ^ (-(b / 2 ^ s'))) ^ (2 ^ (s' - 1)) = N ^ (-(b / 2)) := by
      rw [← Real.rpow_natCast (N ^ (-(b / 2 ^ s'))) (2 ^ (s' - 1)), ← Real.rpow_mul hN0.le]
      congr 1
      have h2 : (2 : ℝ) ^ s' = 2 * 2 ^ (s' - 1) := by
        rw [← pow_succ']; congr 1; omega
      push_cast
      rw [h2]
      field_simp
    have t1 : ((s' - 1 : ℕ) : ℝ) / B ≤ 2 * s' * N ^ (-b) := by
      rw [div_le_iff₀ (by positivity)]
      have : ((s' - 1 : ℕ) : ℝ) ≤ s' := by exact_mod_cast Nat.sub_le _ _
      calc ((s' - 1 : ℕ) : ℝ) ≤ s' := this
        _ = 2 * s' * N ^ (-b) * (N ^ b / 2) := by
            rw [Real.rpow_neg hN0.le]; field_simp
        _ ≤ _ := by gcongr
    have t2 : vdError (s' - 1) B L ≤ 6 * 2 ^ s' * N ^ (-1 : ℝ) := by
      unfold vdError
      rw [div_le_iff₀ hL0]
      have h2 : (2 : ℝ) ^ (s' - 1) - 1 ≤ 2 ^ s' := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le s' 1); linarith
      have h3 : (B : ℝ) ≤ N := hBhi.trans (by
        calc N ^ b ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ = N := Real.rpow_one N)
      have h4 : N * N ≤ (L : ℝ) := by
        calc N * N = N ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
          _ ≤ L := hL
      have h5 : 0 ≤ (2 : ℝ) ^ (s' - 1) - 1 := by
        have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := s' - 1); linarith
      rw [Real.rpow_neg_one]
      calc 6 * ((2 : ℝ) ^ (s' - 1) - 1) * B ≤ 6 * 2 ^ s' * N := by gcongr
        _ = 6 * 2 ^ s' * N⁻¹ * (N * N) := by field_simp
        _ ≤ _ := by gcongr
    have t3 : 1 / (2 * L * N ^ (-(1 / 2 : ℝ))) ≤ N ^ (-1 : ℝ) :=
      hlin.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    have hsum : 2 * (s' : ℝ) * N ^ (-b) + (6 * 2 ^ s' * N ^ (-1 : ℝ) + N ^ (-1 : ℝ)) ≤
        N ^ (-(b / 2)) := by
      have : 2 * (s' : ℝ) * N ^ (-b) ≤ N ^ (-(b / 2)) / 2 := by
        have := e2; rw [show (4 : ℝ) * s' = 2 * (2 * s') by ring] at this; linarith
      have : 6 * (2 : ℝ) ^ s' * N ^ (-1 : ℝ) + N ^ (-1 : ℝ) ≤ N ^ (-(b / 2)) / 2 := by
        have := e3
        have hP : 0 ≤ (2 : ℝ) ^ s' * N ^ (-1 : ℝ) := by positivity
        have hQ : 0 ≤ N ^ (-1 : ℝ) := by positivity
        have hX : 0 ≤ N ^ (-(b / 2)) := by positivity
        linarith
      linarith
    have hpow : ‖intervalMean A L (fun n => e (P.eval (n : ℝ)))‖ ^ (2 ^ (s' - 1)) ≤
        (N ^ (-(b / 2 ^ s'))) ^ (2 ^ (s' - 1)) := by
      rw [hE]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by positivity)).mp hpow

end GelfondSarnak.PisotNumeration
