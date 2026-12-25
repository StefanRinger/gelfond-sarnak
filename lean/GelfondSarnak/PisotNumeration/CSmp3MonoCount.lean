import GelfondSarnak.PisotNumeration.CSampCount
import GelfondSarnak.PisotNumeration.CSampReserved
import GelfondSarnak.Geometry.UpperWeyl

/-!
# Few small values of a monomial with a moderate leading coefficient

Paper, proof of Proposition `c:arithmetic-sampling`, paragraph "The root test and the
original offsets": "In Type II vary `m_g`. At frequencies through `N^{20dυ}` and differences
through `N^{1/(100s)}`, the final leading coefficient has absolute value between `N^{−.23}`
and `N^{−.16}` … Weyl differencing or a geometric sum gives means `O(N^{−100dυ})` and
discrepancy `O(N^{−10dυ})`. The forbidden arc has length `2N^{−1/2}`."

`csmp3_monomial_count`: put `κ_s = 1/(1000 s 2^s)`. For large `N`, every `a` with
`N^{−1/3} ≤ |a| ≤ N^{−1/7}`, every `c₀`, every `M ≥ N^2` and every start `B_m`:
`#{n < M : ‖a(B_m+n)^s + c₀‖ < N^{−1/2}} ≤ 10 M N^{−κ_s}`.
(Frequencies through `N^{2κ_s}`, differences through `N^{1/(100s)}`, character means
`N^{−4κ_s}`; the exponents are fixed in terms of `s` only.)
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter GelfondSarnak.Parameters

/-- The exponent `κ_s = 1/(1000 s 2^s)`. -/
def csmp3Kappa (s : ℕ) : ℝ := 1 / (1000 * s * 2 ^ s)

theorem csmp3Kappa_pos {s : ℕ} (hs : 1 ≤ s) : 0 < csmp3Kappa s := by
  unfold csmp3Kappa
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  positivity

theorem csmp3Kappa_le {s : ℕ} (hs : 1 ≤ s) : csmp3Kappa s ≤ 1 / 2000 := by
  unfold csmp3Kappa
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (2 : ℝ) ≤ 2 ^ s := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem csmp3Kappa_mul {s : ℕ} (hs : 1 ≤ s) :
    4 * csmp3Kappa s * ((2 ^ (s - 1) : ℕ) : ℝ) = 1 / (500 * (s : ℝ)) := by
  unfold csmp3Kappa
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  push_cast
  rw [h2]
  field_simp
  ring

/-- Character means of a monomial with a moderate leading coefficient (`s ≥ 1`). -/
theorem csmp3_monomial_mean {s : ℕ} (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ a c₀ : ℝ, N ^ (-(1 / 3 : ℝ)) ≤ |a| →
      |a| ≤ N ^ (-(1 / 7 : ℝ)) → ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ, ∀ k : ℤ, k ≠ 0 →
        |(k : ℝ)| ≤ N ^ (2 * csmp3Kappa s) →
        ‖intervalMean Bm M (fun n => e ((k : ℝ) * (a * (n : ℝ) ^ s + c₀)))‖ ≤
          N ^ (-(4 * csmp3Kappa s)) := by
  have hκ := csmp3Kappa_pos hs
  have hκ1 := csmp3Kappa_le hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set κ := csmp3Kappa s with hκdef
  set eb : ℝ := 1 / (100 * s) with heb
  have heb0 : 0 < eb := by positivity
  have heb1 : eb ≤ 1 / 100 := by
    rw [heb, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ev := (eventually_ge_atTop (1 : ℝ)).and <|
    (eventually_constant_le_rpow heb0 2).and <|
    (csamp_ev_mul_le (2 * (s.factorial : ℝ)) (p := 2 * κ + 1 / 100 + -(1 / 7 : ℝ)) (q := 0)
      (by linarith)).and <|
    (csamp_ev_mul_le (4 * s) (p := -eb) (q := -(1 / (500 * (s : ℝ)))) (by
      rw [heb]; apply neg_lt_neg
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)).and <|
    (csamp_ev_mul_le (4 * (6 * 2 ^ s + 1)) (p := -1) (q := -(1 / (500 * (s : ℝ)))) (by
      apply neg_lt_neg
      rw [div_lt_one (by positivity)]; nlinarith)).and
    (csamp_ev_mul_le 1 (p := 1 / 3 + -2) (q := -(4 * κ)) (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN a c₀ ha1 ha2 M hM Bm k hk hkF => ?_⟩
  obtain ⟨hN1, eB, e1, e2, e3, e4⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN0 : 0 < N := by linarith
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : 0 < M := by exact_mod_cast hM0
  have hgap : 0 < N ^ (-(1 / 3 : ℝ)) := by positivity
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  -- `1/(2 M gap) ≤ N^{1/3 - 2}`
  have hlin : 1 / (2 * M * N ^ (-(1 / 3 : ℝ))) ≤ N ^ (1 / 3 + -2 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = N ^ (1 / 3 + -2 : ℝ) * N ^ (2 : ℝ) * N ^ (-(1 / 3 : ℝ)) := by
          rw [hNa, hNa]; norm_num
      _ ≤ N ^ (1 / 3 + -2 : ℝ) * M * N ^ (-(1 / 3 : ℝ)) := by gcongr
      _ ≤ _ := by
          have h0 : 0 ≤ N ^ (1 / 3 + -2 : ℝ) * M * N ^ (-(1 / 3 : ℝ)) := by positivity
          linarith
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · -- degree one: geometric sum
    have hs1' : s = 1 := by omega
    subst hs1'
    have hfun : (fun n : ℤ => e ((k : ℝ) * (a * (n : ℝ) ^ 1 + c₀))) =
        fun n : ℤ => e (((k : ℝ) * a) * n + (k : ℝ) * c₀) := by
      funext n; congr 1; ring
    rw [hfun]
    have hka : |(k : ℝ) * a| ≤ 1 / 2 := by
      rw [abs_mul]
      have h := mul_le_mul hkF ha2 (abs_nonneg _) (by positivity)
      rw [hNa] at h
      have h2 : N ^ (2 * κ + -(1 / 7 : ℝ)) ≤ N ^ (2 * κ + 1 / 100 + -(1 / 7 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hfac : (1 : ℝ) ≤ (Nat.factorial 1 : ℝ) := by norm_num
      rw [Real.rpow_zero] at e1
      have h3 : 0 ≤ N ^ (2 * κ + 1 / 100 + -(1 / 7 : ℝ)) := by positivity
      nlinarith
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have hcirc : N ^ (-(1 / 3 : ℝ)) ≤ circleNorm ((k : ℝ) * a) := by
      rw [GelfondSarnak.TestGeometry.circleNorm_eq_abs_of_abs_le_half hka, abs_mul]
      nlinarith [abs_nonneg a]
    refine (norm_intervalMean_linear_le_of_lower hM0' Bm _ _ _ hgap hcirc).trans ?_
    refine hlin.trans ?_
    linarith
  · -- degree at least two: Weyl
    set B : ℕ := ⌊N ^ eb⌋₊ with hB
    have hBlo : N ^ eb / 2 ≤ (B : ℝ) := half_le_floor eB
    have hBhi : (B : ℝ) ≤ N ^ eb := Nat.floor_le (by positivity)
    have hB0 : 0 < B := by
      have : (1 : ℝ) ≤ B := by linarith
      exact_mod_cast this
    have hBpow : (B : ℝ) ^ (s - 1) ≤ N ^ (1 / 100 : ℝ) := by
      calc (B : ℝ) ^ (s - 1) ≤ (N ^ eb) ^ (s - 1) := pow_le_pow_left₀ (by positivity) hBhi _
        _ = N ^ (eb * ((s - 1 : ℕ) : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        _ ≤ N ^ (1 / 100 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
          have : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le _ _
          rw [heb, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    refine GelfondSarnak.TestGeometry.interval_monomial_weyl_le hs2 hB0 hM0' Bm c₀ hgap
      (by positivity) ha1 ha2 ?_ ?_ hk hkF
    · -- budget
      have h := mul_le_mul (mul_le_mul_of_nonneg_left (le_refl (N ^ (2 * κ)))
        (Nat.cast_nonneg s.factorial)) hBpow (by positivity) (by positivity)
      have h2 : (s.factorial : ℝ) * N ^ (2 * κ) * (B : ℝ) ^ (s - 1) * N ^ (-(1 / 7 : ℝ)) ≤
          (s.factorial : ℝ) * N ^ (2 * κ + 1 / 100 + -(1 / 7 : ℝ)) := by
        rw [← hNa, ← hNa]
        have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ N ^ (-(1 / 7 : ℝ)))
        linarith
      rw [Real.rpow_zero] at e1
      linarith
    · -- error
      have hE : (N ^ (-(4 * κ))) ^ (2 ^ (s - 1)) = N ^ (-(1 / (500 * (s : ℝ)))) := by
        rw [← Real.rpow_natCast (N ^ (-(4 * κ))) (2 ^ (s - 1)), ← Real.rpow_mul hN0.le, neg_mul,
          csmp3Kappa_mul hs]
      rw [hE]
      have t1 : ((s - 1 : ℕ) : ℝ) / B ≤ 2 * s * N ^ (-eb) := by
        rw [div_le_iff₀ (by positivity)]
        have : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le _ _
        calc ((s - 1 : ℕ) : ℝ) ≤ s := this
          _ = 2 * s * N ^ (-eb) * (N ^ eb / 2) := by
              rw [Real.rpow_neg hN0.le]; field_simp
          _ ≤ _ := by gcongr
      have t2 : vdError (s - 1) B M ≤ 6 * 2 ^ s * N ^ (-1 : ℝ) := by
        unfold vdError
        rw [div_le_iff₀ hM0]
        have h2 : (2 : ℝ) ^ (s - 1) - 1 ≤ 2 ^ s := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le s 1); linarith
        have h3 : (B : ℝ) ≤ N := hBhi.trans (by
          calc N ^ eb ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
            _ = N := Real.rpow_one N)
        have h4 : N * N ≤ (M : ℝ) := by
          calc N * N = N ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
            _ ≤ M := hM
        have h5 : 0 ≤ (2 : ℝ) ^ (s - 1) - 1 := by
          have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := s - 1); linarith
        rw [Real.rpow_neg_one]
        calc 6 * ((2 : ℝ) ^ (s - 1) - 1) * B ≤ 6 * 2 ^ s * N := by gcongr
          _ = 6 * 2 ^ s * N⁻¹ * (N * N) := by field_simp
          _ ≤ _ := by gcongr
      have t3 : 1 / (2 * M * N ^ (-(1 / 3 : ℝ))) ≤ N ^ (-1 : ℝ) :=
        hlin.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      have hsum : 2 * (s : ℝ) * N ^ (-eb) + (6 * 2 ^ s * N ^ (-1 : ℝ) + N ^ (-1 : ℝ)) ≤
          N ^ (-(1 / (500 * (s : ℝ)))) := by
        have : 2 * (s : ℝ) * N ^ (-eb) ≤ N ^ (-(1 / (500 * (s : ℝ)))) / 2 := by
          have := e2; rw [show (4 : ℝ) * s = 2 * (2 * s) by ring] at this; linarith
        have : 6 * (2 : ℝ) ^ s * N ^ (-1 : ℝ) + N ^ (-1 : ℝ) ≤ N ^ (-(1 / (500 * (s : ℝ)))) / 2 := by
          have := e3
          have hP : 0 ≤ (2 : ℝ) ^ s * N ^ (-1 : ℝ) := by positivity
          have hQ : 0 ≤ N ^ (-1 : ℝ) := by positivity
          have hX : 0 ≤ N ^ (-(1 / (500 * (s : ℝ)))) := by positivity
          linarith
        linarith
      linarith

/-- Paper: c:arithmetic-sampling (root test, Type II, one test). Few small values of a
monomial with a moderate leading coefficient. -/
theorem csmp3_monomial_count {s : ℕ} (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ a c₀ : ℝ, N ^ (-(1 / 3 : ℝ)) ≤ |a| →
      |a| ≤ N ^ (-(1 / 7 : ℝ)) → ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ,
        (((Finset.range M).filter (fun n : ℕ =>
          circleNorm (a * ((Bm + n : ℤ) : ℝ) ^ s + c₀) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
          10 * M * N ^ (-csmp3Kappa s) := by
  obtain ⟨N₁, hN₁1, hmean⟩ := csmp3_monomial_mean hs
  have hκ := csmp3Kappa_pos hs
  have hκ1 := csmp3Kappa_le hs
  set κ := csmp3Kappa s with hκdef
  have ev := (eventually_ge_atTop N₁).and <|
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 2 * κ) 2).and
    (eventually_constant_le_rpow hκ 4)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN a c₀ ha1 ha2 M hM Bm => ?_⟩
  obtain ⟨hNN₁, eH, eK⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : 0 < N := by linarith
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : 0 < M := by exact_mod_cast hM0
  set Hn : ℕ := ⌊N ^ (2 * κ)⌋₊ with hHn
  have hHlo : N ^ (2 * κ) / 2 ≤ (Hn : ℝ) := half_le_floor eH
  have hHhi : (Hn : ℝ) ≤ N ^ (2 * κ) := Nat.floor_le (by positivity)
  have hH1 : 1 ≤ Hn := by
    have : (1 : ℝ) ≤ Hn := by linarith
    exact_mod_cast this
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  set ρt : ℝ := 2 * N ^ (-κ) with hρt
  have hρ0 : 0 < ρt := by positivity
  have hρ2 : ρt ≤ 1 / 2 := by
    have h8 : N ^ (-κ) * N ^ κ = 1 := by rw [hNa]; simp
    have h7 : 0 < N ^ (-κ) := by positivity
    nlinarith
  have hmode : ∀ k : ℤ, k ≠ 0 → |k| ≤ Hn →
      ‖intervalMean Bm M (fun n => e ((k : ℝ) * (a * (n : ℝ) ^ s + c₀)))‖ ≤
        N ^ (-(4 * κ)) := by
    intro k hk hkH
    refine hmean N hNN₁ a c₀ ha1 ha2 M hM Bm k hk ?_
    have : |(k : ℝ)| ≤ Hn := by rw [← Int.cast_abs]; exact_mod_cast hkH
    linarith
  have hc := csamp_count_small hM0' Bm (fun n => a * (n : ℝ) ^ s + c₀) hρ0 hρ2 Hn hH1
    (by positivity) hmode
  have hsub : ((Finset.range M).filter (fun n : ℕ =>
      circleNorm (a * ((Bm + n : ℤ) : ℝ) ^ s + c₀) < N ^ (-(1 / 2 : ℝ)))) ⊆
      (Finset.range M).filter (fun n : ℕ =>
        circleNorm ((fun n : ℤ => a * (n : ℝ) ^ s + c₀) (Bm + n)) < ρt / 2) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, lt_of_lt_of_le hn.2 ?_⟩
    rw [hρt, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hc.trans ?_)
  have h1 : 2 / (ρt * Hn) ≤ 2 * N ^ (-κ) := by
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) = 2 * N ^ (-κ) * (2 * N ^ (-κ) * (N ^ (2 * κ) / 2)) := by
          rw [show 2 * N ^ (-κ) * (2 * N ^ (-κ) * (N ^ (2 * κ) / 2)) =
            2 * (N ^ (-κ) * N ^ (-κ) * N ^ (2 * κ)) by ring, hNa, hNa]
          ring_nf; simp
      _ ≤ 2 * N ^ (-κ) * (ρt * Hn) := by gcongr
  have h2 : N ^ (-(4 * κ)) ≤ N ^ (-κ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have : (2 : ℝ) * M * (ρt + N ^ (-(4 * κ)) + 2 / (ρt * Hn)) ≤
      2 * M * (2 * N ^ (-κ) + N ^ (-κ) + 2 * N ^ (-κ)) := by gcongr
  linarith

end GelfondSarnak.PisotNumeration
