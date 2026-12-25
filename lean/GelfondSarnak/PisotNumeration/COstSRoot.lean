import GelfondSarnak.PisotNumeration.COstSAffine
import GelfondSarnak.PisotNumeration.CSmp3PolyMean
import GelfondSarnak.PisotNumeration.CSmp3MonoCount
import GelfondSarnak.PisotNumeration.COstLCell
import GelfondSarnak.PisotNumeration.COstBlock

/-!
# Ostrowski sampling: Diophantine Weyl counts and test 1 (the root test)

Paper, proof of Proposition `c:ostrowski-sampling`: "For the root test, the upper term is
`A_0m_i^s(k·b_h)` and the target term is `A_0m_g^s lα`. In Type I these have respectively
modulus `O(N^{−.94})` and distance `≫ N^{−.06}` from the integers, so the target cannot be
cancelled. In Type II vary `m_g`. At frequencies through `N^{20υ}` and differences through
`N^{1/(100s)}`, the nonzero multiplier of the leading coefficient has size at most `N^{.02}`. Its
`A_0lα` part has distance `≫ N^{−.07}`, while the possible upper perturbation for `i = g` has
size `O(N^{−.93})`. Weyl differencing gives means `O(N^{−100υ})` and discrepancy
`O(N^{−10υ})`. There are `O(N^{3υ})` root tests …, so their exclusion costs `O(N^{−7υ})`."

* `costs_alpha_circ`: `‖nα/B‖ ≥ 1/(4(A+1)B|n|)` (c:ostrowski-detection);
* `costs_dioph_mean`, `costs_dioph_count`: for a coefficient `a` whose multiples `na`,
  `0 < |n| ≤ N^{1/5}`, have distance `≥ N^{−1/2}` from `ℤ`, Weyl means of `e(k(a m^s + c₀))`
  through `N^{2κ}` are `≤ N^{−κ}`, and at most `10 M N^{−κ}` of `m ∈ [B_m, B_m + M)` have
  `‖a m^s + c₀‖ < N^{−1/2}`, `κ = 1/(100 s 2^s)` (`costsKappa`);
* `costs_q_ge`: `q_{h_r} ≥ N` for `r ≥ H`; `costs_bdot_le`: `|k·b_{h_r}| ≤ 2N^υ/N`;
* `costs_root_typeI`: the root test in Type I; `costs_root_typeII`: at most
  `540 m N^{3υ−κ} M²` multiplier pairs fail the root test in Type II.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration GelfondSarnak.Parameters Filter

variable {a : ℕ → ℕ} {A : ℕ}

/-- `‖x‖ ≤ |x|`. -/
theorem costs_circleNorm_le_abs (x : ℝ) : circleNorm x ≤ |x| := by
  rw [circleNorm_eq_abs_sub_round]
  have := round_le x 0
  simpa using this

/-- `‖x + y‖ ≥ ‖x‖ − |y|`. -/
theorem costs_circleNorm_sub_abs (x y : ℝ) : circleNorm x - |y| ≤ circleNorm (x + y) := by
  have h1 : circleNorm x ≤ circleNorm (x + y) + circleNorm (-y) := by
    have := circleNorm_add_le (x + y) (-y)
    rwa [add_neg_cancel_right] at this
  rw [circleNorm_neg] at h1
  linarith [costs_circleNorm_le_abs y]

/-- Paper: c:ostrowski-detection. `‖n α / B‖ ≥ 1/(4(A+1) B |n|)` for `n ≠ 0`, `B ≥ 1`. -/
theorem costs_alpha_circ (hb : Bounded a A) {B : ℕ} (hB : B ≠ 0) (n : ℤ) (hn : n ≠ 0) :
    1 / (4 * ((A : ℝ) + 1) * B * |(n : ℝ)|) ≤ circleNorm ((n : ℝ) * alpha a / B) := by
  rw [circleNorm_eq_abs_sub_round]
  set r := round ((n : ℝ) * alpha a / B)
  have hd := cost_dioph hb n hn (r * B)
  have hB0 : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hn0 : (0 : ℝ) < |(n : ℝ)| := by rw [abs_pos]; exact_mod_cast hn
  have heq : (n : ℝ) * alpha a / B - r = ((n : ℝ) * alpha a - ((r * B : ℤ) : ℝ)) / B := by
    push_cast; field_simp
  rw [heq, abs_div, abs_of_pos hB0]
  rw [div_le_div_iff₀ (by positivity) hB0]
  rw [div_le_iff₀ (by positivity)] at hd
  nlinarith

/-! ### Weyl counts with a Diophantine leading coefficient -/

/-- `κ = 1/(100 s 2^s)`. -/
def costsKappa (s : ℕ) : ℝ := 1 / (100 * s * 2 ^ s)

theorem costsKappa_pos {s : ℕ} (hs : 1 ≤ s) : 0 < costsKappa s := by
  unfold costsKappa
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  positivity

theorem costsKappa_le {s : ℕ} (hs : 1 ≤ s) : costsKappa s ≤ 1 / 200 := by
  unfold costsKappa
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (2 : ℝ) ≤ 2 ^ s := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Paper: c:ostrowski-sampling. Weyl means with a Diophantine leading coefficient. -/
theorem costs_dioph_mean {s : ℕ} (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ a₀ c₀ : ℝ,
      (∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ N ^ (1 / 5 : ℝ) → N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (n * a₀)) →
      ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ, ∀ k : ℤ, k ≠ 0 →
        |(k : ℝ)| ≤ N ^ (2 * costsKappa s) →
        ‖intervalMean Bm M (fun n => GelfondSarnak.e ((k : ℝ) * (a₀ * (n : ℝ) ^ s + c₀)))‖ ≤
          N ^ (-costsKappa s) := by
  set b : ℝ := 1 / (100 * s) with hbdef
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 100 := by
    rw [hbdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨N₁, hN₁1, hmean⟩ := csmp3_poly_mean hs hb0 hb1
  have hκ1 := costsKappa_le hs
  have hκ0 := costsKappa_pos hs
  have hbs : b * ((s - 1 : ℕ) : ℝ) ≤ 1 / 100 := by
    have : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
    calc b * ((s - 1 : ℕ) : ℝ) ≤ b * s := mul_le_mul_of_nonneg_left this hb0.le
      _ = 1 / 100 := by rw [hbdef]; field_simp
  have ev := (eventually_ge_atTop N₁).and (csamp_ev_mul_le (s.factorial : ℝ)
    (p := 1 / 50) (q := 1 / 5) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN a₀ c₀ hdio M hM Bm k hk hkN => ?_⟩
  obtain ⟨hNN₁, hfac⟩ := hN₀ N (le_of_max_le_left hN)
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hN0 : 0 < N := by linarith
  set Pk : Polynomial ℝ := Polynomial.C ((k : ℝ) * a₀) * Polynomial.X ^ s +
    Polynomial.C ((k : ℝ) * c₀) with hPk
  have hdeg : Pk.natDegree ≤ s := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_C _).le.trans (Nat.zero_le _)))
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _)
  have hcoef : Pk.coeff s = (k : ℝ) * a₀ := by
    rw [hPk, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
      Polynomial.coeff_C, if_neg (by omega), add_zero]
  have hsep : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ s.factorial * N ^ (b * ((s - 1 : ℕ) : ℝ)) →
      N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (q * Pk.coeff s) := by
    intro q hq hqN
    rw [hcoef]
    have hne : ((q : ℤ) * k) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) hk
    have hsz : |(((q : ℤ) * k : ℤ) : ℝ)| ≤ N ^ (1 / 5 : ℝ) := by
      push_cast
      rw [abs_mul, Nat.abs_cast]
      have h1 : N ^ (b * ((s - 1 : ℕ) : ℝ)) ≤ N ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hbs
      have h2 : N ^ (2 * costsKappa s) ≤ N ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h3 : N ^ (1 / 100 : ℝ) * N ^ (1 / 100 : ℝ) = N ^ (1 / 50 : ℝ) := by
        rw [← Real.rpow_add hN0]; norm_num
      calc (q : ℝ) * |(k : ℝ)| ≤ (s.factorial * N ^ (1 / 100 : ℝ)) * N ^ (1 / 100 : ℝ) :=
            mul_le_mul (hqN.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
              (hkN.trans h2) (abs_nonneg _) (by positivity)
        _ = s.factorial * N ^ (1 / 50 : ℝ) := by rw [mul_assoc, h3]
        _ ≤ N ^ (1 / 5 : ℝ) := hfac
    have := hdio _ hne hsz
    push_cast at this
    rwa [mul_assoc] at this
  have hm := hmean N hNN₁ Pk hdeg hsep M hM Bm
  have hexp : b / 2 ^ s = costsKappa s := by
    rw [hbdef, costsKappa]; field_simp
  rw [hexp] at hm
  refine le_trans (le_of_eq ?_) hm
  congr 2
  funext n
  congr 1
  rw [hPk]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- Paper: c:ostrowski-sampling. Few small values of `a₀ m^s + c₀` for a Diophantine `a₀`. -/
theorem costs_dioph_count {s : ℕ} (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ a₀ c₀ : ℝ,
      (∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ N ^ (1 / 5 : ℝ) → N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (n * a₀)) →
      ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ,
        (((Finset.range M).filter (fun n : ℕ =>
          circleNorm (a₀ * ((Bm + n : ℤ) : ℝ) ^ s + c₀) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
          10 * M * N ^ (-costsKappa s) := by
  obtain ⟨N₁, hN₁1, hmean⟩ := costs_dioph_mean hs
  have hκ := costsKappa_pos hs
  have hκ1 := costsKappa_le hs
  set κ := costsKappa s with hκdef
  have ev := (eventually_ge_atTop N₁).and <|
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 2 * κ) 2).and
    (eventually_constant_le_rpow hκ 4)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN a₀ c₀ hdio M hM Bm => ?_⟩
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
      ‖intervalMean Bm M (fun n => GelfondSarnak.e ((k : ℝ) * (a₀ * (n : ℝ) ^ s + c₀)))‖ ≤
        N ^ (-κ) := by
    intro k hk hkH
    refine hmean N hNN₁ a₀ c₀ hdio M hM Bm k hk ?_
    have : |(k : ℝ)| ≤ Hn := by rw [← Int.cast_abs]; exact_mod_cast hkH
    linarith
  have hc := csamp_count_small hM0' Bm (fun n => a₀ * (n : ℝ) ^ s + c₀) hρ0 hρ2 Hn hH1
    (by positivity) hmode
  have hsub : ((Finset.range M).filter (fun n : ℕ =>
      circleNorm (a₀ * ((Bm + n : ℤ) : ℝ) ^ s + c₀) < N ^ (-(1 / 2 : ℝ)))) ⊆
      (Finset.range M).filter (fun n : ℕ =>
        circleNorm ((fun n : ℤ => a₀ * (n : ℝ) ^ s + c₀) (Bm + n)) < ρt / 2) := by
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
  have : (2 : ℝ) * M * (ρt + N ^ (-κ) + 2 / (ρt * Hn)) ≤
      2 * M * (2 * N ^ (-κ) + N ^ (-κ) + 2 * N ^ (-κ)) := by gcongr
  linarith

/-! ### The upper coordinates are small -/

/-- `Q^H ≥ N` for `Q = N^ε`, `H = ⌈1/ε⌉`. -/
theorem costs_QH_ge {ε N : ℝ} (hε : 0 < ε) (hN1 : 1 ≤ N) : N ≤ costlQ ε N ^ costlH ε := by
  unfold costlQ costlH
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  conv_lhs => rw [← Real.rpow_one N]
  refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
  have h := Nat.le_ceil (1 / ε)
  rw [div_le_iff₀ hε] at h
  linarith

/-- `q_{h_r} ≥ N` for `r ≥ H`. -/
theorem costs_q_ge (hb : Bounded a A) {ε N : ℝ} (hε : 0 < ε) (hN1 : 1 ≤ N)
    (hQ : 1 < costlQ ε N) {r : ℕ} (hr : costlH ε ≤ r) : N ≤ q a (costlh a ε N r) := by
  have hr1 : 1 ≤ r := by
    have : 1 ≤ costlH ε := by unfold costlH; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hQr : 1 < costlQ ε N ^ r := one_lt_pow₀ hQ (by omega)
  have h1 := (costl_first_bounds hb hQr).2.1
  have h2 : costlQ ε N ^ costlH ε ≤ costlQ ε N ^ r := pow_le_pow_right₀ hQ.le hr
  exact (costs_QH_ge hε hN1).trans (h2.trans h1)

/-- `|k · b_h| ≤ 2 N^υ / q_h` for `|k_m| ≤ N^υ`. -/
theorem costs_bdot_le (hb : Bounded a A) (h : ℕ) {N υ : ℝ} (k : Fin 2 → ℤ)
    (hk : ∀ m, |(k m : ℝ)| ≤ N ^ υ) :
    |cupRow k (bvec a h)| ≤ 2 * N ^ υ / q a h := by
  have hbv := cost_norm_bvec_le hb h
  have hcomp : ∀ m, |bvec a h m| ≤ 1 / q a h := fun m =>
    (norm_le_pi_norm (bvec a h) m).trans hbv
  unfold cupRow
  rw [Fin.sum_univ_two]
  have hq : (0 : ℝ) < q a h := cost_q_pos_real hb h
  calc |(k 0 : ℝ) * bvec a h 0 + (k 1 : ℝ) * bvec a h 1|
      ≤ |(k 0 : ℝ)| * |bvec a h 0| + |(k 1 : ℝ)| * |bvec a h 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ N ^ υ * (1 / q a h) + N ^ υ * (1 / q a h) :=
        add_le_add (mul_le_mul (hk 0) (hcomp 0) (abs_nonneg _) ((abs_nonneg _).trans (hk 0)))
          (mul_le_mul (hk 1) (hcomp 1) (abs_nonneg _) ((abs_nonneg _).trans (hk 1)))
    _ = 2 * N ^ υ / q a h := by ring

/-! ### The perturbed Diophantine bound and the Type I root test -/

/-- Paper: c:ostrowski-sampling. For `0 < |n| ≤ N^{1/5}`, `0 < |ℓ| ≤ N^{1/10}`, a nonzero
integer `c` with `|c| ≤ C_a` and a perturbation `|x| ≤ 2N^{1/10}/N`,
`‖n (c/B)(x + ℓα)‖ ≥ N^{−1/2}` once `8(A+1) B C_a N^{3/10} ≤ N^{1/2}`. -/
theorem costs_pert_circ (hb : Bounded a A) {B : ℕ} (hB : B ≠ 0) (c : ℤ) (hc : c ≠ 0)
    {Ca N : ℝ} (hN1 : 1 ≤ N) (hcC : |(c : ℝ)| ≤ Ca) (ℓ : ℤ) (hℓ : ℓ ≠ 0)
    (hℓN : |(ℓ : ℝ)| ≤ N ^ (1 / 10 : ℝ)) (x : ℝ) (hx : |x| ≤ 2 * N ^ (1 / 10 : ℝ) / N)
    (hNC : 8 * ((A : ℝ) + 1) * B * Ca * N ^ (3 / 10 : ℝ) ≤ N ^ (1 / 2 : ℝ)) (n : ℤ) (hn : n ≠ 0)
    (hnN : |(n : ℝ)| ≤ N ^ (1 / 5 : ℝ)) :
    N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (n * ((c / B) * (x + ℓ * alpha a))) := by
  have hN0 : 0 < N := by linarith
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hB
  have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have : (0 : ℝ) ≤ A := Nat.cast_nonneg _; linarith
  have hCa : 0 ≤ Ca := (abs_nonneg _).trans hcC
  have hm : n * c * ℓ ≠ 0 := mul_ne_zero (mul_ne_zero hn hc) hℓ
  have hd := costs_alpha_circ hb hB _ hm
  have hsplit : (n : ℝ) * ((c / B) * (x + ℓ * alpha a)) =
      ((n * c * ℓ : ℤ) : ℝ) * alpha a / B + (n : ℝ) * c * x / B := by
    push_cast; ring
  rw [hsplit]
  refine le_trans ?_ (costs_circleNorm_sub_abs _ _)
  have h310 : N ^ (1 / 5 : ℝ) * N ^ (1 / 10 : ℝ) = N ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hhalf : N ^ (1 / 2 : ℝ) * N ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hN0]; norm_num
  have hhalf2 : N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) = N := by
    rw [← Real.rpow_add hN0]; norm_num
  have hsz : |((n * c * ℓ : ℤ) : ℝ)| ≤ Ca * N ^ (3 / 10 : ℝ) := by
    push_cast
    rw [abs_mul, abs_mul, ← h310]
    calc |(n : ℝ)| * |(c : ℝ)| * |(ℓ : ℝ)| ≤ N ^ (1 / 5 : ℝ) * Ca * N ^ (1 / 10 : ℝ) :=
          mul_le_mul (mul_le_mul hnN hcC (abs_nonneg _) (by positivity)) hℓN (abs_nonneg _)
            (by positivity)
      _ = Ca * (N ^ (1 / 5 : ℝ) * N ^ (1 / 10 : ℝ)) := by ring
  have hpos : 0 < |((n * c * ℓ : ℤ) : ℝ)| := by rw [abs_pos]; exact_mod_cast hm
  -- the main term is at least `2 N^{-1/2}`
  have hmain : 2 * N ^ (-(1 / 2) : ℝ) ≤
      1 / (4 * ((A : ℝ) + 1) * B * |((n * c * ℓ : ℤ) : ℝ)|) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 4 * ((A : ℝ) + 1) * B * |((n * c * ℓ : ℤ) : ℝ)| ≤
        4 * ((A : ℝ) + 1) * B * (Ca * N ^ (3 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsz (by positivity)
    have h2 : 0 ≤ N ^ (-(1 / 2) : ℝ) := by positivity
    nlinarith
  -- the perturbation is at most `N^{-1/2}`
  have hpert : |(n : ℝ) * c * x / B| ≤ N ^ (-(1 / 2) : ℝ) := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < B), div_le_iff₀ (by linarith)]
    rw [abs_mul, abs_mul]
    have h1 : |(n : ℝ)| * |(c : ℝ)| * |x| ≤ N ^ (1 / 5 : ℝ) * Ca * (2 * N ^ (1 / 10 : ℝ) / N) :=
      mul_le_mul (mul_le_mul hnN hcC (abs_nonneg _) (by positivity)) hx (abs_nonneg _)
        (by positivity)
    have h2 : N ^ (1 / 5 : ℝ) * Ca * (2 * N ^ (1 / 10 : ℝ) / N) =
        2 * Ca * N ^ (3 / 10 : ℝ) / N := by rw [← h310]; ring
    have h3 : 2 * Ca * N ^ (3 / 10 : ℝ) ≤ N ^ (1 / 2 : ℝ) := by
      have : 0 ≤ Ca * N ^ (3 / 10 : ℝ) := by positivity
      have hAB : 1 ≤ ((A : ℝ) + 1) * B := one_le_mul_of_one_le_of_one_le hA1 hB0
      nlinarith [mul_le_mul_of_nonneg_right hAB this]
    have h4 : 2 * Ca * N ^ (3 / 10 : ℝ) / N ≤ N ^ (-(1 / 2) : ℝ) := by
      rw [div_le_iff₀ hN0]
      have e : N ^ (-(1 / 2) : ℝ) * N = N ^ (1 / 2 : ℝ) := by
        rw [show N ^ (-(1 / 2) : ℝ) * N = N ^ (-(1 / 2) : ℝ) * N ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hN0]; norm_num
      rw [e]; exact h3
    have h5 : N ^ (-(1 / 2) : ℝ) ≤ N ^ (-(1 / 2) : ℝ) * B :=
      le_mul_of_one_le_right (by positivity) hB0
    linarith
  linarith

/-- `cupRow k (c • v) = c · cupRow k v`. -/
theorem costs_cupRow_smul {n : ℕ} (k : Fin n → ℤ) (c : ℝ) (v : Fin n → ℝ) :
    cupRow k (fun m => c * v m) = c * cupRow k v := by
  unfold cupRow
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- `cupRow ℓ (fun _ => w) = ℓ₀ w` in dimension one. -/
theorem costs_cupRow_one (ℓ : Fin 1 → ℤ) (w : ℝ) : cupRow ℓ (fun _ => w) = (ℓ 0 : ℝ) * w := by
  unfold cupRow
  rw [Fin.sum_univ_one]

/-- `|k · b_{h_r}| ≤ 2 N^{1/10}/N` for `r > H`, `|k_m| ≤ N^υ`, `υ ≤ 1/10`. -/
theorem costs_bdot_small (hb : Bounded a A) {ε N υ : ℝ} (hε : 0 < ε) (hN1 : 1 ≤ N)
    (hQ : 1 < costlQ ε N) {r : ℕ} (hr : costlH ε < r) (hυ : υ ≤ 1 / 10) (k : Fin 2 → ℤ)
    (hk : ∀ m, |(k m : ℝ)| ≤ N ^ υ) :
    |cupRow k (bvec a (costlh a ε N r))| ≤ 2 * N ^ (1 / 10 : ℝ) / N := by
  have hN0 : 0 < N := by linarith
  have hqN : N ≤ q a (costlh a ε N r) := costs_q_ge hb hε hN1 hQ hr.le
  refine (costs_bdot_le hb _ k hk).trans ?_
  have hq0 : (0 : ℝ) < q a (costlh a ε N r) := cost_q_pos_real hb _
  have hNυ : N ^ υ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hυ
  calc 2 * N ^ υ / q a (costlh a ε N r) ≤ 2 * N ^ (1 / 10 : ℝ) / q a (costlh a ε N r) :=
        div_le_div_of_nonneg_right (by linarith) hq0.le
    _ ≤ 2 * N ^ (1 / 10 : ℝ) / N := div_le_div_of_nonneg_left (by positivity) hN0 hqN

/-- Paper: c:ostrowski-sampling, the root test in Type I: when all groups have the same
multiplier, `|c_s m^s| ≤ C_a` and `8(A+1) B_p C_a N^{3/10} ≤ N^{1/2}`, every datum passes the
root test. -/
theorem costs_root_typeI (hb : Bounded a A) {sh : COstLShape} (pp : COstSPoly sh) (y : ℤ)
    (u : ℕ) (hu : 1 ≤ u) {ε N : ℝ} (hε : 0 < ε) (hN1 : 1 ≤ N) (hQ : 1 < costlQ ε N)
    (hmm1 : ∀ i, pp.mm i = pp.mm sh.g₀) {Ca : ℝ}
    (hCa : |((pp.cf sh.s * pp.mm sh.g₀ ^ sh.s : ℤ) : ℝ)| ≤ Ca)
    (hNC : 8 * ((A : ℝ) + 1) * pp.Bp * Ca * N ^ (3 / 10 : ℝ) ≤ N ^ (1 / 2 : ℝ)) :
    COstLRootTest a sh ε N (costsDatum a pp y u hu) := by
  intro i r hr _ k hk ℓ hℓ hℓN
  have hN0 : 0 < N := by linarith
  rw [costs_cupRow_smul, costs_cupRow_one, Nat.cast_one, one_pow, one_mul]
  simp only [costsDatum]
  rw [hmm1 i]
  have hυ := sh.υ_le
  have hNυ : N ^ sh.υ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hυ
  have hℓ0 : ℓ 0 ≠ 0 := by
    intro h; apply hℓ; funext m; rw [Subsingleton.elim m 0, h]; rfl
  have hc : pp.cf sh.s * pp.mm sh.g₀ ^ sh.s ≠ 0 :=
    mul_ne_zero pp.lead_ne (pow_ne_zero _ (pp.mm_ne _))
  have hx := costs_bdot_small hb hε hN1 hQ hr hυ k hk
  have h := costs_pert_circ hb pp.Bp_pos _ hc hN1 hCa (ℓ 0) hℓ0 ((hℓN 0).trans hNυ) _ hx hNC 1
    one_ne_zero (by simp; exact Real.one_le_rpow hN1 (by norm_num))
  refine le_trans h (le_of_eq ?_)
  congr 1
  push_cast
  ring

end GelfondSarnak.PisotNumeration.COst
