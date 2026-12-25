import GelfondSarnak.PisotNumeration.CUpTentDraw
import GelfondSarnak.Fourier.TentTail
import GelfondSarnak.Fourier.Smoothing
import GelfondSarnak.Drawing.GeometricSamples
import GelfondSarnak.Recurrence.IntegerCharacters
import GelfondSarnak.Parameters.PhaseSpectral
import GelfondSarnak.Parameters.PowerBudgets
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# The degree-one branch of the upper elimination

Paper: c:upper-tree, the separate branch `s = 1`, and c:upper-draw-character in degree one
(`D_1 = R₀`). For an assigned factor one uses `d` tents at `p R₀ q_b(C_i)` of radius
`η = Q^{-24}` on `p ∈ [B_1]`, `B_1 = ⌊N⌋`, with centres of mass at least `η^d`. Truncating the
tents through `K` and summing the geometric series gives frequencies
`R₀(k q_b(C_i) + a' α_* C_g)`, `|k| ≤ K`, which are controlled by the root test c:upper-root.
The result is `O_d(Q^{24d}(N^{-1/2} + Q^{24} K^{-1}))`, which is `≤ Q^{-20}` with
`K = ⌊Q^{200d}⌋` once `Q^{200d} ≤ N^υ` and `Q^{25 d + 21} ≤ N^{1/2}`.

* `cup_tent_truncated_character`: products of `m` tents, truncated at `K`, against any
  bounded test whose twisted means at the frequencies `n · c`, `|n| ≤ K`, are at most `C`;
* `cup_degree_one_character`: the normalized `d`-tent law, for a linear phase;
* `cup_degree_one_draw`: the paper's parameters (`η = Q^{-24}`, `B = ⌊N⌋`) and the root test.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Drawing Fourier Polynomial Filter
open scoped BigOperators

/-- Products of `m` tents are controlled by the twisted means at the truncated frequencies,
up to the explicit tail `m · 2/(ηK)`. -/
theorem cup_tent_truncated_character {B K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (hηhalf : η ≤ 1 / 2) :
    ∀ (m : ℕ) (c : Fin m → ℝ) (τ : Fin m → UnitAddCircle) (H : Fin B → ℂ),
      (∀ p, ‖H p‖ ≤ 1) → ∀ C : ℝ, 0 ≤ C →
      (∀ n : Fin m → ℤ, (∀ j, |n j| ≤ (K : ℤ)) →
        ‖sampleMean (fun p => H p * e ((p.val : ℝ) * ∑ j, (n j : ℝ) * c j))‖ ≤ C) →
      ‖sampleMean (fun p => (tentWeight η c τ p : ℂ) * H p)‖ ≤ C + m * (2 / (η * K)) := by
  intro m
  induction m with
  | zero =>
    intro c τ H _ C _ hC
    have h := hC (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    simpa [tentWeight] using h
  | succ m ih =>
    intro c τ H hH C hC0 hC
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    set err : ℝ := 2 / (η * K) with herr
    have herr0 : 0 ≤ err := by positivity
    -- the tail weight times the test
    let x0 : Fin B → UnitAddCircle := fun p => (((p.val : ℝ) * c 0 : ℝ) : UnitAddCircle) - τ 0
    let G : Fin B → ℂ := fun p =>
      (tentWeight η (fun j : Fin m => c j.succ) (fun j => τ j.succ) p : ℂ) * H p
    have hG : ∀ p, ‖G p‖ ≤ 1 := by
      intro p
      simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tentWeight_nonneg _ _ _ p)]
      calc tentWeight η (fun j : Fin m => c j.succ) (fun j => τ j.succ) p * ‖H p‖ ≤ 1 * 1 :=
            mul_le_mul (tentWeight_le_one hη _ _ p) (hH p) (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hsplit : (fun p => (tentWeight η c τ p : ℂ) * H p) =
        fun p => (circleTent η (x0 p) : ℂ) * G p := by
      funext p
      simp only [tentWeight, Fin.prod_univ_succ, G, x0, Complex.ofReal_mul]
      push_cast
      ring
    rw [hsplit]
    -- truncation of the first tent
    have happrox : ‖sampleMean (fun p => (circleTent η (x0 p) : ℂ) * G p) -
        sampleMean (fun p => tentPolynomial η K (x0 p) * G p)‖ ≤ err := by
      have heq : sampleMean (fun p => (circleTent η (x0 p) : ℂ) * G p) -
          sampleMean (fun p => tentPolynomial η K (x0 p) * G p) =
          sampleMean (fun p => ((circleTent η (x0 p) : ℂ) - tentPolynomial η K (x0 p)) * G p) := by
        simp only [sampleMean, ← mul_sub, ← Finset.sum_sub_distrib, sub_mul]
      rw [heq]
      by_cases hB : B = 0
      · subst hB; simp [sampleMean]; exact herr0
      apply Parameters.norm_sampleMean_le (Nat.pos_of_ne_zero hB)
      intro p
      rw [norm_mul]
      calc ‖(circleTent η (x0 p) : ℂ) - tentPolynomial η K (x0 p)‖ * ‖G p‖ ≤ err * 1 :=
            mul_le_mul (norm_circleTent_sub_polynomial hη hηhalf K hK (x0 p)) (hG p)
              (norm_nonneg _) herr0
        _ = err := mul_one _
    -- each Fourier mode of the truncation
    have hmode : ∀ n0 : ℤ, |n0| ≤ (K : ℤ) →
        ‖sampleMean (fun p => fourier n0 (x0 p) * G p)‖ ≤ C + m * err := by
      intro n0 hn0
      have hrew : (fun p => fourier n0 (x0 p) * G p) = fun p =>
          fourier (-n0) (τ 0) * ((tentWeight η (fun j : Fin m => c j.succ)
            (fun j => τ j.succ) p : ℂ) * (H p * e ((p.val : ℝ) * ((n0 : ℝ) * c 0)))) := by
        funext p
        simp only [x0, G, fourier_sub_argument, fourier_real_argument]
        rw [show (n0 : ℝ) * ((p.val : ℝ) * c 0) = (p.val : ℝ) * ((n0 : ℝ) * c 0) by ring]
        ring
      rw [hrew]
      have hfac : sampleMean (fun p => fourier (-n0) (τ 0) * ((tentWeight η
          (fun j : Fin m => c j.succ) (fun j => τ j.succ) p : ℂ) *
            (H p * e ((p.val : ℝ) * ((n0 : ℝ) * c 0))))) =
          fourier (-n0) (τ 0) * sampleMean (fun p => (tentWeight η
            (fun j : Fin m => c j.succ) (fun j => τ j.succ) p : ℂ) *
              (H p * e ((p.val : ℝ) * ((n0 : ℝ) * c 0)))) := by
        simp only [sampleMean, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _; ring
      have hunit : ‖fourier (-n0) (τ 0)‖ = 1 := Circle.norm_coe _
      rw [hfac, norm_mul, hunit, one_mul]
      apply ih (fun j => c j.succ) (fun j => τ j.succ)
      · intro p
        rw [norm_mul, norm_e, mul_one]; exact hH p
      · exact hC0
      · intro n hn
        have h := hC (Fin.cons n0 n) (fun j => by
          refine Fin.cases ?_ (fun j => ?_) j
          · simpa using hn0
          · simpa using hn j)
        convert h using 3
        funext p
        rw [mul_assoc, ← e_add]
        congr 2
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring
    have htrunc : ‖sampleMean (fun p => tentPolynomial η K (x0 p) * G p)‖ ≤ C + m * err := by
      have heq : sampleMean (fun p => tentPolynomial η K (x0 p) * G p) =
          ∑ n ∈ Finset.Icc (-(K : ℤ)) K, (tentCoefficient η n : ℂ) *
            sampleMean (fun p => fourier n (x0 p) * G p) := by
        simp only [tentPolynomial, sampleMean, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n _
        apply Finset.sum_congr rfl; intro p _
        ring
      rw [heq]
      calc ‖∑ n ∈ Finset.Icc (-(K : ℤ)) K, (tentCoefficient η n : ℂ) *
            sampleMean (fun p => fourier n (x0 p) * G p)‖
          ≤ ∑ n ∈ Finset.Icc (-(K : ℤ)) K, ‖(tentCoefficient η n : ℂ) *
            sampleMean (fun p => fourier n (x0 p) * G p)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc (-(K : ℤ)) K, tentCoefficient η n * (C + m * err) := by
            apply Finset.sum_le_sum
            intro n hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (tentCoefficient_nonneg hη n)]
            apply mul_le_mul_of_nonneg_left _ (tentCoefficient_nonneg hη n)
            apply hmode n
            rw [abs_le]; exact Finset.mem_Icc.mp hn
        _ = (∑ n ∈ Finset.Icc (-(K : ℤ)) K, tentCoefficient η n) * (C + m * err) := by
            rw [Finset.sum_mul]
        _ ≤ 1 * (C + m * err) := by
            apply mul_le_mul_of_nonneg_right (sum_tentCoefficient_le_one hη hηhalf _)
            positivity
        _ = C + m * err := one_mul _
    calc ‖sampleMean (fun p => (circleTent η (x0 p) : ℂ) * G p)‖
        ≤ ‖sampleMean (fun p => tentPolynomial η K (x0 p) * G p)‖ + err := by
          have := norm_sub_norm_le (sampleMean (fun p => (circleTent η (x0 p) : ℂ) * G p))
            (sampleMean (fun p => tentPolynomial η K (x0 p) * G p))
          linarith
      _ ≤ C + m * err + err := by linarith
      _ = C + ((m + 1 : ℕ) : ℝ) * err := by push_cast; ring

/-- Paper: c:upper-draw-character in degree one, general form. The normalized `d`-tent law
of radius `η` with centres of mean at least `η^d` satisfies, for a linear phase `θ p + β`
whose frequencies `θ + n · c`, `|n| ≤ K`, are at distance at least `g` from `ℤ`,
`|𝔼_p e(θ p + β)| ≤ η^{-d} (1/(2Bg) + d · 2/(ηK))`. -/
theorem cup_degree_one_character {d B K : ℕ} (hB : 0 < B) (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (hηhalf : η ≤ 1 / 2) (c : Fin d → ℝ) (τ : Fin d → UnitAddCircle)
    (hmean : η ^ d ≤ weightMean (B := B) (tentWeight η c τ))
    (hpos : 0 < ∑ p : Fin B, tentWeight η c τ p) {θ g : ℝ} (hg : 0 < g)
    (hgap : ∀ n : Fin d → ℤ, (∀ j, |n j| ≤ (K : ℤ)) →
      g ≤ circleNorm (θ + ∑ j, (n j : ℝ) * c j)) (β : ℝ) :
    ‖(normalizedLaw (tentWeight η c τ) (tentWeight_nonneg η c τ) hpos).complex
        (fun p => e (θ * p.val + β))‖ ≤ (η ^ d)⁻¹ * (1 / (2 * B * g) + d * (2 / (η * K))) := by
  apply norm_normalizedLaw_complex_le hB _ _ hpos _ (pow_pos hη d) hmean
  have h := cup_tent_truncated_character hK hη hηhalf d c τ (fun p : Fin B => e (θ * p.val + β))
    (fun p => by rw [norm_e]) (1 / (2 * B * g)) (by positivity) (by
      intro n hn
      have : NeZero B := ⟨hB.ne'⟩
      have hu := uniform_character_bound (W := B) hg (hgap n hn)
      rw [FiniteLaw.uniform_complex, Fintype.card_fin] at hu
      have heq : sampleMean (fun p : Fin B => e (θ * p.val + β) *
          e ((p.val : ℝ) * ∑ j, (n j : ℝ) * c j)) =
          e β * ((B : ℂ)⁻¹ * ∑ p : Fin B, e ((p.val : ℝ) * (θ + ∑ j, (n j : ℝ) * c j))) := by
        simp only [sampleMean, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        rw [← e_add, mul_left_comm, ← e_add]
        congr 2
        rw [mul_add, Finset.mul_sum]
        ring
      rw [heq, norm_mul, norm_e, one_mul]
      exact hu)
  simpa only [sampleMean] using h

/-- Paper: c:upper-tree, the branch `s = 1`, and c:upper-draw-character in degree one with
`D_1 = R₀`. For one assigned label with root coordinate `qC = q_b(C_i)`, the normalized law of
the `d` tents at `p R₀ q_b(C_i)` of radius `η = Q^{-24}` on `p ∈ [⌊N⌋]` exists, displaces
every coordinate by at most `2η`, and under the root test c:upper-root (with `s = 1`)
satisfies `|𝔼_p e(H(p))| ≤ Q^{-20}` for every real `H` of degree at most one with
`[p] H = a' α_* C_g R₀`, `0 < |a'| ≤ Q^6`. Here `Q^{200d} ≤ N^υ`, `Q^6 ≤ N^υ` and
`Q^{25d+21} ≤ N^{1/2}` encode the paper's `ε < υ/(400d+20)` and the final decrease of `ε`. -/
theorem cup_degree_one_draw {d dstar : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ Q : ℝ in atTop, ∀ (N υ : ℝ) (R₀ : ℕ), 1 ≤ N →
      Q ^ (200 * d) ≤ N ^ υ → Q ^ 6 ≤ N ^ υ → Q ^ (25 * d + 21) ≤ N ^ (1 / 2 : ℝ) →
      ∀ (qC : Fin d → ℝ) (αC : Fin dstar → ℝ), CUpRootTest 1 R₀ N υ qC αC →
      ∃ law : FiniteLaw (Fin ⌊N⌋₊),
        (∀ p p' : Fin ⌊N⌋₊, 0 < law.weight p → 0 < law.weight p' → ∀ m,
          circleNorm (((p.val : ℝ) - p'.val) * ((R₀ : ℝ) * qC m)) ≤ 2 * (Q ^ 24)⁻¹) ∧
        ∀ a' : Fin dstar → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
        ∀ H : ℝ[X], H.natDegree ≤ 1 → H.coeff 1 = cupRow a' αC * (R₀ : ℝ) →
          ‖law.complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ Q ^ (-(20 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (4 * (d : ℝ) + 2)] with Q hQ
  intro N υ R₀ hN1 hKυ h6υ hNQ qC αC hroot
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hQ2 : (2 : ℝ) ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hpowge : ∀ n : ℕ, 1 ≤ n → 2 ≤ Q ^ n := fun n hn =>
    hQ2.trans (by simpa using pow_le_pow_right₀ hQ1 hn)
  -- the scales
  have hNhalf : (2 : ℝ) ≤ N ^ (1 / 2 : ℝ) := (hpowge _ (by omega)).trans hNQ
  have hNpos : 0 < N := by linarith
  have hsqrt : N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) = N := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hN2 : (2 : ℝ) ≤ N := by nlinarith
  set B : ℕ := ⌊N⌋₊ with hBdef
  have hBhalf : N / 2 ≤ (B : ℝ) := Parameters.half_le_floor hN2
  have hBpos : 0 < B := by
    have : (0 : ℝ) < B := by linarith
    exact_mod_cast this
  set K : ℕ := ⌊Q ^ (200 * d)⌋₊ with hKdef
  have hKhalf : Q ^ (200 * d) / 2 ≤ (K : ℝ) := Parameters.half_le_floor (hpowge _ (by omega))
  have hKle : (K : ℝ) ≤ Q ^ (200 * d) := Nat.floor_le (by positivity)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith [hpowge (200 * d) (by omega)]
    exact_mod_cast this
  set η : ℝ := (Q ^ 24)⁻¹ with hηdef
  have hη : 0 < η := by positivity
  have hηhalf : η ≤ 1 / 2 := by
    rw [hηdef, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (hpowge 24 (by norm_num))
  let c : Fin d → ℝ := fun m => (R₀ : ℝ) * qC m
  obtain ⟨τ, hmean⟩ := exists_tentCentres (m := d) hBpos hη hηhalf c
  have hpos : 0 < ∑ p : Fin B, tentWeight η c τ p :=
    (weightMean_pos_iff hBpos _).mp ((pow_pos hη d).trans_le hmean)
  refine ⟨normalizedLaw (tentWeight η c τ) (tentWeight_nonneg η c τ) hpos, ?_, ?_⟩
  · intro p p' hp hp' m
    have hpw : tentWeight η c τ p ≠ 0 := ((normalizedLaw_weight_pos_iff _ _ _ p).mp hp).ne'
    have hpw' : tentWeight η c τ p' ≠ 0 := ((normalizedLaw_weight_pos_iff _ _ _ p').mp hp').ne'
    exact tentWeight_support_coefficients hη c τ p p' hpw hpw' m
  · intro a' ha' ha'b H hH hlead
    have hHeq : ∀ x : ℝ, H.eval x = H.coeff 1 * x + H.coeff 0 := by
      intro x
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hH]
      simp only [eval_add, eval_mul, eval_C, eval_X]
    simp_rw [hHeq]
    have hg : 0 < N ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hNpos _
    have h := cup_degree_one_character hBpos hK1 hη hηhalf c τ hmean hpos hg
      (θ := H.coeff 1) (by
        intro n hn
        have hr := hroot n (fun j => by
            have : ((|n j| : ℤ) : ℝ) ≤ K := by exact_mod_cast hn j
            rw [Int.cast_abs] at this; linarith) a' ha' (fun m => (ha'b m).trans h6υ)
        have heq : H.coeff 1 + ∑ j, (n j : ℝ) * c j =
            (R₀ : ℝ) ^ 1 * (cupRow n qC + cupRow a' αC) := by
          rw [hlead, pow_one, mul_add]
          simp only [c, cupRow, Finset.mul_sum]
          rw [add_comm]
          congr 1
          · apply Finset.sum_congr rfl; intro j _; ring
          · rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
        rw [heq]; exact hr) (H.coeff 0)
    refine h.trans ?_
    -- the numerical bound
    have hη_d : (η ^ d)⁻¹ = Q ^ (24 * d) := by
      rw [hηdef, inv_pow, inv_inv, ← pow_mul]
    rw [hη_d]
    have hgeo : 1 / (2 * (B : ℝ) * N ^ (-(1 / 2 : ℝ))) ≤ (Q ^ (25 * d + 21))⁻¹ := by
      rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_div_eq_mul_div, one_mul]
      rw [div_le_iff₀ (by positivity)]
      have hQp : 0 < Q ^ (25 * d + 21) := by positivity
      calc N ^ (1 / 2 : ℝ) = N ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
        _ ≤ N ^ (1 / 2 : ℝ) * (N ^ (1 / 2 : ℝ) / Q ^ (25 * d + 21)) := by
            gcongr; rw [le_div_iff₀ hQp]; linarith
        _ = N / Q ^ (25 * d + 21) := by rw [mul_div_assoc', hsqrt]
        _ ≤ 2 * B / Q ^ (25 * d + 21) := by gcongr; linarith
        _ = (Q ^ (25 * d + 21))⁻¹ * (2 * B) := by ring
    have htail : (d : ℝ) * (2 / (η * K)) ≤ 4 * d * (Q ^ 24 / Q ^ (200 * d)) := by
      rw [hηdef]
      have hKpos : (0 : ℝ) < K := by linarith [hpowge (200 * d) (by omega)]
      rw [show (d : ℝ) * (2 / ((Q ^ 24)⁻¹ * K)) = 2 * d * Q ^ 24 / K by field_simp]
      rw [div_le_iff₀ hKpos]
      have : 4 * (d : ℝ) * (Q ^ 24 / Q ^ (200 * d)) * K ≥
          4 * d * (Q ^ 24 / Q ^ (200 * d)) * (Q ^ (200 * d) / 2) := by gcongr
      have heq : 4 * (d : ℝ) * (Q ^ 24 / Q ^ (200 * d)) * (Q ^ (200 * d) / 2) = 2 * d * Q ^ 24 := by
        field_simp; ring
      linarith
    have hfirst : Q ^ (24 * d) * (Q ^ (25 * d + 21))⁻¹ ≤ (Q ^ 21)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
        le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hQ1 (by omega)
    have hsecond : Q ^ (24 * d) * (4 * d * (Q ^ 24 / Q ^ (200 * d))) ≤ 4 * d * (Q ^ 152)⁻¹ := by
      have : Q ^ (24 * d) * (Q ^ 24 / Q ^ (200 * d)) ≤ (Q ^ 152)⁻¹ := by
        rw [mul_div_assoc', ← pow_add, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
          le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ hQ1 (by omega)
      nlinarith [this]
    have hfinal : (Q ^ 21)⁻¹ + 4 * d * (Q ^ 152)⁻¹ ≤ Q ^ (-(20 : ℝ)) := by
      rw [Real.rpow_neg hQpos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h131 : 4 * (d : ℝ) ≤ Q ^ 131 := by
        have : Q ≤ Q ^ 131 := by simpa using pow_le_pow_right₀ hQ1 (show 1 ≤ 131 by norm_num)
        linarith
      have hQ21 : (Q ^ 21)⁻¹ = (Q ^ 20)⁻¹ * Q⁻¹ := by rw [← mul_inv, ← pow_succ]
      have hQ152 : (Q ^ 152)⁻¹ = (Q ^ 21)⁻¹ * (Q ^ 131)⁻¹ := by rw [← mul_inv, ← pow_add]
      rw [hQ152, hQ21]
      have hA : 4 * (d : ℝ) * ((Q ^ 20)⁻¹ * Q⁻¹ * (Q ^ 131)⁻¹) ≤ (Q ^ 20)⁻¹ * Q⁻¹ := by
        have : 4 * (d : ℝ) * (Q ^ 131)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h131
        calc 4 * (d : ℝ) * ((Q ^ 20)⁻¹ * Q⁻¹ * (Q ^ 131)⁻¹)
            = ((Q ^ 20)⁻¹ * Q⁻¹) * (4 * d * (Q ^ 131)⁻¹) := by ring
          _ ≤ ((Q ^ 20)⁻¹ * Q⁻¹) * 1 := by gcongr
          _ = _ := mul_one _
      have hB2 : (Q ^ 20)⁻¹ * Q⁻¹ * 2 ≤ (Q ^ 20)⁻¹ := by
        have : Q⁻¹ * 2 ≤ 1 := by rw [← div_eq_inv_mul, div_le_one hQpos]; exact hQ2
        calc (Q ^ 20)⁻¹ * Q⁻¹ * 2 = (Q ^ 20)⁻¹ * (Q⁻¹ * 2) := by ring
          _ ≤ (Q ^ 20)⁻¹ * 1 := by gcongr
          _ = _ := mul_one _
      linarith
    calc Q ^ (24 * d) * (1 / (2 * (B : ℝ) * N ^ (-(1 / 2 : ℝ))) + d * (2 / (η * K)))
        ≤ Q ^ (24 * d) * ((Q ^ (25 * d + 21))⁻¹ + 4 * d * (Q ^ 24 / Q ^ (200 * d))) := by
          gcongr
      _ = Q ^ (24 * d) * (Q ^ (25 * d + 21))⁻¹ +
            Q ^ (24 * d) * (4 * d * (Q ^ 24 / Q ^ (200 * d))) := by ring
      _ ≤ (Q ^ 21)⁻¹ + 4 * d * (Q ^ 152)⁻¹ := add_le_add hfirst hsecond
      _ ≤ Q ^ (-(20 : ℝ)) := hfinal

end GelfondSarnak.PisotNumeration
