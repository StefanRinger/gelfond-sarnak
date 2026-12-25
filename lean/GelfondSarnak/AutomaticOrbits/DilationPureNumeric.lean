import GelfondSarnak.AutomaticOrbits.DilationPureSlope
import GelfondSarnak.AutomaticOrbits.DilationAffineModel

/-!
# Elementary facts for the pure power `P = A n^s + C`, `s ≥ 2`

Paper, `appendices/integer-fixed.tex` ("A pure power plus a constant").

* `dil_pure_leading_int`: `A = P(1) - P(0)` is a positive integer ("`A, C ∈ ℤ` by integer
  values at zero and one").
* `dil_pure_expansion`: test (ii) with zero residual: "Test (ii) holds with slope `D'(BU)'(x)`
  and zero residual" (with `d_0 = D'u_0`): for `z ≡ x mod R_0`, `D ∣ d`, `M_0 ∣ D^2` and
  `D R_0 = M_0`, `A(n+z+dt)^s ≡ A(n+z)^s + d s A (n+x)^{s-1} t mod M_0`.
* `dil_pow_bound`: the full ranges dominate the readouts.
* `dil_translation_avg2_le`: the translation estimate with the additional uniform average over
  `u_0` ("Independently average `u_0 ∈ {1, …, R_0}` … The cost is `O(N^{t+3}/X)`").
* `dil_pure_numeric`: the final numerical inequality of test (iii) for large `N`, under the cap
  `ε ≤ ρ/(8s)`, `ε(72 + 8q_*) ≤ ρ/2` ("The sum over `O(Q^{30})` tests including the exceptional
  `x` is `O(Q^{-1})`").
-/

set_option autoImplicit false

noncomputable section
open Classical Filter Polynomial
open scoped BigOperators Topology

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-- Paper: "`A, C ∈ ℤ` by integer values at zero and one". -/
theorem dil_pure_leading_int {P : Polynomial ℚ} (hPint : IntegerValued P)
    (hP : DilPurePower P ∨ DilAffine P) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ A : ℤ, ((A : ℤ) : ℝ) = (P.leadingCoeff : ℝ) ∧ 0 < A := by
  have e1 := dil_eval_pure hP ((1 : ℕ) : ℝ)
  have e0 := dil_eval_pure hP ((0 : ℕ) : ℝ)
  rw [cmp_eval_map_natCast hPint] at e1 e0
  have hz : ((0 : ℕ) : ℝ) ^ P.natDegree = 0 := by
    rw [Nat.cast_zero]; exact zero_pow (by omega)
  refine ⟨intEval P 1 - intEval P 0, ?_, ?_⟩
  · push_cast
    rw [e1, e0, hz]
    push_cast
    ring
  · have hR : (0 : ℝ) < ((intEval P 1 - intEval P 0 : ℤ) : ℝ) := by
      push_cast
      rw [e1, e0, hz]
      push_cast
      have : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlc
      rw [one_pow]
      linarith
    exact_mod_cast hR

/-- `(w + h)^{k+1} = w^{k+1} + (k+1) w^k h + h^2 g` for an integer `g`. -/
theorem dil_pow_expansion (w h : ℤ) (k : ℕ) :
    ∃ g : ℤ, (w + h) ^ (k + 1) = w ^ (k + 1) + ((k : ℤ) + 1) * w ^ k * h + h ^ 2 * g := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨w * g + ((k : ℤ) + 1) * w ^ k + h * g, ?_⟩
    rw [pow_succ, hg]
    push_cast
    ring

/-- Paper: "Test (ii) holds with slope `D'(BU)'(x)` and zero residual" (step `d = D'u_0`):
the exact expansion modulo `M_0 = D R_0` at `z ≡ x mod R_0`, since `M_0 ∣ D^2`. -/
theorem dil_pure_expansion (A : ℤ) (k : ℕ) (n z x d t : ℤ) {R D M : ℤ} (hzx : R ∣ z - x)
    (hDd : D ∣ d) (hMD : M ∣ D ^ 2) (hDR : D * R = M) :
    ∃ m : ℤ, A * (n + z + d * t) ^ (k + 1) =
      A * (n + z) ^ (k + 1) + d * (((k : ℤ) + 1) * A * (n + x) ^ k) * t + m * M := by
  obtain ⟨g, hg⟩ := dil_pow_expansion (n + z) (d * t) k
  obtain ⟨f, hf⟩ := sub_dvd_pow_sub_pow (n + z) (n + x) k
  obtain ⟨e, rfl⟩ := hDd
  obtain ⟨j, hj⟩ := hzx
  obtain ⟨i, hi⟩ := hMD
  subst hDR
  have hf' : (n + z) ^ k - (n + x) ^ k = R * j * f := by
    rw [hf, show n + z - (n + x) = z - x by ring, hj]
  refine ⟨((k : ℤ) + 1) * A * t * e * j * f + A * t ^ 2 * g * i * e ^ 2, ?_⟩
  linear_combination A * hg + (A * ((k : ℤ) + 1) * D * e * t) * hf' +
    (A * e ^ 2 * t ^ 2 * g) * hi

/-- The full ranges dominate the readouts: `u + (c + b) < X^{B₀+s+1}` for `u ≤ K X^s`,
`|b| ≤ X^{B₀}` and `K + |c| + 1 < X`. -/
theorem dil_pow_bound {X B₀ K c b u : ℝ} {s : ℕ} (hX1 : 1 ≤ X) (hB₀ : 0 < B₀) (hK : 0 ≤ K)
    (hu : u ≤ K * X ^ s) (hb : |b| ≤ X ^ B₀) (hXlin : K + |c| + 1 < X) :
    u + (c + b) < X ^ (B₀ + s + 1) := by
  have hXpos : 0 < X := by linarith
  have hY : 1 ≤ X ^ (B₀ + s) := Real.one_le_rpow hX1 (by positivity)
  have hXs : X ^ s ≤ X ^ (B₀ + s) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hBY : X ^ B₀ ≤ X ^ (B₀ + s) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by have : (0 : ℝ) ≤ s := Nat.cast_nonneg _; linarith)
  have h1 : u ≤ K * X ^ (B₀ + s) := hu.trans (mul_le_mul_of_nonneg_left hXs hK)
  have h2 : c ≤ |c| * X ^ (B₀ + s) := (le_abs_self c).trans (le_mul_of_one_le_right
    (abs_nonneg c) hY)
  have h3 : b ≤ X ^ (B₀ + s) := (le_abs_self b).trans (hb.trans hBY)
  have hlt : (K + |c| + 1) * X ^ (B₀ + s) < X * X ^ (B₀ + s) :=
    mul_lt_mul_of_pos_right hXlin (by positivity)
  have heq : X * X ^ (B₀ + s) = X ^ (B₀ + s + 1) := by
    have h := Real.rpow_add hXpos 1 (B₀ + s)
    rw [Real.rpow_one, show (1 : ℝ) + (B₀ + s) = B₀ + s + 1 by ring] at h
    exact h.symm
  have hsum : u + (c + b) ≤ (K + |c| + 1) * X ^ (B₀ + s) := by
    have : (K + |c| + 1) * X ^ (B₀ + s) = K * X ^ (B₀ + s) + |c| * X ^ (B₀ + s) +
      X ^ (B₀ + s) := by ring
    rw [this]
    linarith
  linarith

/-- Paper: "Independently average `u_0 ∈ {1, …, R_0}`": the translation estimate of
`dil_translation_avg_le` with an additional uniform average over `u_0`. -/
theorem dil_translation_avg2_le {R Z T : ℕ} (hR : 0 < R) (hZ : 0 < Z) (hT : 0 < T) {X : ℝ}
    (hX : 0 < X) (G : ℤ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) (a : ℤ) (K : ℕ)
    (shift : Fin R → Fin Z → Fin T → ℕ) (H : ℕ) (hshift : ∀ u x t, shift u x t ≤ H) :
    ‖(X : ℂ)⁻¹ * ∑ i ∈ Finset.range K, G (a + i) -
        ∑ i ∈ Finset.range K, ∑ u : Fin R, (((X * R)⁻¹ : ℝ) : ℂ) *
          ((∑ x : Fin Z, ∑ t : Fin T, G (a + i + shift u x t)) / ((Z : ℂ) * (T : ℂ)))‖ ≤
      2 * H / X := by
  let D : Fin R → ℂ := fun u => (X : ℂ)⁻¹ * ∑ i ∈ Finset.range K, G (a + i) -
    ∑ i ∈ Finset.range K, ((X⁻¹ : ℝ) : ℂ) *
      ((∑ x : Fin Z, ∑ t : Fin T, G (a + i + shift u x t)) / ((Z : ℂ) * (T : ℂ)))
  have hD : ∀ u, ‖D u‖ ≤ 2 * H / X := fun u =>
    dil_translation_avg_le hZ hT hX G hG a K (shift u) H (hshift u)
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hswap : (∑ i ∈ Finset.range K, ∑ u : Fin R, (((X * R)⁻¹ : ℝ) : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (a + i + shift u x t)) / ((Z : ℂ) * (T : ℂ)))) =
      (R : ℂ)⁻¹ * ∑ u : Fin R, ∑ i ∈ Finset.range K, ((X⁻¹ : ℝ) : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (a + i + shift u x t)) / ((Z : ℂ) * (T : ℂ))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hclaim : (X : ℂ)⁻¹ * ∑ i ∈ Finset.range K, G (a + i) -
      ∑ i ∈ Finset.range K, ∑ u : Fin R, (((X * R)⁻¹ : ℝ) : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (a + i + shift u x t)) / ((Z : ℂ) * (T : ℂ))) =
      (R : ℂ)⁻¹ * ∑ u : Fin R, D u := by
    rw [hswap]
    simp only [D]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hRC, one_mul]
  rw [hclaim, norm_mul, norm_inv, Complex.norm_natCast]
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  calc (R : ℝ)⁻¹ * ‖∑ u : Fin R, D u‖ ≤ (R : ℝ)⁻¹ * ∑ _u : Fin R, (2 * H / X : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => hD u))
          (by positivity)
    _ = 2 * H / X := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hRR.ne', one_mul]

/-- Paper: "The sum over `O(Q^{30})` tests including the exceptional `x` is `O(Q^{-1})`": the
final numerical inequality of test (iii), at a scale `N` with the four stated lower bounds. -/
theorem dil_pure_numeric_at {ε ρ α C₁ D ℓ N : ℝ} {s q : ℕ} (hρ : 0 < ρ)
    (hα : α ≤ ρ / 8) (hs : 1 ≤ s) (hεs : ε ≤ ρ / (8 * s)) (hεq : ε * (72 + 8 * q) ≤ ρ / 2)
    (hε1 : ε ≤ 1) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hℓ : 0 < ℓ)
    (hN16 : 16 ≤ N) (h1 : ℓ * N ^ (-(ρ / (8 * s))) ≤ 1 / 8) (h3 : 48 * C₁ ≤ N ^ (9 * ε / 2))
    (h4 : 48 * C₁ * D * ℓ * N ^ (-(ρ / 8)) ≤ 1)
    {Q R Z E BV Bc Scard : ℝ} (hQlo : N ^ (ε / 2) ≤ Q) (hQhi : Q ≤ N ^ ε) (hQ0 : 0 < Q)
    (hZ : N ^ 2 / 2 ≤ Z) (hE : E / Z ≤ ℓ * N ^ (-(ρ / (4 * s))) + 1 / Z)
    (hS : Scard ≤ C₁ * Q ^ 30) (hBV0 : 0 ≤ BV) (hBV : BV ≤ D * N ^ (ρ / 4))
    (hBc0 : 0 ≤ Bc) (hBc : Bc ≤ 2 * Q ^ (41 + 8 * q) * N ^ α) (hR : N ^ ρ / ℓ ≤ R) :
    E / Z + Scard * (12 * (Q ^ 40)⁻¹ + 6 * (BV * Bc) / R) ≤ 1 / Q := by
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hinvQ : N ^ (-ε) ≤ Q⁻¹ := by
    rw [Real.rpow_neg hN0.le]
    exact inv_anti₀ hQ0 hQhi
  -- the exceptional samples and the outer length
  have hA1 : ℓ * N ^ (-(ρ / (4 * s))) ≤ (1 / 8) * Q⁻¹ := by
    have hsplit : N ^ (-(ρ / (4 * s))) = N ^ (-(ρ / (8 * s))) * N ^ (-(ρ / (8 * s))) := by
      rw [← Real.rpow_add hN0]; congr 1; field_simp; ring
    have hle : N ^ (-(ρ / (8 * s))) ≤ N ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [hsplit, ← mul_assoc]
    have hpos : 0 ≤ N ^ (-(ρ / (8 * s))) := by positivity
    calc ℓ * N ^ (-(ρ / (8 * s))) * N ^ (-(ρ / (8 * s))) ≤ (1 / 8) * N ^ (-(ρ / (8 * s))) :=
          mul_le_mul_of_nonneg_right h1 hpos
      _ ≤ (1 / 8) * Q⁻¹ := by
          apply mul_le_mul_of_nonneg_left (hle.trans hinvQ) (by norm_num)
  have hA2 : 1 / Z ≤ (1 / 8) * Q⁻¹ := by
    have hN2 : (0 : ℝ) < N ^ 2 / 2 := by positivity
    have hZinv : 1 / Z ≤ 2 / N ^ 2 := by
      rw [one_div, show 2 / N ^ 2 = (N ^ 2 / 2)⁻¹ by field_simp]
      exact inv_anti₀ hN2 hZ
    have hNinv : N⁻¹ ≤ N ^ (-ε) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hN16' : N⁻¹ ≤ 1 / 16 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hN16
    have : 2 / N ^ 2 = 2 * N⁻¹ * N⁻¹ := by field_simp
    rw [this] at hZinv
    have hNinv0 : 0 ≤ N⁻¹ := by positivity
    calc 1 / Z ≤ 2 * N⁻¹ * N⁻¹ := hZinv
      _ ≤ 2 * (1 / 16) * N⁻¹ := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN16' (by norm_num))
            hNinv0
      _ = (1 / 8) * N⁻¹ := by ring
      _ ≤ (1 / 8) * Q⁻¹ := mul_le_mul_of_nonneg_left (hNinv.trans hinvQ) (by norm_num)
  have hA : E / Z ≤ (1 / 4) * Q⁻¹ := by linarith
  -- the near and mixed thresholds
  have hQ9 : 48 * C₁ ≤ Q ^ 9 := by
    refine h3.trans ?_
    calc N ^ (9 * ε / 2) = (N ^ (ε / 2)) ^ (9 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
      _ ≤ Q ^ 9 := pow_le_pow_left₀ (by positivity) hQlo 9
  have hB : Scard * (12 * (Q ^ 40)⁻¹) ≤ (1 / 4) * Q⁻¹ := by
    have h1' : Scard * (12 * (Q ^ 40)⁻¹) ≤ C₁ * Q ^ 30 * (12 * (Q ^ 40)⁻¹) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    have heq : C₁ * Q ^ 30 * (12 * (Q ^ 40)⁻¹) = (12 * C₁) * (Q ^ 9)⁻¹ * Q⁻¹ := by
      field_simp
    have h2' : (12 * C₁) * (Q ^ 9)⁻¹ ≤ 1 / 4 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      linarith
    calc Scard * (12 * (Q ^ 40)⁻¹) ≤ (12 * C₁) * (Q ^ 9)⁻¹ * Q⁻¹ := h1'.trans_eq heq
      _ ≤ (1 / 4) * Q⁻¹ := mul_le_mul_of_nonneg_right h2' (by positivity)
  -- the valuation part
  have hRpos : 0 < N ^ ρ / ℓ := by positivity
  have hR0 : 0 < R := hRpos.trans_le hR
  have hRinv : R⁻¹ ≤ ℓ * N ^ (-ρ) := by
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, ← inv_div]
    exact inv_anti₀ hRpos hR
  have hQpow : Q ^ (72 + 8 * q) ≤ N ^ (ρ / 2) := by
    calc Q ^ (72 + 8 * q) ≤ (N ^ ε) ^ (72 + 8 * q) := pow_le_pow_left₀ hQ0.le hQhi _
      _ = N ^ (ε * (72 + 8 * q)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
      _ ≤ N ^ (ρ / 2) := Real.rpow_le_rpow_of_exponent_le hN1 hεq
  have hW : N ^ (ρ / 2) * (N ^ (ρ / 4) * N ^ α * N ^ (-ρ)) ≤ N ^ (-(ρ / 8)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hC : Scard * (6 * (BV * Bc) / R) ≤ (1 / 4) * Q⁻¹ := by
    have hBB : BV * Bc ≤ (D * N ^ (ρ / 4)) * (2 * Q ^ (41 + 8 * q) * N ^ α) :=
      mul_le_mul hBV hBc hBc0 (by positivity)
    have hfrac : 6 * (BV * Bc) / R ≤
        6 * ((D * N ^ (ρ / 4)) * (2 * Q ^ (41 + 8 * q) * N ^ α)) * (ℓ * N ^ (-ρ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (by linarith) hRinv (by positivity) (by positivity)
    have hstep : Scard * (6 * (BV * Bc) / R) ≤ C₁ * Q ^ 30 *
        (6 * ((D * N ^ (ρ / 4)) * (2 * Q ^ (41 + 8 * q) * N ^ α)) * (ℓ * N ^ (-ρ))) :=
      mul_le_mul hS hfrac (by positivity) (by positivity)
    have heq : C₁ * Q ^ 30 *
        (6 * ((D * N ^ (ρ / 4)) * (2 * Q ^ (41 + 8 * q) * N ^ α)) * (ℓ * N ^ (-ρ))) =
        (12 * C₁ * D * ℓ) * (Q ^ (72 + 8 * q) * (N ^ (ρ / 4) * N ^ α * N ^ (-ρ))) * Q⁻¹ := by
      have : Q ^ (72 + 8 * q) = Q ^ 30 * Q ^ (41 + 8 * q) * Q := by
        rw [← pow_add, ← pow_succ]; congr 1; ring
      rw [this]
      field_simp
      ring
    have hW' : Q ^ (72 + 8 * q) * (N ^ (ρ / 4) * N ^ α * N ^ (-ρ)) ≤ N ^ (-(ρ / 8)) :=
      (mul_le_mul_of_nonneg_right hQpow (by positivity)).trans hW
    have hfin : (12 * C₁ * D * ℓ) * (Q ^ (72 + 8 * q) * (N ^ (ρ / 4) * N ^ α * N ^ (-ρ))) ≤
        1 / 4 := by
      have := mul_le_mul_of_nonneg_left hW' (by positivity : (0 : ℝ) ≤ 12 * C₁ * D * ℓ)
      linarith
    calc Scard * (6 * (BV * Bc) / R) ≤ _ := hstep.trans_eq heq
      _ ≤ (1 / 4) * Q⁻¹ := mul_le_mul_of_nonneg_right hfin (by positivity)
  have hsum : E / Z + Scard * (12 * (Q ^ 40)⁻¹ + 6 * (BV * Bc) / R) =
      E / Z + Scard * (12 * (Q ^ 40)⁻¹) + Scard * (6 * (BV * Bc) / R) := by ring
  rw [hsum, one_div]
  have : (0 : ℝ) ≤ Q⁻¹ := by positivity
  linarith

/-- The four lower bounds of `dil_pure_numeric_at` hold for all large `N`. -/
theorem dil_pure_numeric_eventually {ε ρ C₁ D ℓ : ℝ} {s : ℕ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hs : 1 ≤ s) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hℓ : 0 < ℓ) :
    ∀ᶠ N : ℝ in atTop, 16 ≤ N ∧ ℓ * N ^ (-(ρ / (8 * s))) ≤ 1 / 8 ∧
      48 * C₁ ≤ N ^ (9 * ε / 2) ∧ 48 * C₁ * D * ℓ * N ^ (-(ρ / 8)) ≤ 1 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have e1 := (tendsto_order.1 (tendsto_rpow_neg_atTop (by positivity : 0 < ρ / (8 * s)))).2
    (1 / (8 * ℓ)) (by positivity)
  have e3 := (tendsto_rpow_atTop (by positivity : 0 < 9 * ε / 2)).eventually
    (eventually_ge_atTop (48 * C₁))
  have e4 := (tendsto_order.1 (tendsto_rpow_neg_atTop (by positivity : 0 < ρ / 8))).2
    (1 / (48 * C₁ * D * ℓ + 1)) (by positivity)
  filter_upwards [eventually_ge_atTop (16 : ℝ), e1, e3, e4] with N hN h1 h3 h4
  refine ⟨hN, ?_, h3, ?_⟩
  · have := mul_le_mul_of_nonneg_left h1.le hℓ.le
    calc ℓ * N ^ (-(ρ / (8 * s))) ≤ ℓ * (1 / (8 * ℓ)) := this
      _ = 1 / 8 := by field_simp
  · have hK : 0 ≤ 48 * C₁ * D * ℓ := by positivity
    have := mul_le_mul_of_nonneg_left h4.le hK
    calc 48 * C₁ * D * ℓ * N ^ (-(ρ / 8)) ≤ 48 * C₁ * D * ℓ * (1 / (48 * C₁ * D * ℓ + 1)) := this
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith

/-- `Q^{⌈α log_Q N⌉} ≤ Q N^α`. -/
theorem dil_ceilingHeight_pow_le {Q : ℕ} (hQ : 2 ≤ Q) {N α : ℝ} (hN : 1 ≤ N) (hα : 0 ≤ α) :
    (Q : ℝ) ^ TestGeometry.ceilingHeight Q N α ≤ (Q : ℝ) * N ^ α := by
  have hQR : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hN0 : 0 < N := by linarith
  have hlog : 0 ≤ Real.logb (Q : ℝ) N := Real.logb_nonneg hQR hN
  have hc : (TestGeometry.ceilingHeight Q N α : ℝ) ≤ α * Real.logb (Q : ℝ) N + 1 := by
    unfold TestGeometry.ceilingHeight
    exact (Nat.ceil_lt_add_one (mul_nonneg hα hlog)).le
  calc (Q : ℝ) ^ TestGeometry.ceilingHeight Q N α
      = (Q : ℝ) ^ ((TestGeometry.ceilingHeight Q N α : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (Q : ℝ) ^ (α * Real.logb (Q : ℝ) N + 1) := Real.rpow_le_rpow_of_exponent_le hQR.le hc
    _ = (Q : ℝ) * N ^ α := by
        rw [Real.rpow_add hQ0, Real.rpow_one, mul_comm α, Real.rpow_mul hQ0.le,
          Real.rpow_logb hQ0 hQR.ne' hN0]
        ring

/-- The number of tests: `17(2Q^{30}+1) + t(H+1)(2Q^8+1)^2 ≤ (51 + 9t(H+1)) Q^{30}`. -/
theorem dil_test_count_le {Q t H : ℝ} (hQ : 1 ≤ Q) (ht : 0 ≤ t) (hH : 0 ≤ H) :
    17 * (2 * Q ^ 30 + 1) + t * (H + 1) * (2 * Q ^ 8 + 1) ^ 2 ≤
      (51 + 9 * t * (H + 1)) * Q ^ 30 := by
  have h30 : 1 ≤ Q ^ 30 := one_le_pow₀ hQ
  have h8 : 1 ≤ Q ^ 8 := one_le_pow₀ hQ
  have h16 : Q ^ 16 ≤ Q ^ 30 := pow_le_pow_right₀ hQ (by norm_num)
  have hsq : (2 * Q ^ 8 + 1) ^ 2 ≤ 9 * Q ^ 30 := by
    have : (2 * Q ^ 8 + 1) ^ 2 ≤ (3 * Q ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h' : (3 * Q ^ 8) ^ 2 = 9 * Q ^ 16 := by ring
    linarith
  have htH : 0 ≤ t * (H + 1) := by positivity
  have := mul_le_mul_of_nonneg_left hsq htH
  nlinarith

/-- `ℓ^{v_ℓ(y^k)} ≤ (ℓ^{v_ℓ(y)})^k`. -/
theorem dil_pow_padicValInt_pow_le {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {y : ℤ} (hy : y ≠ 0) (k : ℕ) :
    (ℓ : ℝ) ^ padicValInt ℓ (y ^ k) ≤ ((ℓ : ℝ) ^ padicValInt ℓ y) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, dil_pow_padicValInt_mul (pow_ne_zero _ hy) hy, pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

/-- Paper: "the denominator of `G(x)/R_0`" outside the excluded outer samples: for
`y ≥ 1` not divisible by `ℓ^j`, the `ℓ`-part of `V = s A y^{s-1}` is at most
`s A (ℓ^j)^{s-1}`. -/
theorem dil_slope_valuation_le {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {a y : ℤ} (ha : 0 < a) (hy : y ≠ 0)
    (j k : ℕ) (hj : ¬ ((ℓ ^ j : ℕ) : ℤ) ∣ y) :
    a * y ^ k ≠ 0 ∧ (ℓ : ℝ) ^ padicValInt ℓ (a * y ^ k) ≤ (a : ℝ) * (((ℓ ^ j : ℕ) : ℝ)) ^ k := by
  have ha0 : a ≠ 0 := ha.ne'
  refine ⟨mul_ne_zero ha0 (pow_ne_zero _ hy), ?_⟩
  rw [dil_pow_padicValInt_mul ha0 (pow_ne_zero _ hy)]
  have h1 : (ℓ : ℝ) ^ padicValInt ℓ a ≤ (a : ℝ) := by
    have := dil_pow_padicValInt_le (ℓ := ℓ) ha0
    rwa [abs_of_pos (by exact_mod_cast ha)] at this
  have hv : padicValInt ℓ y < j := by
    by_contra hge
    push Not at hge
    apply hj
    push_cast
    exact (pow_dvd_pow _ hge).trans (padicValInt_dvd y)
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.one_lt.le
  have h2 : (ℓ : ℝ) ^ padicValInt ℓ (y ^ k) ≤ (((ℓ ^ j : ℕ) : ℝ)) ^ k := by
    refine (dil_pow_padicValInt_pow_le hy k).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    exact pow_le_pow_right₀ hℓ1 hv.le
  exact mul_le_mul h1 h2 (by positivity) (by exact_mod_cast ha.le)

/-- `(ℓ^j)^{s-1} ≤ N^{ρ/4}` for `ℓ^j ≤ N^{ρ/(4s)}`. -/
theorem dil_pow_sub_one_le {L N ρ : ℝ} {s : ℕ} (hs : 1 ≤ s) (hL : 0 ≤ L) (hN : 1 ≤ N)
    (hρ : 0 ≤ ρ) (hLN : L ≤ N ^ (ρ / (4 * s))) : L ^ (s - 1) ≤ N ^ (ρ / 4) := by
  have hN0 : 0 < N := by linarith
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  calc L ^ (s - 1) ≤ (N ^ (ρ / (4 * s))) ^ (s - 1) := pow_le_pow_left₀ hL hLN _
    _ = N ^ (ρ / (4 * s) * ((s - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    _ ≤ N ^ (ρ / 4) := by
        apply Real.rpow_le_rpow_of_exponent_le hN
        rw [Nat.cast_sub hs, Nat.cast_one]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

/-- `⌊N^2⌋ ≥ N^2/2` for `N ≥ 2`. -/
theorem dil_outer_length_ge {N : ℝ} (hN : 2 ≤ N) : N ^ 2 / 2 ≤ (localOuterLength N : ℝ) := by
  unfold localOuterLength
  have h0 : 0 ≤ Int.floor (N ^ 2) := Int.floor_nonneg.mpr (by positivity)
  have h1 : ((Int.floor (N ^ 2)).toNat : ℝ) = (Int.floor (N ^ 2) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [h1]
  have := Int.sub_one_lt_floor (N ^ 2)
  nlinarith

/-- Paper: the excluded outer samples. With `E = ⌊Z/ℓ^j⌋ + 1` and `ℓ^j ≥ N^{ρ/(4s)}/ℓ`,
`E/Z ≤ ℓ N^{-ρ/(4s)} + 1/Z`. -/
theorem dil_exceptional_fraction_le {Z m : ℕ} (hZ : 0 < Z) (hm : 0 < m) {ℓ N γ : ℝ}
    (hℓ : 0 < ℓ) (hN : 0 < N) (hmN : N ^ γ / ℓ ≤ (m : ℝ)) :
    (((Z / m : ℕ) : ℝ) + 1) / (Z : ℝ) ≤ ℓ * N ^ (-γ) + 1 / (Z : ℝ) := by
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv : ((Z / m : ℕ) : ℝ) ≤ (Z : ℝ) / m := Nat.cast_div_le
  rw [add_div]
  have h1 : ((Z / m : ℕ) : ℝ) / Z ≤ 1 / (m : ℝ) := by
    rw [div_le_iff₀ hZR]
    calc ((Z / m : ℕ) : ℝ) ≤ (Z : ℝ) / m := hdiv
      _ = 1 / (m : ℝ) * Z := by ring
  have h2 : 1 / (m : ℝ) ≤ ℓ * N ^ (-γ) := by
    rw [Real.rpow_neg hN.le, ← div_eq_mul_inv, one_div, ← inv_div]
    exact inv_anti₀ (by positivity) hmN
  linarith

/-- The ceiling heights are monotone in the exponent. -/
theorem dil_ceilingHeight_mono {Q : ℕ} (hQ : 2 ≤ Q) {N a b : ℝ} (hN : 1 ≤ N) (hab : a ≤ b) :
    TestGeometry.ceilingHeight Q N a ≤ TestGeometry.ceilingHeight Q N b := by
  unfold TestGeometry.ceilingHeight
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right hab
    (Real.logb_nonneg (by exact_mod_cast (show 1 < Q by omega)) hN)

/-- The bottom exponents `1/10 + α` and `2sρ` are at most one. -/
theorem dil_bottomExponent_le_one {ι : Type*} (star : ι) {s : ℕ} (hs : 2 ≤ s) {lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (a : ι) :
    TestGeometry.bottomExponent star s (TestGeometry.testRho s lam)
      (TestGeometry.testAlpha s lam) (1 / 10) a ≤ 1 := by
  have hrho := TestGeometry.testRho_pos hs hlam
  have hsmall := TestGeometry.testRho_small hs hlam hlam1
  have halpha := (TestGeometry.testAlpha_bounds hs hlam hlam1).2
  have hid := TestGeometry.testRho_identity hs lam
  unfold TestGeometry.bottomExponent
  split_ifs
  · linarith
  · nlinarith

/-- Paper: "If `U' > 2N^{2υ}T_*` the target dominates" with multiplier one: the size
condition `Q^8 Q^c < R_0` for the foreign mixed tests. -/
theorem dil_pure_size {Q Yc R N ε α ρ ℓ : ℝ} {s : ℕ} (hQ1 : 1 ≤ Q) (hQhi : Q ≤ N ^ ε)
    (hN1 : 1 ≤ N) (hYc : Yc ≤ Q * N ^ α) (hR : N ^ ρ / ℓ ≤ R) (hℓ : 0 < ℓ)
    (h1 : ℓ * N ^ (-(ρ / (8 * s))) ≤ 1 / 8) (hexp : 9 * ε + α - ρ ≤ -(ρ / (8 * s))) :
    Q ^ 8 * Yc < R := by
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < Q := by linarith
  have h9 : Q ^ 8 * Yc ≤ N ^ (9 * ε + α) := by
    calc Q ^ 8 * Yc ≤ Q ^ 8 * (Q * N ^ α) := mul_le_mul_of_nonneg_left hYc (by positivity)
      _ = Q ^ 9 * N ^ α := by ring
      _ ≤ (N ^ ε) ^ 9 * N ^ α := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hQ0.le hQhi 9) (by positivity)
      _ = N ^ (9 * ε + α) := by
          rw [Real.rpow_add hN0, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
          congr 2; push_cast; ring
  have hlt : ℓ * N ^ (9 * ε + α) < N ^ ρ := by
    have hsplit : N ^ (9 * ε + α) = N ^ (9 * ε + α - ρ) * N ^ ρ := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hle : N ^ (9 * ε + α - ρ) ≤ N ^ (-(ρ / (8 * s))) :=
      Real.rpow_le_rpow_of_exponent_le hN1 hexp
    have hNρ : 0 < N ^ ρ := by positivity
    rw [hsplit, ← mul_assoc]
    have : ℓ * N ^ (9 * ε + α - ρ) ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hle hℓ.le).trans h1
    nlinarith
  have hlt' : N ^ (9 * ε + α) < N ^ ρ / ℓ := by
    rw [lt_div_iff₀ hℓ]; linarith
  linarith

/-- Paper: "The translation costs `O(...)/X`": the shifts `x + d_0 t ≤ Z + M_0 T` cost at
most `4 X^{-1/2}`. -/
theorem dil_pure_translation_cost {Z T M : ℕ} {N X mc : ℝ} (hmc : 0 ≤ mc) (hN1 : 1 ≤ N)
    (hX : 0 < X) (hZ : (Z : ℝ) ≤ N ^ (2 : ℝ)) (hT : (T : ℝ) ≤ N) (hM : (M : ℝ) ≤ N ^ mc)
    (hNX : N ^ (mc + 2) ≤ X ^ (1 / 2 : ℝ)) :
    2 * ((Z + M * T : ℕ) : ℝ) / X ≤ 4 * X ^ (-(1 / 2 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hH : ((Z + M * T : ℕ) : ℝ) ≤ 2 * N ^ (mc + 2) := by
    push_cast
    have h1 : (Z : ℝ) ≤ N ^ (mc + 2) :=
      hZ.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have h2 : (M : ℝ) * T ≤ N ^ mc * N := mul_le_mul hM hT (Nat.cast_nonneg _) (by positivity)
    have h3 : N ^ mc * N ≤ N ^ (mc + 2) := by
      rw [← Real.rpow_add_one hN0.ne']
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith
  have hXexp : X ^ (1 / 2 : ℝ) / X = X ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_sub_one hX.ne']; norm_num
  calc 2 * ((Z + M * T : ℕ) : ℝ) / X ≤ 2 * (2 * X ^ (1 / 2 : ℝ)) / X := by
        gcongr
        linarith
    _ = 4 * (X ^ (1 / 2 : ℝ) / X) := by ring
    _ = 4 * X ^ (-(1 / 2 : ℝ)) := by rw [hXexp]

end GelfondSarnak.AutomaticOrbits
