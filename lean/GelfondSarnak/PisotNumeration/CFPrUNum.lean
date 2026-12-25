import GelfondSarnak.PisotNumeration.CFOrbOrbit

/-!
# The numerical bounds of the prime evaluation

Paper, Theorem `c:finite-state-primes`, proof: the bookkeeping of the errors.

* `cfprU_num_block`: on a dyadic block `[Y, 2Y)`, `√X ≤ Y ≤ X`, the error `2 log X · #bad +
  m(E₁ + T E₂)` of one block (with the counts of Lemma `c:marker-failure` and the errors of
  Lemmas `c:table-modes` at the scale `2Y` and `a:grh-progression` at the scale `X`) is
  `αY + β₀`;
* `cfprU_num_err`, `cfprU_num_count`: after the dyadic assembly, both errors are
  `K(X log(2X) H^{−c₂} + X^{1−δ/4})`, if `H^{1+C''}, HT, H ≤ X^{δ/8}` and
  `(1 + log 4X)^2 ≤ C_A X^{δ/8}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

/-- Paper: c:finite-state-primes (proof): the error of one dyadic block. -/
theorem cfprU_num_block {X Y H Cm c₀ c₁ KT η₀ CG ρ Ec Fc : ℝ} {Cn C'' T m : ℕ}
    (hX : 4 ≤ X) (hY : Real.sqrt X ≤ Y) (hYX : Y ≤ X) (hH : 1 ≤ H) (hCm : 0 ≤ Cm)
    (hKT : 0 ≤ KT) (hη₀ : 0 < η₀) (hCG : 0 ≤ CG) (hm : (m : ℝ) ≤ Cm * H)
    (hE : Ec ≤ Cm * (Y * H ^ (-c₁) + H)) (hF : Fc ≤ Cm * Y * H ^ (-c₀)) :
    2 * Real.log X * (Ec + Fc) + m * (KT * (2 * Y) * Real.log (2 * (2 * Y)) *
        (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)) +
          (T : ℝ) * (CG * X ^ (1 - ρ))) ≤
      (2 * Real.log X * Cm * (H ^ (-c₀) + H ^ (-c₁)) +
          2 * Cm * H * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ))) * Y +
        (2 * Real.log X * Cm * H + 2 * Cm * H * KT * Real.log (2 * (2 * X)) *
          H ^ ((C'' : ℕ) : ℝ) * X ^ (1 - η₀ / 2) + Cm * H * T * (CG * X ^ (1 - ρ))) := by
  have hX0 : 0 < X := by linarith
  have hsq1 : 1 ≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hY0 : 0 < Y := by linarith
  have hH0 : 0 < H := by linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlY0 : 0 ≤ Real.log (2 * (2 * Y)) := Real.log_nonneg (by linarith)
  have hlYX : Real.log (2 * (2 * Y)) ≤ Real.log (2 * (2 * X)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hA0 : 0 ≤ H ^ (-(6 * Cn : ℝ)) := by positivity
  have hB0 : 0 ≤ H ^ ((C'' : ℕ) : ℝ) := by positivity
  have hQ0 : 0 ≤ (2 * Y) ^ (-η₀) := by positivity
  have hQR : (2 * Y) ^ (-η₀) ≤ X ^ (-η₀ / 2) := by
    calc (2 * Y) ^ (-η₀) ≤ (Real.sqrt X) ^ (-η₀) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      _ = X ^ (-η₀ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]; ring_nf
  have hXR : X * X ^ (-η₀ / 2) = X ^ (1 - η₀ / 2) := by
    rw [show -η₀ / 2 = -(η₀ / 2) by ring, cfOrb_mul_rpow_neg hX0]
  -- the bad inputs
  have h1 : 2 * Real.log X * (Ec + Fc) ≤
      2 * Real.log X * Cm * (H ^ (-c₀) + H ^ (-c₁)) * Y + 2 * Real.log X * Cm * H := by
    have := mul_le_mul_of_nonneg_left (add_le_add hE hF) (by positivity : 0 ≤ 2 * Real.log X)
    nlinarith
  -- the table-modes error
  have hE₁ : KT * (2 * Y) * Real.log (2 * (2 * Y)) *
      (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)) ≤
      2 * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ)) * Y +
        2 * KT * Real.log (2 * (2 * X)) * H ^ ((C'' : ℕ) : ℝ) * X ^ (1 - η₀ / 2) := by
    have a1 : KT * (2 * Y) * Real.log (2 * (2 * Y)) * H ^ (-(6 * Cn : ℝ)) ≤
        KT * (2 * Y) * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ)) := by
      gcongr
    have a2 : KT * (2 * Y) * Real.log (2 * (2 * Y)) * H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀) ≤
        KT * (2 * X) * Real.log (2 * (2 * X)) * H ^ ((C'' : ℕ) : ℝ) * X ^ (-η₀ / 2) := by
      gcongr
      all_goals first | assumption | (repeat' apply mul_nonneg) <;> first | assumption | linarith
    have e : KT * (2 * X) * Real.log (2 * (2 * X)) * H ^ ((C'' : ℕ) : ℝ) * X ^ (-η₀ / 2) =
        2 * KT * Real.log (2 * (2 * X)) * H ^ ((C'' : ℕ) : ℝ) * (X * X ^ (-η₀ / 2)) := by ring
    rw [hXR] at e
    nlinarith
  have hE0 : 0 ≤ KT * (2 * Y) * Real.log (2 * (2 * Y)) *
      (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)) +
        (T : ℝ) * (CG * X ^ (1 - ρ)) := by
    have : 0 ≤ X ^ (1 - ρ) := by positivity
    have : 0 ≤ KT * (2 * Y) := mul_nonneg hKT (by linarith)
    have : 0 ≤ (T : ℝ) * (CG * X ^ (1 - ρ)) := by positivity
    have : 0 ≤ KT * (2 * Y) * Real.log (2 * (2 * Y)) *
        (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)) := by positivity
    linarith
  have h2 : (m : ℝ) * (KT * (2 * Y) * Real.log (2 * (2 * Y)) *
      (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)) +
        (T : ℝ) * (CG * X ^ (1 - ρ))) ≤
      Cm * H * (2 * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ)) * Y +
        2 * KT * Real.log (2 * (2 * X)) * H ^ ((C'' : ℕ) : ℝ) * X ^ (1 - η₀ / 2) +
          (T : ℝ) * (CG * X ^ (1 - ρ))) := by
    refine (mul_le_mul_of_nonneg_right hm hE0).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : Cm * H * (2 * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ)) * Y +
        2 * KT * Real.log (2 * (2 * X)) * H ^ ((C'' : ℕ) : ℝ) * X ^ (1 - η₀ / 2) +
          (T : ℝ) * (CG * X ^ (1 - ρ))) =
      2 * Cm * H * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ)) * Y +
        (2 * Cm * H * KT * Real.log (2 * (2 * X)) * H ^ ((C'' : ℕ) : ℝ) * X ^ (1 - η₀ / 2) +
          Cm * H * T * (CG * X ^ (1 - ρ))) := by ring
  rw [e] at h2
  nlinarith

/-- The block constants after the dyadic assembly, in terms of atoms. -/
theorem cfprU_num_t3 {ℓ lX L4 H Hc T Cm KT CG CA J1 a Xa Xb Xd Z : ℝ}
    (hℓ : 1 ≤ ℓ) (hlX0 : 0 ≤ lX) (hlX : lX ≤ ℓ) (hL40 : 0 ≤ L4) (hL4 : L4 ≤ ℓ) (hH0 : 0 ≤ H)
    (hHc0 : 0 ≤ Hc) (hT0 : 0 ≤ T) (hCm : 0 ≤ Cm) (hKT : 0 ≤ KT) (hCG : 0 ≤ CG) (hCA : 0 ≤ CA)
    (hJ : J1 ≤ 2 * ℓ) (hHa : H ≤ a) (hHca : H * Hc ≤ a) (hHTa : H * T ≤ a)
    (hXa0 : 0 ≤ Xa) (hXb0 : 0 ≤ Xb) (hXa : Xa ≤ Xd) (hXb : Xb ≤ Xd) (hlog : ℓ ^ 2 ≤ CA * a)
    (haa : a * a ≤ Z) (haad : a * a * Xd ≤ Z) :
    J1 * (2 * lX * Cm * H + 2 * Cm * H * KT * L4 * Hc * Xa + Cm * H * T * (CG * Xb)) ≤
      2 * CA * (2 * Cm + 2 * Cm * KT + Cm * CG) * Z := by
  have ha0 : 0 ≤ a := hH0.trans hHa
  have hXd0 : 0 ≤ Xd := hXa0.trans hXa
  have c1 : 2 * lX * Cm * H ≤ ℓ * (2 * Cm * a) := by
    calc 2 * lX * Cm * H ≤ 2 * ℓ * Cm * a := by
          gcongr
      _ = ℓ * (2 * Cm * a) := by ring
  have c2 : 2 * Cm * H * KT * L4 * Hc * Xa ≤ ℓ * (2 * Cm * KT * a * Xd) := by
    calc 2 * Cm * H * KT * L4 * Hc * Xa = 2 * Cm * KT * L4 * (H * Hc) * Xa := by ring
      _ ≤ 2 * Cm * KT * ℓ * a * Xd := by
          gcongr
      _ = ℓ * (2 * Cm * KT * a * Xd) := by ring
  have c3 : Cm * H * T * (CG * Xb) ≤ ℓ * (Cm * CG * a * Xd) := by
    have h1 : Cm * H * T * (CG * Xb) ≤ Cm * CG * a * Xd := by
      calc Cm * H * T * (CG * Xb) = Cm * CG * (H * T) * Xb := by ring
        _ ≤ Cm * CG * a * Xd := by
            gcongr
    have h2 : 0 ≤ Cm * CG * a * Xd := by
      apply mul_nonneg (mul_nonneg (mul_nonneg hCm hCG) ha0) hXd0
    exact h1.trans (le_mul_of_one_le_left h2 hℓ)
  set Sm := 2 * Cm * a + 2 * Cm * KT * a * Xd + Cm * CG * a * Xd with hSm
  have hS0 : 0 ≤ Sm := by
    have p1 : 0 ≤ Cm * a := mul_nonneg hCm ha0
    have p2 : 0 ≤ Cm * KT * a * Xd := mul_nonneg (mul_nonneg (mul_nonneg hCm hKT) ha0) hXd0
    have p3 : 0 ≤ Cm * CG * a * Xd := mul_nonneg (mul_nonneg (mul_nonneg hCm hCG) ha0) hXd0
    rw [hSm]; linarith
  have hin : 2 * lX * Cm * H + 2 * Cm * H * KT * L4 * Hc * Xa + Cm * H * T * (CG * Xb) ≤
      ℓ * Sm := by rw [hSm, mul_add, mul_add]; linarith
  have hin0 : 0 ≤ 2 * lX * Cm * H + 2 * Cm * H * KT * L4 * Hc * Xa + Cm * H * T * (CG * Xb) := by
    have q1 : 0 ≤ lX * Cm * H := mul_nonneg (mul_nonneg hlX0 hCm) hH0
    have q2 : 0 ≤ Cm * H * KT * L4 * Hc * Xa := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hCm hH0) hKT) hL40) hHc0) hXa0
    have q3 : 0 ≤ Cm * H * T * (CG * Xb) := mul_nonneg (mul_nonneg (mul_nonneg hCm hH0) hT0)
      (mul_nonneg hCG hXb0)
    linarith
  have d1 : J1 * (2 * lX * Cm * H + 2 * Cm * H * KT * L4 * Hc * Xa + Cm * H * T * (CG * Xb)) ≤
      2 * ℓ ^ 2 * Sm := by
    have h := mul_le_mul hJ hin hin0 (by linarith)
    have e : 2 * ℓ * (ℓ * Sm) = 2 * ℓ ^ 2 * Sm := by ring
    linarith
  have d2 : 2 * ℓ ^ 2 * Sm ≤ 2 * (CA * a) * Sm := by
    have := mul_le_mul_of_nonneg_right hlog hS0
    linarith
  have e : 2 * (CA * a) * Sm =
      2 * CA * (2 * Cm * (a * a) + (2 * Cm * KT + Cm * CG) * (a * a * Xd)) := by
    rw [hSm]; ring
  have hK : 0 ≤ 2 * Cm * KT + Cm * CG := by
    have := mul_nonneg hCm hKT; have := mul_nonneg hCm hCG; linarith
  have g : 2 * Cm * (a * a) + (2 * Cm * KT + Cm * CG) * (a * a * Xd) ≤
      (2 * Cm + 2 * Cm * KT + Cm * CG) * Z := by
    have h1 := mul_le_mul_of_nonneg_left haa (by linarith : (0 : ℝ) ≤ 2 * Cm)
    have h2 := mul_le_mul_of_nonneg_left haad hK
    calc 2 * Cm * (a * a) + (2 * Cm * KT + Cm * CG) * (a * a * Xd) ≤
        2 * Cm * Z + (2 * Cm * KT + Cm * CG) * Z := add_le_add h1 h2
      _ = (2 * Cm + 2 * Cm * KT + Cm * CG) * Z := by ring
  calc J1 * (2 * lX * Cm * H + 2 * Cm * H * KT * L4 * Hc * Xa + Cm * H * T * (CG * Xb)) ≤
      2 * ℓ ^ 2 * Sm := d1
    _ ≤ 2 * (CA * a) * Sm := d2
    _ = 2 * CA * (2 * Cm * (a * a) + (2 * Cm * KT + Cm * CG) * (a * a * Xd)) := e
    _ ≤ 2 * CA * ((2 * Cm + 2 * Cm * KT + Cm * CG) * Z) :=
        mul_le_mul_of_nonneg_left g (by linarith)
    _ = 2 * CA * (2 * Cm + 2 * Cm * KT + Cm * CG) * Z := by ring

/-- Paper: c:finite-state-primes (proof): the total error after the dyadic assembly. -/
theorem cfprU_num_err {X H Cm c₀ c₁ c₂ KT η₀ CG ρ δ CA J1 : ℝ} {Cn C'' T : ℕ}
    (hX : 4 ≤ X) (hH : 1 ≤ H) (hCm : 0 ≤ Cm) (hKT : 0 ≤ KT) (hCG : 0 ≤ CG)
    (hc₂0 : c₂ ≤ c₀) (hc₂1 : c₂ ≤ c₁) (hc₂' : c₂ ≤ 1) (hCn : 1 ≤ Cn)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδρ : δ ≤ ρ) (hδη : δ ≤ η₀ / 2)
    (hHC : H * H ^ ((C'' : ℕ) : ℝ) ≤ X ^ (δ / 8)) (hHT : H * T ≤ X ^ (δ / 8))
    (hH8 : H ≤ X ^ (δ / 8)) (hCA : 0 < CA)
    (hlog : (1 + Real.log (2 * (2 * X))) ^ 2 ≤ CA * X ^ (δ / 8))
    (hJ0 : 0 ≤ J1) (hJ : J1 ≤ 2 * (1 + Real.log (2 * (2 * X)))) :
    (4 * Real.sqrt X + 1) * Real.log X +
        (2 * Real.log X * Cm * (H ^ (-c₀) + H ^ (-c₁)) +
          2 * Cm * H * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ))) * (2 * X) +
        J1 * (2 * Real.log X * Cm * H + 2 * Cm * H * KT * Real.log (2 * (2 * X)) *
          H ^ ((C'' : ℕ) : ℝ) * X ^ (1 - η₀ / 2) + Cm * H * T * (CG * X ^ (1 - ρ))) ≤
      (5 * CA + 8 * Cm + 8 * Cm * KT + 2 * CA * (2 * Cm + 2 * Cm * KT + Cm * CG)) *
        (X * Real.log (2 * X) * H ^ (-c₂) + X ^ (1 - δ / 4)) := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hH0 : 0 < H := by linarith
  set ℓ := 1 + Real.log (2 * (2 * X)) with hℓ
  have hl4 : 0 ≤ Real.log (2 * (2 * X)) := Real.log_nonneg (by linarith)
  have hlX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlXl : Real.log X ≤ ℓ := by
    have := Real.log_le_log hX0 (by linarith : X ≤ 2 * (2 * X)); linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ2 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hl2X : 1 ≤ Real.log (2 * X) := cterm_one_le_log_two_mul (by linarith)
  have hlXl2 : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX0 (by linarith)
  have hl42 : Real.log (2 * (2 * X)) ≤ 2 * Real.log (2 * X) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hHc : ∀ c, c₂ ≤ c → H ^ (-c) ≤ H ^ (-c₂) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hH6 : H * H ^ (-(6 * Cn : ℝ)) ≤ H ^ (-c₂) := by
    have e : H * H ^ (-(6 * Cn : ℝ)) = H ^ (1 + -(6 * Cn : ℝ)) := by
      rw [Real.rpow_add hH0, Real.rpow_one]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le hH ?_
    have : (1 : ℝ) ≤ Cn := by exact_mod_cast hCn
    linarith
  have hXmono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hX1 h
  have hXadd : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  have hc₂pos : 0 ≤ H ^ (-c₂) := by positivity
  -- (1) the initial range
  have t1 : (4 * Real.sqrt X + 1) * Real.log X ≤ 5 * CA * X ^ (1 - δ / 4) := by
    have hsq1 : 1 ≤ Real.sqrt X := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hX1
    have h2 : Real.log X ≤ CA * X ^ (δ / 8) := (hlXl.trans hℓ2).trans hlog
    have a1 : (4 * Real.sqrt X + 1) * Real.log X ≤ (5 * Real.sqrt X) * (CA * X ^ (δ / 8)) :=
      mul_le_mul (by linarith) h2 hlX0 (by positivity)
    have a3 : Real.sqrt X * X ^ (δ / 8) ≤ X ^ (1 - δ / 4) := by
      rw [Real.sqrt_eq_rpow, hXadd]; exact hXmono _ _ (by linarith)
    have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 5 * CA)
    nlinarith
  -- (2) the proportional part
  have t2 : (2 * Real.log X * Cm * (H ^ (-c₀) + H ^ (-c₁)) +
      2 * Cm * H * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ))) * (2 * X) ≤
      (8 * Cm + 8 * Cm * KT) * (X * Real.log (2 * X) * H ^ (-c₂)) := by
    have hsum : H ^ (-c₀) + H ^ (-c₁) ≤ 2 * H ^ (-c₂) := by
      linarith [hHc c₀ hc₂0, hHc c₁ hc₂1]
    have hs0 : 0 ≤ H ^ (-c₀) + H ^ (-c₁) := by positivity
    have b1 : 2 * Real.log X * Cm * (H ^ (-c₀) + H ^ (-c₁)) ≤
        2 * Real.log (2 * X) * Cm * (2 * H ^ (-c₂)) := by
      gcongr
    have b2 : 2 * Cm * KT * Real.log (2 * (2 * X)) * (H * H ^ (-(6 * Cn : ℝ))) ≤
        2 * Cm * KT * (2 * Real.log (2 * X)) * H ^ (-c₂) := by
      gcongr
    have e : 2 * Cm * H * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ)) =
        2 * Cm * KT * Real.log (2 * (2 * X)) * (H * H ^ (-(6 * Cn : ℝ))) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right (add_le_add b1 b2) (by linarith : (0 : ℝ) ≤ 2 * X)
    nlinarith
  -- (3) the block constants
  have t3 := cfprU_num_t3 (ℓ := ℓ) (lX := Real.log X) (L4 := Real.log (2 * (2 * X))) (H := H)
    (Hc := H ^ ((C'' : ℕ) : ℝ)) (T := (T : ℝ)) (Cm := Cm) (KT := KT) (CG := CG) (CA := CA)
    (J1 := J1) (a := X ^ (δ / 8)) (Xa := X ^ (1 - η₀ / 2)) (Xb := X ^ (1 - ρ))
    (Xd := X ^ (1 - δ)) (Z := X ^ (1 - δ / 4)) hℓ1 hlX0 hlXl hl4 (by linarith) hH0.le
    (by positivity) (Nat.cast_nonneg _) hCm hKT hCG hCA.le (by linarith) hH8 hHC hHT
    (by positivity) (by positivity) (hXmono _ _ (by linarith)) (hXmono _ _ (by linarith)) hlog
    (by rw [hXadd]; exact hXmono _ _ (by linarith))
    (by rw [hXadd, hXadd]; exact hXmono _ _ (by linarith))
  have hXlH : 0 ≤ X * Real.log (2 * X) * H ^ (-c₂) := by
    have : 0 ≤ Real.log (2 * X) := by linarith
    positivity
  have hX4 : 0 ≤ X ^ (1 - δ / 4) := by positivity
  have hK1 : 0 ≤ 8 * Cm + 8 * Cm * KT := by have := mul_nonneg hCm hKT; linarith
  have hK2 : 0 ≤ 2 * CA * (2 * Cm + 2 * Cm * KT + Cm * CG) := by
    have := mul_nonneg hCm hKT; have := mul_nonneg hCm hCG
    have : 0 ≤ 2 * Cm + 2 * Cm * KT + Cm * CG := by linarith
    positivity
  set Aq := X * Real.log (2 * X) * H ^ (-c₂) with hAq
  set Bq := X ^ (1 - δ / 4) with hBq
  have key : (5 * CA + 8 * Cm + 8 * Cm * KT + 2 * CA * (2 * Cm + 2 * Cm * KT + Cm * CG)) *
      (Aq + Bq) = 5 * CA * Bq + (8 * Cm + 8 * Cm * KT) * Aq +
        2 * CA * (2 * Cm + 2 * Cm * KT + Cm * CG) * Bq +
        (5 * CA * Aq + (8 * Cm + 8 * Cm * KT) * Bq +
          2 * CA * (2 * Cm + 2 * Cm * KT + Cm * CG) * Aq) := by ring
  rw [key]
  have q1 : 0 ≤ 5 * CA * Aq := mul_nonneg (by linarith) hXlH
  have q2 : 0 ≤ (8 * Cm + 8 * Cm * KT) * Bq := mul_nonneg hK1 hX4
  have q3 : 0 ≤ 2 * CA * (2 * Cm + 2 * Cm * KT + Cm * CG) * Aq := mul_nonneg hK2 hXlH
  linarith

/-- Paper: c:finite-state-primes (proof): the total length defect after the dyadic
assembly. -/
theorem cfprU_num_count {X H Cm c₀ c₁ c₂ δ CA J1 : ℝ}
    (hX : 4 ≤ X) (hH : 1 ≤ H) (hCm : 0 ≤ Cm)
    (hc₂0 : c₂ ≤ c₀) (hc₂1 : c₂ ≤ c₁) (hδ1 : δ ≤ 1)
    (hH8 : H ≤ X ^ (δ / 8)) (hCA : 0 < CA)
    (hlog : (1 + Real.log (2 * (2 * X))) ^ 2 ≤ CA * X ^ (δ / 8))
    (hJ0 : 0 ≤ J1) (hJ : J1 ≤ 2 * (1 + Real.log (2 * (2 * X)))) :
    4 * Real.sqrt X + 1 + Cm * (H ^ (-c₀) + H ^ (-c₁)) * (2 * X) + J1 * (Cm * H) ≤
      (5 + 4 * Cm + 2 * Cm * CA) * (X * Real.log (2 * X) * H ^ (-c₂) + X ^ (1 - δ / 4)) := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hH0 : 0 < H := by linarith
  set ℓ := 1 + Real.log (2 * (2 * X)) with hℓ
  have hl4 : 0 ≤ Real.log (2 * (2 * X)) := Real.log_nonneg (by linarith)
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ2 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hl2X : 1 ≤ Real.log (2 * X) := cterm_one_le_log_two_mul (by linarith)
  have hHc : ∀ c, c₂ ≤ c → H ^ (-c) ≤ H ^ (-c₂) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hXmono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hX1 h
  have hsq : Real.sqrt X ≤ X ^ (1 - δ / 4) := by
    rw [Real.sqrt_eq_rpow]; exact hXmono _ _ (by linarith)
  have hsq1 : 1 ≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hX1
  have t1 : 4 * Real.sqrt X + 1 ≤ 5 * X ^ (1 - δ / 4) := by linarith
  have hc₂pos : 0 ≤ H ^ (-c₂) := by positivity
  have t2 : Cm * (H ^ (-c₀) + H ^ (-c₁)) * (2 * X) ≤ 4 * Cm * (X * Real.log (2 * X) * H ^ (-c₂)) := by
    have a1 : H ^ (-c₀) + H ^ (-c₁) ≤ 2 * H ^ (-c₂) := by linarith [hHc c₀ hc₂0, hHc c₁ hc₂1]
    have a2 : X * H ^ (-c₂) ≤ X * Real.log (2 * X) * H ^ (-c₂) := by
      have : 0 ≤ X * H ^ (-c₂) := by positivity
      nlinarith
    have a3 := mul_le_mul_of_nonneg_left a1 hCm
    have a4 : Cm * (H ^ (-c₀) + H ^ (-c₁)) * (2 * X) ≤ Cm * (2 * H ^ (-c₂)) * (2 * X) :=
      mul_le_mul_of_nonneg_right a3 (by linarith)
    have a5 := mul_le_mul_of_nonneg_left a2 hCm
    nlinarith
  have t3 : J1 * (Cm * H) ≤ 2 * Cm * CA * X ^ (1 - δ / 4) := by
    have a1 : J1 * (Cm * H) ≤ 2 * ℓ ^ 2 * (Cm * X ^ (δ / 8)) := by
      have : Cm * H ≤ Cm * X ^ (δ / 8) := mul_le_mul_of_nonneg_left hH8 hCm
      have h2 : J1 ≤ 2 * ℓ ^ 2 := by linarith
      exact mul_le_mul h2 this (mul_nonneg hCm hH0.le) (by positivity)
    have a2 : 2 * ℓ ^ 2 * (Cm * X ^ (δ / 8)) ≤ 2 * (CA * X ^ (δ / 8)) * (Cm * X ^ (δ / 8)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hCm (by positivity))
    have e : 2 * (CA * X ^ (δ / 8)) * (Cm * X ^ (δ / 8)) =
        2 * Cm * CA * (X ^ (δ / 8) * X ^ (δ / 8)) := by ring
    have e2 : X ^ (δ / 8) * X ^ (δ / 8) = X ^ (δ / 4) := by
      rw [← Real.rpow_add hX0]; ring_nf
    have f : X ^ (δ / 4) ≤ X ^ (1 - δ / 4) := hXmono _ _ (by linarith)
    rw [e2] at e
    have := mul_le_mul_of_nonneg_left f (by positivity : (0 : ℝ) ≤ 2 * Cm * CA)
    linarith
  have hXlH : 0 ≤ X * Real.log (2 * X) * H ^ (-c₂) := by
    have : 0 ≤ Real.log (2 * X) := by linarith
    positivity
  have hX4 : 0 ≤ X ^ (1 - δ / 4) := by positivity
  nlinarith [mul_nonneg hCm hXlH, mul_nonneg hCm hX4, mul_nonneg (mul_nonneg hCm hCA.le) hXlH,
    mul_nonneg (mul_nonneg hCm hCA.le) hX4]

end GelfondSarnak.PisotNumeration
