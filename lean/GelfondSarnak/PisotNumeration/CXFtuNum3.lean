import GelfondSarnak.PisotNumeration.CXFtuNum2

/-!
# The numerical bound of a dyadic block

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
the bound of `cxftu_block_bound` (the failure counts `O(XH^{−c} + Y(H^{−c} + Y^{−c}) + H)`, the
smoothing term `H^{−6C}·|block|` and the main term of the deep and positive pieces) is
`O(X^{1−η}(log X)^A)` on the blocks `√X ≤ Y ≤ X`, `X^{ε/2} ≤ H ≤ X^ε`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

/-- Paper: c:full-automata (quantitative evaluation): the numerical bound of a block. -/
theorem cxftu_block_numeric {X H Y ε η cm c₀P c₀N cC cD cB c₁P Cm₁ Cm₂ CC' CD' CB' cH Cℓ T₀
    Kc L₀ T mP c0 δ Icard Cs : ℝ} {Cn κ EM : ℕ} (hX1 : 1 ≤ X) (hH0 : 0 < H) (hH1 : 1 ≤ H)
    (hwlo : X ^ (ε / 2) ≤ H) (hwhi : H ≤ X ^ ε) (hY0 : 0 < Y) (hYX1 : Real.sqrt X ≤ Y)
    (hYX2 : Y ≤ X) (hcm : 0 < cm) (hη₁ε : ∀ c, cm ≤ c → η ≤ c * ε / 2) (hη₁D : η ≤ cD / 2)
    (hη₁B : η ≤ cB / 2) (hη₁c : η ≤ c0 / 4) (hεη : ε ≤ 1 - η) (hcmP : cm ≤ c₀P)
    (hcmN : cm ≤ c₀N) (hcmC : cm ≤ cC) (hcmD : cm ≤ cD) (hcmB : cm ≤ cB) (hcm1P : cm ≤ c₁P)
    (hcm1 : cm ≤ 1) (hCm₁0 : 0 ≤ Cm₁) (hCm₂0 : 0 ≤ Cm₂) (hCC0 : 0 ≤ CC') (hCD0 : 0 ≤ CD')
    (hCB0 : 0 ≤ CB') (hcH : 0 ≤ cH) (hCℓ0 : 0 ≤ Cℓ) (hT₀ : 0 ≤ T₀) (hKc : 0 ≤ Kc)
    (hL₀1 : 1 ≤ L₀) (hT0 : 0 ≤ T) (hmP0 : 0 ≤ mP) (hmP : mP ≤ Cm₁ * H) (hT : T ≤ T₀ * H ^ κ)
    (hIco : Icard ≤ 3 * X) (hIc0 : 0 ≤ Icard) (hCn : 1 ≤ Cn) (hδ0 : 0 ≤ δ) (hδc : δ ≤ c0 / 8)
    (hεM : ε * (11 + (κ : ℝ) + EM) ≤ c0 / 8) (hc0 : 0 < c0) (hCs : 0 ≤ Cs) :
    Cs * (4 * ((Cm₁ * X * H ^ (-c₀P) + Cm₂ * X * H ^ (-c₀N) + CC' * X * H ^ (-cC)) +
        CD' * Y * (H ^ (-cD) + Y ^ (-cD)) + CB' * Y * (H ^ (-cB) + Y ^ (-cB)) +
        Cm₁ * (Y * H ^ (-c₁P) + H)) +
      2 * cH * (H ^ (6 * Cn))⁻¹ * Icard +
      Cℓ * (H ^ 10 * Y ^ (4 * δ)) * (mP * (T * (H ^ EM * (Kc * (2 * X) ^ (1 - c0) * L₀))))) ≤
      Cs * (4 * (Cm₁ + Cm₂ + CC' + 2 * CD' + 2 * CB' + 2 * Cm₁) + 6 * cH +
        2 * Cℓ * Cm₁ * T₀ * Kc) * X ^ (1 - η) * L₀ := by
  have hX0 : 0 < X := by linarith
  set XE := X ^ (1 - η) with hXE
  have hXE0 : 0 ≤ XE := by positivity
  have hcm0' : ∀ c, cm ≤ c → 0 ≤ c := fun c hc => by linarith
  have hZH : ∀ c, cm ≤ c → X * H ^ (-c) ≤ XE := fun c hc =>
    cxftu_ZH hX1 (hcm0' c hc) hwlo (hη₁ε c hc) hX0.le le_rfl
  have hZHY : ∀ c, cm ≤ c → Y * H ^ (-c) ≤ XE := fun c hc =>
    cxftu_ZH hX1 (hcm0' c hc) hwlo (hη₁ε c hc) hY0.le hYX2
  have hHX : H ≤ XE := hwhi.trans (Real.rpow_le_rpow_of_exponent_le hX1 hεη)
  have t1 : Cm₁ * X * H ^ (-c₀P) + Cm₂ * X * H ^ (-c₀N) + CC' * X * H ^ (-cC) ≤
      (Cm₁ + Cm₂ + CC') * XE := by
    have e1 := mul_le_mul_of_nonneg_left (hZH c₀P hcmP) hCm₁0
    have e2 := mul_le_mul_of_nonneg_left (hZH c₀N hcmN) hCm₂0
    have e3 := mul_le_mul_of_nonneg_left (hZH cC hcmC) hCC0
    simp only [← mul_assoc] at e1 e2 e3
    linarith
  have t2 : CD' * Y * (H ^ (-cD) + Y ^ (-cD)) ≤ 2 * CD' * XE := by
    have e1 := hZHY cD hcmD
    have e2 := cxftu_YY hX1 (hcm0' cD hcmD) hYX1 hYX2 hη₁D
    have e3 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hCD0
    calc CD' * Y * (H ^ (-cD) + Y ^ (-cD)) = CD' * (Y * H ^ (-cD) + Y * Y ^ (-cD)) := by ring
      _ ≤ CD' * (XE + XE) := e3
      _ = 2 * CD' * XE := by ring
  have t3 : CB' * Y * (H ^ (-cB) + Y ^ (-cB)) ≤ 2 * CB' * XE := by
    have e1 := hZHY cB hcmB
    have e2 := cxftu_YY hX1 (hcm0' cB hcmB) hYX1 hYX2 hη₁B
    have e3 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hCB0
    calc CB' * Y * (H ^ (-cB) + Y ^ (-cB)) = CB' * (Y * H ^ (-cB) + Y * Y ^ (-cB)) := by ring
      _ ≤ CB' * (XE + XE) := e3
      _ = 2 * CB' * XE := by ring
  have t4 : Cm₁ * (Y * H ^ (-c₁P) + H) ≤ 2 * Cm₁ * XE := by
    have e3 := mul_le_mul_of_nonneg_left (add_le_add (hZHY c₁P hcm1P) hHX) hCm₁0
    calc Cm₁ * (Y * H ^ (-c₁P) + H) ≤ Cm₁ * (XE + XE) := e3
      _ = 2 * Cm₁ * XE := by ring
  have t5 : 2 * cH * (H ^ (6 * Cn))⁻¹ * Icard ≤ 6 * cH * XE := by
    have h1 : H ≤ H ^ (6 * Cn) := by
      calc H = H ^ 1 := (pow_one H).symm
        _ ≤ H ^ (6 * Cn) := pow_le_pow_right₀ hH1 (by omega)
    have h2 : (H ^ (6 * Cn))⁻¹ ≤ H ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ hH0 h1
    have h3 : X * H ^ (-(1 : ℝ)) ≤ XE :=
      cxftu_ZH hX1 zero_le_one hwlo (by have := hη₁ε 1 hcm1; linarith) hX0.le le_rfl
    have h4 : (H ^ (6 * Cn))⁻¹ * Icard ≤ H ^ (-(1 : ℝ)) * (3 * X) :=
      mul_le_mul h2 hIco hIc0 (by positivity)
    calc 2 * cH * (H ^ (6 * Cn))⁻¹ * Icard = 2 * cH * ((H ^ (6 * Cn))⁻¹ * Icard) := by ring
      _ ≤ 2 * cH * (H ^ (-(1 : ℝ)) * (3 * X)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 6 * cH * (X * H ^ (-(1 : ℝ))) := by ring
      _ ≤ 6 * cH * XE := mul_le_mul_of_nonneg_left h3 (by positivity)
  have t6 := cxftu_main_term (Cℓ := Cℓ) (Cm := Cm₁) (T₀ := T₀) (Kc := Kc) (L₀ := L₀)
    (T := T) (mP := mP) hX1 hH0 hwhi hY0.le hYX2 hδ0 hδc hεM hη₁c hc0 hCℓ0 hCm₁0 hT₀ hKc
    (by linarith) hmP0 hmP hT0 hT
  have hL : (4 * (Cm₁ + Cm₂ + CC' + 2 * CD' + 2 * CB' + 2 * Cm₁) + 6 * cH) * XE ≤
      (4 * (Cm₁ + Cm₂ + CC' + 2 * CD' + 2 * CB' + 2 * Cm₁) + 6 * cH) * XE * L₀ :=
    le_mul_of_one_le_right (by positivity) hL₀1
  have e : Cs * (4 * (Cm₁ + Cm₂ + CC' + 2 * CD' + 2 * CB' + 2 * Cm₁) + 6 * cH +
      2 * Cℓ * Cm₁ * T₀ * Kc) * XE * L₀ =
      Cs * ((4 * (Cm₁ + Cm₂ + CC' + 2 * CD' + 2 * CB' + 2 * Cm₁) + 6 * cH) * XE * L₀ +
        2 * Cℓ * Cm₁ * T₀ * Kc * XE * L₀) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hCs
  have e2 : (4 * (Cm₁ + Cm₂ + CC' + 2 * CD' + 2 * CB' + 2 * Cm₁) + 6 * cH) * XE =
      4 * ((Cm₁ + Cm₂ + CC') * XE + 2 * CD' * XE + 2 * CB' * XE + 2 * Cm₁ * XE) +
        6 * cH * XE := by ring
  rw [e2] at hL
  linarith

end GelfondSarnak.PisotNumeration
