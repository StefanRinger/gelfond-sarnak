import GelfondSarnak.LocalLaws.RankMomModes

/-!
# The frequency range of a nonzero mode

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, "Nonzero modes" and "Grids and
products": "with heights in `[w + 2u, h − w + 2u)`, (cllt:pinner) gives
`β^{−h}β^wH^{−O(1)} ≤ |A₀λ/c| ≤ β^{−w}H^{O(1)}`", so (cllt:pinnerphase) applies to every
phase `Q_{r,q,j}` of the smoothed resonance; on the model, `|E e(−λU)| ≤ β^{−h}/(π|λ|)` with the
lower bound of (cllt:pinner).

`rmom_hmode` takes part (i) of `PlltInnerPhaseStatement` (constant `C_i`) and part (ii) at one
`X` (with the exponent `N'` and the bound `η₂`) as hypotheses, together with the elementary
inequalities between `j`, `K`, `T`, `K_F` and `H` that hold for large `X`. It gives the bound
`η = T·#modes·η₂ + C_i H^{2+(1+a)(d−1)}β^{−w}/π` for every nonzero mode, in the form required by
`rmom_select_core`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
theorem rmom_freqF_abs_le {ι : Type} {KF : ℕ} (j : ι → Fin (KF + 1) × Fin (KF + 1)) (i : ι) :
    (|(freqF j i : ℤ)| : ℝ) ≤ KF := by
  unfold freqF
  have h1 := (j i).1.2
  have h2 := (j i).2.2
  have : |((((j i).1 : ℕ) : ℤ) - (((j i).2 : ℕ) : ℤ))| ≤ (KF : ℤ) := by
    rw [abs_le]; constructor <;> omega
  exact_mod_cast this

/-- Paper, "Grids and products": every nonzero mode `λ(κ)` of a selection with heights in
`[w + 2u, h − w + 2u)` costs at most `η = T·#modes·η₂ + C_iH^{2+(1+a)(d−1)}β^{−w}/π` against the
smoothed resonance on the sample and on the model. -/
theorem rmom_hmode (hβ : 1 < β) {s T KF : ℕ} (hT : 1 ≤ T) {P : Polynomial ℚ}
    (hP : IntegerValued P) (hs : 1 ≤ s) (hPs : P.natDegree = s)
    (A : ℕ → (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) → ℂ)
    (hA : ∀ r j, ‖A r j‖ ≤ 1) (b : ℕ) {c : ℝ} (hc : 0 < c) (hlc : 0 < (P.leadingCoeff : ℝ))
    (ps : Bool) (X : ℝ) [Fact (2 ≤ X)] {H : ℝ} (hH : 1 ≤ H) {u w h N' a : ℕ}
    (hHu : H = β ^ u) (hwh : 2 * w + 1 ≤ h) {Ci : ℝ} (hCi1 : 1 ≤ Ci)
    (hI : ∀ (j K : ℕ) (ℓ : Fin j → ℕ) (k : Fin j → Fin (dimP β) → ℤ) (ℓlo ℓhi : ℕ),
      1 ≤ j → 1 ≤ K → (∀ ν p, |k ν p| ≤ (K : ℤ)) → (∀ ν, ℓlo ≤ ℓ ν ∧ ℓ ν ≤ ℓhi) →
      |∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹| ≤ Ci * j * K * (β ^ ℓlo)⁻¹ ∧
      (∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹ ≠ 0 →
        (β ^ ℓhi)⁻¹ ≤ Ci * ((j : ℝ) * K) ^ (dimP β - 1) *
          |∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹|))
    {η₂ : ℝ}
    (hII : ∀ (T₁ : ℕ) (q : ℤ) (k : Fin (dimP β - 1) → ℤ) (lam : ℝ) (Q : Polynomial ℝ),
      1 ≤ T₁ → (T₁ : ℝ) ≤ H ^ N' → (∀ p, (|k p| : ℝ) ≤ H ^ N') →
      (β ^ h)⁻¹ * β ^ w * (H ^ N')⁻¹ ≤ |lam| → |lam| ≤ (β ^ w)⁻¹ * H ^ N' →
      Q.natDegree ≤ s →
      Q.coeff s = lam + ((∑ p, (k p : ℝ) * β ^ ((p : ℕ) + 1)) + q) / T₁ →
      ‖plawExpect ps X (fun n => e (Q.eval (n : ℝ)))‖ ≤ η₂)
    (hTH : (T : ℝ) ≤ H ^ N') (hKF : (KF : ℝ) ≤ H ^ N')
    {j K : ℕ} (hK : 1 ≤ K) (hjH : (j : ℝ) ≤ H) (hKH : (K : ℝ) ≤ H ^ a)
    (hc1 : Ci * (P.leadingCoeff : ℝ) / c ≤ H) (hc2 : c * Ci / ((P.leadingCoeff : ℝ) * β) ≤ H)
    (ha : a ≤ N') (hN' : 3 + (1 + a) * (dimP β - 1) ≤ N')
    (ℓ : Fin j → ℕ) (hℓ : ∀ ν, w + 2 * u ≤ ℓ ν ∧ ℓ ν + w + 1 ≤ h + 2 * u) :
    ∀ κ ∈ Fintype.piFinset (fun _ : Fin j => (torusBox K : Finset (Fin (dimP β) → ℤ))),
      rmomLam ℓ κ ≠ 0 →
      ‖∫ n, rmomCT β s T KF A n * e (-(rmomLam ℓ κ) * (((intEval P n + b : ℤ) : ℝ) / c))
          ∂plawMeasure ps X‖ + ‖∫ x, e (-(rmomLam ℓ κ) * x) ∂modelMeasure β h‖ ≤
        T * (Fintype.card (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) : ℝ) * η₂ +
          Ci * H ^ (2 + (1 + a) * (dimP β - 1)) * (β ^ w)⁻¹ / Real.pi := by
  intro κ hκ hS
  have hβ0 : 0 < β := by linarith
  have hH0 : 0 < H := by linarith
  set S := rmomLam ℓ κ with hSdef
  set lc : ℝ := (P.leadingCoeff : ℝ) with hlcdef
  have hj : 1 ≤ j := by
    by_contra hj0
    have : j = 0 := by omega
    subst this
    apply hS
    simp [hSdef, rmomLam]
  have hκb : ∀ ν p, |κ ν p| ≤ (K : ℤ) := by
    intro ν p
    have h1 := Fintype.mem_piFinset.1 hκ ν
    unfold torusBox at h1
    have h2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h1 p)
    exact abs_le.2 h2
  set ℓhi := h + 2 * u - w - 1 with hℓhi
  have hlhi : ℓhi + w + 1 = h + 2 * u := by omega
  obtain ⟨hup, hlow⟩ := hI j K ℓ κ (w + 2 * u) ℓhi hj hK hκb
    (fun ν => ⟨(hℓ ν).1, by have := (hℓ ν).2; omega⟩)
  have hlow' : (β ^ ℓhi)⁻¹ ≤ Ci * ((j : ℝ) * K) ^ (dimP β - 1) * |S| := hlow hS
  replace hup : |S| ≤ Ci * j * K * (β ^ (w + 2 * u))⁻¹ := hup
  have hSabs : 0 < |S| := abs_pos.2 hS
  -- powers of `β`
  have hβw : 0 < β ^ w := pow_pos hβ0 w
  have hβh : 0 < β ^ h := pow_pos hβ0 h
  have hβl : 0 < β ^ ℓhi := pow_pos hβ0 ℓhi
  have hid : β ^ ℓhi * β ^ w * β = β ^ h * H ^ 2 := by
    have he : ℓhi + w + 1 = h + u * 2 := by omega
    calc β ^ ℓhi * β ^ w * β = β ^ (ℓhi + w + 1) := by rw [pow_succ, pow_add]
      _ = β ^ (h + u * 2) := by rw [he]
      _ = β ^ h * H ^ 2 := by rw [pow_add, pow_mul, hHu]
  have hlo : (β ^ (w + 2 * u))⁻¹ = (β ^ w)⁻¹ * (H ^ 2)⁻¹ := by
    rw [hHu, ← pow_mul, pow_add, mul_inv, mul_comm u 2]
  -- `(jK)^{d−1} ≤ H^{(1+a)(d−1)}`
  have hjK : ((j : ℝ) * K) ^ (dimP β - 1) ≤ H ^ ((1 + a) * (dimP β - 1)) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [pow_add, pow_one]
    exact mul_le_mul hjH hKH (Nat.cast_nonneg _) hH0.le
  have hHN : ∀ m : ℕ, m ≤ N' → H ^ m ≤ H ^ N' := fun m hm => pow_le_pow_right₀ hH hm
  -- the leading coefficient `λ' = −(λ/c)A₀`
  set lam' : ℝ := -(S / c * lc) with hlam'
  have hlamabs : |lam'| = |S| * lc / c := by
    rw [hlam', abs_neg, abs_mul, abs_div, abs_of_pos hc, abs_of_pos hlc]
    ring
  -- upper bound
  have hupper : |lam'| ≤ (β ^ w)⁻¹ * H ^ N' := by
    rw [hlamabs]
    have h1 : |S| * lc / c ≤ Ci * j * K * ((β ^ w)⁻¹ * (H ^ 2)⁻¹) * lc / c := by
      rw [← hlo]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hup hlc.le) hc.le
    have h2 : Ci * j * K * ((β ^ w)⁻¹ * (H ^ 2)⁻¹) * lc / c =
        (Ci * lc / c) * j * K * (H ^ 2)⁻¹ * (β ^ w)⁻¹ := by ring
    have h3 : (Ci * lc / c) * j * K * (H ^ 2)⁻¹ ≤ H * H * H ^ a * (H ^ 2)⁻¹ := by
      have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have hCn : 0 ≤ Ci * lc / c := by positivity
      gcongr
    have h4 : H * H * H ^ a * (H ^ 2)⁻¹ = H ^ a := by
      field_simp
    have h5 : H ^ a ≤ H ^ N' := hHN a ha
    calc |S| * lc / c ≤ (Ci * lc / c) * j * K * (H ^ 2)⁻¹ * (β ^ w)⁻¹ := h1.trans h2.le
      _ ≤ H ^ a * (β ^ w)⁻¹ := by
          rw [← h4]; exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 hβw.le)
      _ ≤ H ^ N' * (β ^ w)⁻¹ := mul_le_mul_of_nonneg_right h5 (inv_nonneg.2 hβw.le)
      _ = (β ^ w)⁻¹ * H ^ N' := mul_comm _ _
  -- lower bound
  have hkey : (β ^ h)⁻¹ * β ^ w = (β ^ ℓhi)⁻¹ * H ^ 2 * β⁻¹ := by
    field_simp
    linear_combination hid
  have hlower : (β ^ h)⁻¹ * β ^ w * (H ^ N')⁻¹ ≤ |lam'| := by
    rw [hlamabs, hkey]
    have hHN0 : 0 < H ^ N' := pow_pos hH0 _
    have h1 : (β ^ ℓhi)⁻¹ * H ^ 2 * β⁻¹ * (H ^ N')⁻¹ ≤
        Ci * ((j : ℝ) * K) ^ (dimP β - 1) * |S| * H ^ 2 * β⁻¹ * (H ^ N')⁻¹ := by
      gcongr
    have h2 : Ci * ((j : ℝ) * K) ^ (dimP β - 1) * |S| * H ^ 2 * β⁻¹ * (H ^ N')⁻¹ ≤
        |S| * lc / c := by
      -- `C_i/β ≤ H·A₀/c`
      have hc2' : Ci * β⁻¹ ≤ H * lc / c := by
        have := hc2
        rw [div_le_iff₀ (by positivity)] at this
        rw [le_div_iff₀ hc]
        have e1 : Ci * β⁻¹ * c = c * Ci / (lc * β) * lc := by field_simp
        rw [e1]
        calc c * Ci / (lc * β) * lc ≤ H * lc := mul_le_mul_of_nonneg_right hc2 hlc.le
          _ = H * lc := rfl
      have h3 : Ci * ((j : ℝ) * K) ^ (dimP β - 1) * |S| * H ^ 2 * β⁻¹ * (H ^ N')⁻¹ =
          (Ci * β⁻¹) * ((j : ℝ) * K) ^ (dimP β - 1) * H ^ 2 * (H ^ N')⁻¹ * |S| := by ring
      have h4 : (Ci * β⁻¹) * ((j : ℝ) * K) ^ (dimP β - 1) * H ^ 2 * (H ^ N')⁻¹ ≤
          (H * lc / c) * H ^ ((1 + a) * (dimP β - 1)) * H ^ 2 * (H ^ N')⁻¹ := by
        have : 0 ≤ Ci * β⁻¹ := by positivity
        gcongr
      have h5 : (H * lc / c) * H ^ ((1 + a) * (dimP β - 1)) * H ^ 2 * (H ^ N')⁻¹ =
          lc / c * (H ^ (3 + (1 + a) * (dimP β - 1)) * (H ^ N')⁻¹) := by
        rw [show 3 + (1 + a) * (dimP β - 1) = 1 + (1 + a) * (dimP β - 1) + 2 by ring, pow_add, pow_add, pow_one]
        ring
      have h6 : H ^ (3 + (1 + a) * (dimP β - 1)) * (H ^ N')⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hHN0, one_mul]
        exact hHN _ hN'
      calc Ci * ((j : ℝ) * K) ^ (dimP β - 1) * |S| * H ^ 2 * β⁻¹ * (H ^ N')⁻¹
          = (Ci * β⁻¹) * ((j : ℝ) * K) ^ (dimP β - 1) * H ^ 2 * (H ^ N')⁻¹ * |S| := h3
        _ ≤ (H * lc / c) * H ^ ((1 + a) * (dimP β - 1)) * H ^ 2 * (H ^ N')⁻¹ * |S| :=
            mul_le_mul_of_nonneg_right h4 hSabs.le
        _ = lc / c * (H ^ (3 + (1 + a) * (dimP β - 1)) * (H ^ N')⁻¹) * |S| := by rw [h5]
        _ ≤ lc / c * 1 * |S| := by gcongr
        _ = |S| * lc / c := by ring
    exact h1.trans h2
  -- the sample term
  have hsample : ‖∫ n, rmomCT β s T KF A n * e (-S * (((intEval P n + b : ℤ) : ℝ) / c))
      ∂plawMeasure ps X‖ ≤
      T * (Fintype.card (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) : ℝ) * η₂ := by
    rw [← plawExpect_eq_integral]
    refine rmom_sample_mode hT hP A hA b c S ps X fun r _ q _ j' => ?_
    refine hII T (if s = 1 then (q : ℤ) else 0) (fun p => freqF j' (⟨s - 1, by omega⟩, p))
      lam' _ hT hTH (fun p => (rmom_freqF_abs_le j' _).trans hKF) hlower hupper
      (rmom_phase_natDegree hs hPs b c S r q j') ?_
    rw [rmom_phase_coeff hs hPs b c S r q j']
  -- the model term
  have hmodel : ‖∫ x, e (-S * x) ∂modelMeasure β h‖ ≤
      Ci * H ^ (2 + (1 + a) * (dimP β - 1)) * (β ^ w)⁻¹ / Real.pi := by
    refine (rmom_model_e_le hβ0 h hS).trans ?_
    have hinv : 1 / |S| ≤ Ci * ((j : ℝ) * K) ^ (dimP β - 1) * β ^ ℓhi := by
      rw [div_le_iff₀ hSabs]
      have := hlow'
      rw [inv_le_iff_one_le_mul₀ hβl] at this
      linarith
    have hh : (β ^ h)⁻¹ * β ^ ℓhi ≤ H ^ 2 * (β ^ w)⁻¹ := by
      have e1 : (β ^ h)⁻¹ * β ^ ℓhi = H ^ 2 * (β ^ w)⁻¹ * β⁻¹ := by
        field_simp
        linear_combination hid
      rw [e1]
      have : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ.le
      have h0 : 0 ≤ H ^ 2 * (β ^ w)⁻¹ := by positivity
      nlinarith
    have hpi : 0 < Real.pi := Real.pi_pos
    calc (β ^ h)⁻¹ * (1 / (Real.pi * |S|)) = (β ^ h)⁻¹ * (1 / |S|) / Real.pi := by
          field_simp
      _ ≤ (β ^ h)⁻¹ * (Ci * ((j : ℝ) * K) ^ (dimP β - 1) * β ^ ℓhi) / Real.pi := by gcongr
      _ = Ci * ((j : ℝ) * K) ^ (dimP β - 1) * ((β ^ h)⁻¹ * β ^ ℓhi) / Real.pi := by ring
      _ ≤ Ci * H ^ ((1 + a) * (dimP β - 1)) * (H ^ 2 * (β ^ w)⁻¹) / Real.pi := by
          have : 0 ≤ Ci := by linarith
          gcongr
      _ = Ci * H ^ (2 + (1 + a) * (dimP β - 1)) * (β ^ w)⁻¹ / Real.pi := by
          rw [pow_add]; ring
  exact add_le_add hsample hmodel

end GelfondSarnak.LocalLaws
