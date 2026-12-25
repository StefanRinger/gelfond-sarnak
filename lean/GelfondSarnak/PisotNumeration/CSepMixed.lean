import GelfondSarnak.PisotNumeration.CSepCore

/-!
# Mixed rows `k w_b + ℓ w_{b'}` (Paper, `c:pisot-separation` (2), positive heights)

"For a positive `b = h + u_0`, a zero row in part 2 would imply
`ξ(k)β^{−b} + ξ(ℓ)β^{−R_*} ∈ cℚ`. If the heights differ by at least `A_1W`, the larger height
dominates at a nonphysical embedding and also dominates both physical terms. Otherwise let
`h' = max(b, R_*)` and `t = kA^{h'−b} + ℓA^{h'−R_*}`. … If `t ≠ 0`, its nonphysical image after
multiplication by `β^{−h'}` again dominates … If `t = 0` and `b < R_*`, … the product of its
conjugates is `o(1)`, contrary to its nonzero integral norm after a fixed denominator is
cleared. If `t = 0` and `b > R_*`, … forcing `|ξ(k)| > Q^{7/5}`."  (pisot.tex, proof of
`c:pisot-separation`.)

`csep_core_two` is this argument with the size conditions as explicit hypotheses: `G` is the
gap `A_1W`, `σ` a nonphysical embedding, `U₁, U₂` the anisotropic bounds on `ξ(k)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

omit hβ in
theorem csep_inv_pow_mul_pow {g : Fld β} (hg : g ≠ 0) (n m : ℕ) :
    g⁻¹ ^ n * g ^ (n + m) = g ^ m := by
  rw [pow_add, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hg), one_mul]

omit hβ in
theorem csep_id_A {g : Fld β} (hg : g ≠ 0) (x y : Fld β) (b j : ℕ) :
    (g⁻¹ ^ (b + j) * x + g⁻¹ ^ b * y) * g ^ (b + j) = x + g ^ j * y := by
  have e1 := csep_inv_pow_mul_pow hg (b + j) 0
  have e2 := csep_inv_pow_mul_pow hg b j
  rw [add_zero, pow_zero] at e1
  linear_combination x * e1 + y * e2

omit hβ in
theorem csep_id_B {g : Fld β} (hg : g ≠ 0) (x y : Fld β) (b j : ℕ) :
    (g⁻¹ ^ b * x + g⁻¹ ^ (b + j) * y) * g ^ (b + j) = g ^ j * x + y := by
  have e1 := csep_inv_pow_mul_pow hg (b + j) 0
  have e2 := csep_inv_pow_mul_pow hg b j
  rw [add_zero, pow_zero] at e1
  linear_combination x * e2 + y * e1

/-- The lower bound `c₁ ≤ |ξ(m)^σ| |m|^{d−1}` in the form used below. -/
theorem csep_lower_of_upper {c₁ A S : ℝ} (hTD : ∀ (m : Fin (dimP β) → ℤ) (σ : Emb β),
      m ≠ 0 → c₁ ≤ ‖σ (calgXi β m)‖ * ‖m‖ ^ (dimP β - 1))
    {m : Fin (dimP β) → ℤ} (hm : m ≠ 0) (hmS : ‖m‖ ≤ S) (σ : Emb β)
    (hA : ‖σ (calgXi β m)‖ ≤ A) : c₁ ≤ A * S ^ (dimP β - 1) :=
  (hTD m σ hm).trans (mul_le_mul hA (pow_le_pow_left₀ (norm_nonneg _) hmS _)
    (by positivity) ((norm_nonneg _).trans hA))


theorem csep_pow_dim_split (S : ℝ) : S * S ^ (dimP β - 1) = S ^ dimP β := by
  rw [← pow_succ', Nat.sub_add_cancel calg_dimP_pos]

/-- Far heights: the term of larger height dominates at the nonphysical embedding `σ`. -/
theorem csep_two_far {c₁ C₁ Kc S : ℝ} (hTDl : ∀ (m : Fin (dimP β) → ℤ) (τ : Emb β),
      m ≠ 0 → c₁ ≤ ‖τ (calgXi β m)‖ * ‖m‖ ^ (dimP β - 1))
    (hTDu : ∀ (m : Fin (dimP β) → ℤ) (τ : Emb β), ‖τ (calgXi β m)‖ ≤ C₁ * ‖m‖)
    (hC₁ : 0 ≤ C₁) (hKc : 0 ≤ Kc) {σ : Emb β} {m m' : Fin (dimP β) → ℤ} (hm : m ≠ 0)
    (hmS : ‖m‖ ≤ S) (hm'S : ‖m'‖ ≤ S) {Y : ℂ} (hY : ‖Y‖ ≤ Kc * C₁ * S) {n j G : ℕ}
    (hs1 : ‖σ (gen β)‖ ≤ 1) (hGn : G ≤ n) (hGj : G ≤ j)
    (hid : Y * σ (gen β) ^ n = σ (calgXi β m) + σ (gen β) ^ j * σ (calgXi β m')) :
    c₁ ≤ (Kc * C₁ + C₁) * (S ^ dimP β * ‖σ (gen β)‖ ^ G) := by
  set s := ‖σ (gen β)‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hmS
  have hb1 : s ^ n ≤ s ^ G := pow_le_pow_of_le_one hs0 hs1 hGn
  have hj1 : s ^ j ≤ s ^ G := pow_le_pow_of_le_one hs0 hs1 hGj
  have hA : ‖σ (calgXi β m)‖ ≤ (Kc * C₁ + C₁) * S * s ^ G := by
    have e : σ (calgXi β m) = Y * σ (gen β) ^ n - σ (gen β) ^ j * σ (calgXi β m') := by
      linear_combination -hid
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ← hs]
    have h1 := mul_le_mul hY hb1 (by positivity) (by positivity)
    have h2 := mul_le_mul hj1 ((hTDu m' σ).trans (mul_le_mul_of_nonneg_left hm'S hC₁))
      (norm_nonneg _) (by positivity)
    nlinarith
  calc c₁ ≤ (Kc * C₁ + C₁) * S * s ^ G * S ^ (dimP β - 1) :=
        csep_lower_of_upper hTDl hm hmS σ hA
    _ = (Kc * C₁ + C₁) * (S ^ dimP β * s ^ G) := by rw [← csep_pow_dim_split]; ring

/-- Near heights, `t ≠ 0`. -/
theorem csep_two_near {c₁ C₁ Kc Cp S : ℝ} (hTDl : ∀ (m : Fin (dimP β) → ℤ) (τ : Emb β),
      m ≠ 0 → c₁ ≤ ‖τ (calgXi β m)‖ * ‖m‖ ^ (dimP β - 1))
    {σ : Emb β} {t : Fin (dimP β) → ℤ} {G b' : ℕ} (ht : t ≠ 0)
    (hts : ‖t‖ ≤ (Cp + 1) * β ^ G * S)
    (hA : ‖σ (calgXi β t)‖ ≤ Kc * C₁ * S * ‖σ (gen β)‖ ^ b') :
    c₁ ≤ Kc * C₁ * (Cp + 1) ^ (dimP β - 1) *
      (β ^ (G * (dimP β - 1)) * S ^ dimP β * ‖σ (gen β)‖ ^ b') := by
  calc c₁ ≤ Kc * C₁ * S * ‖σ (gen β)‖ ^ b' * ((Cp + 1) * β ^ G * S) ^ (dimP β - 1) :=
        csep_lower_of_upper hTDl ht hts σ hA
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← csep_pow_dim_split]; ring

/-- `t = 0`, `b < b'`: `ξ(k)β^j = −ξ(ℓ)` with the anisotropic bounds contradicts the norm. -/
theorem csep_two_zero_lt {C₁ U₂ : ℝ} (hP : IsPisot β)
    (hTDu : ∀ (m : Fin (dimP β) → ℤ) (τ : Emb β), ‖τ (calgXi β m)‖ ≤ C₁ * ‖m‖) (hC₁ : 0 ≤ C₁)
    {L : ℤ} (hL : L ≠ 0) (hLint : ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k))
    {k ℓ : Fin (dimP β) → ℤ} (hk : k ≠ 0) {j : ℕ}
    (hz : gen β ^ j * calgXi β k = -calgXi β ℓ) (hU20 : 0 ≤ U₂)
    (hU2 : ∀ τ : Emb β, τ ≠ realEmb β → ‖τ (calgXi β k)‖ ≤ U₂) :
    β ^ j ≤ |(L : ℝ)| ^ dimP β * C₁ * (C₁ + 1) ^ (dimP β - 1) *
      (‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1)) := by
  have hβ1 : 1 ≤ β := hP.2.1.le
  have hzr : β ^ j * xiF β k = -xiF β ℓ := by
    have := congrArg (fun y : Fld β => (y : ℝ)) hz
    push_cast at this
    rwa [coe_gen, coe_calgXi, coe_calgXi] at this
  have hlr : |xiF β ℓ| ≤ C₁ * ‖ℓ‖ := by
    have := hTDu ℓ (realEmb β)
    rwa [realEmb_apply, coe_calgXi, Complex.norm_real, Real.norm_eq_abs] at this
  have hbj : 1 ≤ β ^ j := one_le_pow₀ hβ1
  have hkr : β ^ j * |xiF β k| ≤ C₁ * ‖ℓ‖ := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < β ^ j), ← abs_mul, hzr, abs_neg]; exact hlr
  set U : ℝ := |(L : ℝ)| * (U₂ + C₁ * ‖ℓ‖)
  have hx0 : (L : Fld β) * calgXi β k ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hL) (calgXi_ne_zero hk)
  have hbd : ∀ τ : Emb β, ‖τ ((L : Fld β) * calgXi β k)‖ ≤ U := by
    intro τ
    rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hτ : τ = realEmb β
    · subst hτ
      rw [realEmb_apply, coe_calgXi, Complex.norm_real, Real.norm_eq_abs]
      have : |xiF β k| ≤ C₁ * ‖ℓ‖ := by nlinarith [abs_nonneg (xiF β k)]
      linarith
    · have := hU2 τ hτ
      have : 0 ≤ C₁ * ‖ℓ‖ := by positivity
      linarith
  have hn := calg_norm_lower (hLint k) hx0 (realEmb β) hbd
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, realEmb_apply, coe_calgXi,
    Complex.norm_real, Real.norm_eq_abs] at hn
  have hU0 : 0 ≤ U := by positivity
  have hUle : U ≤ |(L : ℝ)| * ((C₁ + 1) * (U₂ + ‖ℓ‖)) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith [norm_nonneg ℓ]
  calc β ^ j ≤ β ^ j * (|(L : ℝ)| * |xiF β k| * U ^ (dimP β - 1)) := by nlinarith
    _ = |(L : ℝ)| * (β ^ j * |xiF β k|) * U ^ (dimP β - 1) := by ring
    _ ≤ |(L : ℝ)| * (C₁ * ‖ℓ‖) * U ^ (dimP β - 1) := by gcongr
    _ ≤ |(L : ℝ)| * (C₁ * ‖ℓ‖) * (|(L : ℝ)| * ((C₁ + 1) * (U₂ + ‖ℓ‖))) ^ (dimP β - 1) := by
        gcongr
    _ = |(L : ℝ)| * |(L : ℝ)| ^ (dimP β - 1) * C₁ * (C₁ + 1) ^ (dimP β - 1) *
          (‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1)) := by rw [mul_pow, mul_pow]; ring
    _ = _ := by rw [csep_pow_dim_split]

/-- `t = 0`, `b' < b`: `ξ(k) = −β^jξ(ℓ)` is too large. -/
theorem csep_two_zero_gt {c₁ U₁ : ℝ} (hP : IsPisot β) (hTDl : ∀ (m : Fin (dimP β) → ℤ)
      (τ : Emb β), m ≠ 0 → c₁ ≤ ‖τ (calgXi β m)‖ * ‖m‖ ^ (dimP β - 1))
    {k ℓ : Fin (dimP β) → ℤ} (hℓ : ℓ ≠ 0) {j : ℕ}
    (hz : calgXi β k = -(gen β ^ j * calgXi β ℓ)) (hU1 : |xiF β k| ≤ U₁) :
    c₁ * β ^ j ≤ U₁ * ‖ℓ‖ ^ (dimP β - 1) := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have hzr : xiF β k = -(β ^ j * xiF β ℓ) := by
    have := congrArg (fun y : Fld β => (y : ℝ)) hz
    push_cast at this
    rwa [coe_gen, coe_calgXi, coe_calgXi] at this
  have hl := hTDl ℓ (realEmb β) hℓ
  rw [realEmb_apply, coe_calgXi, Complex.norm_real, Real.norm_eq_abs] at hl
  calc c₁ * β ^ j ≤ |xiF β ℓ| * ‖ℓ‖ ^ (dimP β - 1) * β ^ j :=
        mul_le_mul_of_nonneg_right hl (by positivity)
    _ = |xiF β k| * ‖ℓ‖ ^ (dimP β - 1) := by
        rw [hzr, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < β ^ j)]; ring
    _ ≤ U₁ * ‖ℓ‖ ^ (dimP β - 1) := mul_le_mul_of_nonneg_right hU1 (by positivity)

theorem csep_xi_zero : calgXi β (0 : Fin (dimP β) → ℤ) = 0 := by simp [calgXi]

/-- Paper: c:pisot-separation, part 2, core (positive heights `b, b'`): `k w_b + ℓ w_{b'} ≠ 0`
for `k, ℓ ≠ 0`, `b ≠ b'`, `b, b' ≤ M₀`, with `|ξ(k)| ≤ U₁`, `|ξ(k)^τ| ≤ U₂` at the
nonphysical embeddings, under the size conditions for the far heights (gap `G`), the near
heights with `t ≠ 0`, and the two cases `t = 0`. -/
theorem csep_core_two (c : Fld β) (hP : IsPisot β) (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k ℓ : Fin (dimP β) → ℤ) (M₀ b b' G : ℕ) (σ : Emb β) (U₁ U₂ : ℝ),
      σ ≠ realEmb β → k ≠ 0 → ℓ ≠ 0 → b ≤ M₀ → b' ≤ M₀ → b ≠ b' →
      |xiF β k| ≤ U₁ → (∀ τ : Emb β, τ ≠ realEmb β → ‖τ (calgXi β k)‖ ≤ U₂) →
      C * (‖k‖ + ‖ℓ‖) ^ dimP β * ‖σ (gen β)‖ ^ G < 1 →
      C * β ^ (G * (dimP β - 1)) * (‖k‖ + ‖ℓ‖) ^ dimP β * ‖σ (gen β)‖ ^ b' < 1 →
      (b < b' → C * ‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1) < β ^ (b' - b)) →
      (b' < b → C * U₁ * ‖ℓ‖ ^ (dimP β - 1) < β ^ (b - b')) →
      k ᵥ* calgW c M₀ b + ℓ ᵥ* calgW c M₀ b' ≠ 0 := by
  obtain ⟨c1, C1, hc1, hC1, hTD⟩ := calg_trace_dual (β := β)
  obtain ⟨Kc, hKc, hrat⟩ := csep_rat_conj_le hc
  obtain ⟨Cp, hCp, hpow⟩ := csep_vecMul_pow_le hP
  obtain ⟨L, hL, hLint⟩ := csep_xi_integral (β := β)
  have hLpos : 0 < |(L : ℝ)| := abs_pos.2 (by exact_mod_cast hL)
  set Cfar : ℝ := (Kc * C1 + C1) / c1 with hCfar_def
  set Cnear : ℝ := Kc * C1 * (Cp + 1) ^ (dimP β - 1) / c1 with hCnear_def
  set Czero : ℝ := |(L : ℝ)| ^ dimP β * C1 * (C1 + 1) ^ (dimP β - 1) with hCzero_def
  have hCfar : 0 < Cfar := by positivity
  have hCnear : 0 < Cnear := by positivity
  have hCzero : 0 < Czero := by positivity
  have hc1' : 0 < 1 / c1 := by positivity
  have hTDl : ∀ (m : Fin (dimP β) → ℤ) (τ : Emb β), m ≠ 0 →
      c1 ≤ ‖τ (calgXi β m)‖ * ‖m‖ ^ (dimP β - 1) := fun m τ hm => (hTD m τ).2 hm
  have hTDu : ∀ (m : Fin (dimP β) → ℤ) (τ : Emb β), ‖τ (calgXi β m)‖ ≤ C1 * ‖m‖ :=
    fun m τ => (hTD m τ).1
  refine ⟨Cfar + Cnear + Czero + 1 / c1, by positivity, ?_⟩
  intro k ℓ M₀ b b' G σ U₁ U₂ hσ hk hℓ hb hb' hne hU1 hU2 hfar hnear hz1 hz2 h0
  set C := Cfar + Cnear + Czero + 1 / c1 with hC_def
  have hβ1 : 1 ≤ β := hP.2.1.le
  have hβ0 : 0 < β := by linarith
  have hg := calg_gen_ne_zero hP
  obtain ⟨q, hq⟩ := csep_rowW_add_eq_zero c hP hc hb hb' h0
  set X := (gen β)⁻¹ ^ b * calgXi β k + (gen β)⁻¹ ^ b' * calgXi β ℓ with hX
  set S := ‖k‖ + ‖ℓ‖ with hS
  have hS0 : 0 ≤ S := by positivity
  have hkS : ‖k‖ ≤ S := by simp only [hS]; linarith [norm_nonneg ℓ]
  have hlS : ‖ℓ‖ ≤ S := by simp only [hS]; linarith [norm_nonneg k]
  set s := ‖σ (gen β)‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs1 : s ≤ 1 := (norm_emb_gen_lt_one hP σ hσ).le
  -- the physical size of `X` and the comparison of embeddings
  have hXr : |((X : Fld β) : ℝ)| ≤ C1 * S := by
    have e : ((X : Fld β) : ℝ) = (β⁻¹) ^ b * xiF β k + (β⁻¹) ^ b' * xiF β ℓ := by
      rw [hX]; push_cast; rw [coe_gen, coe_calgXi, coe_calgXi]
    have hi : ∀ n : ℕ, |(β⁻¹) ^ n| ≤ 1 := fun n => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ hβ1)
    have hk' := hTDu k (realEmb β)
    have hl' := hTDu ℓ (realEmb β)
    rw [realEmb_apply, coe_calgXi, Complex.norm_real, Real.norm_eq_abs] at hk' hl'
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hi b) hk' (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul (hi b') hl' (abs_nonneg _) zero_le_one
    simp only [hS]
    linarith
  have hσX : ‖σ X‖ ≤ Kc * C1 * S := by
    rw [hq]
    refine (hrat q σ).trans ?_
    rw [← hq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hXr hKc.le
  -- the contradiction from `c₁ ≤ A Y` with `A ≤ c₁ C` and `C Y < 1`
  have finish : ∀ A Y : ℝ, 0 ≤ Y → c1 ≤ A * Y → A ≤ c1 * C → C * Y < 1 → False := by
    intro A Y hY h1 h2 h3
    have : A * Y ≤ c1 * C * Y := mul_le_mul_of_nonneg_right h2 hY
    have : c1 * (C * Y) < c1 * 1 := mul_lt_mul_of_pos_left h3 hc1
    nlinarith
  have hCfarle : Kc * C1 + C1 ≤ c1 * C := by
    have : Kc * C1 + C1 = c1 * Cfar := by rw [hCfar_def]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hc1.le
  have hCnearle : Kc * C1 * (Cp + 1) ^ (dimP β - 1) ≤ c1 * C := by
    have : Kc * C1 * (Cp + 1) ^ (dimP β - 1) = c1 * Cnear := by rw [hCnear_def]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hc1.le
  have hfar' : C * (S ^ dimP β * s ^ G) < 1 := by rw [← mul_assoc]; exact hfar
  -- the far cases
  by_cases hf1 : b' + G ≤ b
  · obtain ⟨j, rfl⟩ : ∃ j, b = b' + j := ⟨b - b', by omega⟩
    have hσid : σ X * σ (gen β) ^ (b' + j) =
        σ (calgXi β k) + σ (gen β) ^ j * σ (calgXi β ℓ) := by
      rw [← map_pow, ← map_mul, hX, csep_id_A hg, map_add, map_mul, map_pow]
    exact finish _ _ (by positivity) (csep_two_far hTDl hTDu hC1.le hKc.le hk hkS hlS hσX hs1
      (by omega) (by omega) hσid) hCfarle hfar'
  by_cases hf2 : b + G ≤ b'
  · obtain ⟨j, rfl⟩ : ∃ j, b' = b + j := ⟨b' - b, by omega⟩
    have hσid : σ X * σ (gen β) ^ (b + j) =
        σ (calgXi β ℓ) + σ (gen β) ^ j * σ (calgXi β k) := by
      rw [← map_pow, ← map_mul, hX, csep_id_B hg, map_add, map_mul, map_pow, add_comm]
    exact finish _ _ (by positivity) (csep_two_far hTDl hTDu hC1.le hKc.le hℓ hlS hkS hσX hs1
      (by omega) (by omega) hσid) hCfarle hfar'
  -- the near case
  have near_ne : ∀ (t : Fin (dimP β) → ℤ) (h : ℕ), t ≠ 0 → b' ≤ h →
      calgXi β t = X * gen β ^ h → ‖t‖ ≤ (Cp + 1) * β ^ G * S → False := by
    intro t h ht hh hxt hts
    have hA : ‖σ (calgXi β t)‖ ≤ Kc * C1 * S * s ^ b' := by
      rw [hxt, map_mul, map_pow, norm_mul, norm_pow, ← hs]
      exact mul_le_mul hσX (pow_le_pow_of_le_one hs0 hs1 hh) (by positivity) (by positivity)
    refine finish _ _ (by positivity) (csep_two_near hTDl ht hts hA) hCnearle ?_
    calc C * (β ^ (G * (dimP β - 1)) * S ^ dimP β * s ^ b') =
          C * β ^ (G * (dimP β - 1)) * S ^ dimP β * s ^ b' := by ring
      _ < 1 := hnear
  have tbound : ∀ (u v : Fin (dimP β) → ℤ) (j : ℕ), j < G → ‖u‖ ≤ S → ‖v‖ ≤ S →
      ‖u ᵥ* (calgA β ^ j) + v‖ ≤ (Cp + 1) * β ^ G * S := by
    intro u v j hj hu hv
    have h1 := (hpow j u).1
    have hβj : β ^ j ≤ β ^ G := pow_le_pow_right₀ hβ1 hj.le
    have hG1 : 1 ≤ β ^ G := one_le_pow₀ hβ1
    have h2 : Cp * β ^ j * ‖u‖ ≤ Cp * β ^ G * S :=
      mul_le_mul (mul_le_mul_of_nonneg_left hβj (by positivity)) hu (norm_nonneg _)
        (by positivity)
    calc ‖u ᵥ* (calgA β ^ j) + v‖ ≤ ‖u ᵥ* (calgA β ^ j)‖ + ‖v‖ := norm_add_le _ _
      _ ≤ Cp * β ^ G * S + S := by linarith
      _ ≤ Cp * β ^ G * S + β ^ G * S := by linarith [le_mul_of_one_le_left hS0 hG1]
      _ = (Cp + 1) * β ^ G * S := by ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `b < b'`, `h' = b'`, `t = kA^{b'−b} + ℓ`
    obtain ⟨j, rfl⟩ : ∃ j, b' = b + j := ⟨b' - b, by omega⟩
    have hjG : j < G := by omega
    by_cases ht : k ᵥ* (calgA β ^ j) + ℓ = 0
    · have hz : gen β ^ j * calgXi β k = -calgXi β ℓ := by
        have := congrArg (calgXi β) ht
        rw [csep_calgXi_add, calgXi_vecMul_pow, csep_xi_zero] at this
        linear_combination this
      have hU20 : 0 ≤ U₂ := (norm_nonneg _).trans (hU2 σ hσ)
      have h1 := csep_two_zero_lt hP hTDu hC1.le hL hLint hk hz hU20 hU2
      have h3 := hz1 hlt
      rw [Nat.add_sub_cancel_left] at h3
      have h4 : Czero * (‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1)) ≤
          C * ‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1) := by
        rw [mul_assoc C]
        exact mul_le_mul_of_nonneg_right (by rw [hC_def]; linarith) (by positivity)
      rw [← hCzero_def] at h1
      linarith
    · refine near_ne _ (b + j) ht le_rfl ?_ (tbound k ℓ j hjG hkS hlS)
      rw [csep_calgXi_add, calgXi_vecMul_pow, hX, csep_id_B hg]
  · -- `b' < b`, `h' = b`, `t = k + ℓA^{b−b'}`
    obtain ⟨j, rfl⟩ : ∃ j, b = b' + j := ⟨b - b', by omega⟩
    have hjG : j < G := by omega
    by_cases ht : ℓ ᵥ* (calgA β ^ j) + k = 0
    · have hz : calgXi β k = -(gen β ^ j * calgXi β ℓ) := by
        have := congrArg (calgXi β) ht
        rw [csep_calgXi_add, calgXi_vecMul_pow, csep_xi_zero] at this
        linear_combination this
      have h1 := csep_two_zero_gt hP hTDl hℓ hz hU1
      have h3 := hz2 hgt
      rw [Nat.add_sub_cancel_left] at h3
      have hY0 : 0 ≤ U₁ * ‖ℓ‖ ^ (dimP β - 1) := le_trans (by positivity) h1
      have h4 : 1 / c1 * (U₁ * ‖ℓ‖ ^ (dimP β - 1)) ≤ C * U₁ * ‖ℓ‖ ^ (dimP β - 1) := by
        rw [mul_assoc C]
        exact mul_le_mul_of_nonneg_right (by rw [hC_def]; linarith) hY0
      have h5 : β ^ j ≤ 1 / c1 * (U₁ * ‖ℓ‖ ^ (dimP β - 1)) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc1]; linarith
      linarith
    · refine near_ne _ (b' + j) ht (by omega) ?_ (tbound ℓ k j hjG hlS hkS)
      rw [csep_calgXi_add, calgXi_vecMul_pow, hX, csep_id_A hg]
      ring

end GelfondSarnak.PisotNumeration
