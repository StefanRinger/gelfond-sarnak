import GelfondSarnak.PisotNumeration.CAlgOmega

/-!
# Rows `k w_b` at positive heights (Paper, `c:pisot-separation`, case (P) core)

The parameter block of Section `c:pisot-lower` puts `w_b = N_β^{M_0} A^{−b} B`, integral for
`0 ≤ b ≤ M_0` (case (P) uses only nonnegative heights). The proof of `c:pisot-separation`
rests on: "For a positive height at least `(A_1 − 1)W`, a nonphysical image of `ξ(k)β^{−b}`
dominates its physical image, by the norm bound. This proves part 1. Also
`|ℓA^{−R_*}B| ≫ N^{.19ν} Q^{−(d−1)η_*}` … this proves part 3."

This file proves these two size statements with explicit (parameter-free) hypotheses; the
choice `b ≥ (A_1 − 1)W`, `|k| ≤ Q^{200d}` of the paper is then a numerical check.

* `calgW c M₀ b = N_β^{M₀−b} (N_β A^{−1})^b B`, with `A^b w_b = N_β^{M₀} B` (`calgW_spec`):
  `w_b = N_β^{M₀} A^{−b} B` is integral for `0 ≤ b ≤ M₀`;
* `calgXi_vecMul_AinvN_pow`: `ξ(k (N_βA^{−1})^b) = (N_β/β)^b ξ(k)`;
* `calg_sep_rowW_ne_zero` (part 1 core): if `C|k|^d |σ(β)|^b < β^b` for one nonphysical
  embedding `σ`, then `k w_b ≠ 0` (`0 ≤ b ≤ M₀`, `k ≠ 0`);
* `calg_sep_row_lower` (part 3 core): `c₀ (N_β/|σ(β)|)^b ≤ |ℓ|^{d−1}(C₀|ℓ|(N_β/β)^b +
  C₂ |ℓ (N_βA^{−1})^b B|)`, i.e. `|ℓ A^{−b} B| ≫ |ℓ|^{1−d}|σ(β)|^{−b} − O(|ℓ| β^{−b})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial Module Matrix

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

theorem calgXi_smul (n : ℤ) (k : Fin (dimP β) → ℤ) : calgXi β (n • k) = (n : Fld β) * calgXi β k := by
  unfold calgXi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- `ξ(k · N_βA^{−1}) = (N_β/β) ξ(k)`. -/
theorem calgXi_vecMul_AinvN (hβ0 : β ≠ 0) (k : Fin (dimP β) → ℤ) :
    calgXi β (k ᵥ* calgAinvN β) = (calgNβ β : Fld β) * (gen β)⁻¹ * calgXi β k := by
  have hg : gen β ≠ 0 := fun h => hβ0 (by rw [← coe_gen β, h]; rfl)
  have h := calgXi_vecMul (β := β) (k ᵥ* calgAinvN β)
  rw [vecMul_vecMul, calgAinvN_mul, vecMul_smul, vecMul_one, calgXi_smul] at h
  push_cast at h
  field_simp
  rw [h]
  ring

/-- `ξ(k (N_βA^{−1})^b) = (N_β/β)^b ξ(k)`. -/
theorem calgXi_vecMul_AinvN_pow (hβ0 : β ≠ 0) (k : Fin (dimP β) → ℤ) (b : ℕ) :
    calgXi β (k ᵥ* (calgAinvN β ^ b)) = ((calgNβ β : Fld β) * (gen β)⁻¹) ^ b * calgXi β k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, ← vecMul_vecMul, calgXi_vecMul_AinvN hβ0, ih, pow_succ]
    ring

variable (c : Fld β)

/-- Paper: parameter block of c:pisot-lower. `w_b = N_β^{M₀} A^{−b} B` for `0 ≤ b ≤ M₀`, as
the integral matrix `N_β^{M₀−b} (N_βA^{−1})^b B`. -/
def calgW (M₀ b : ℕ) : Matrix (Fin (dimP β)) (Fin (dimP β - 1)) ℤ :=
  ((calgNβ β : ℤ) ^ (M₀ - b)) • (calgAinvN β ^ b * calgB c)

/-- Paper: parameter block of c:pisot-lower. `A^b w_b = N_β^{M₀} B` for `b ≤ M₀`: the
integral matrix `calgW` is `N_β^{M₀} A^{−b} B`. -/
theorem calgW_spec {M₀ b : ℕ} (hb : b ≤ M₀) :
    calgA β ^ b * calgW c M₀ b = ((calgNβ β : ℤ) ^ M₀) • calgB c := by
  rw [calgW, Matrix.mul_smul, ← Matrix.mul_assoc, (calgAinvN_pow_mul b).2, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, ← pow_add, Nat.sub_add_cancel hb]

/-- The rows of `w_b` vanish exactly when the rows of `(N_βA^{−1})^b B` do. -/
theorem calg_rowW_eq_zero_iff (hβ0 : β ≠ 0) (M₀ b : ℕ) (k : Fin (dimP β) → ℤ) :
    k ᵥ* calgW c M₀ b = 0 ↔ (k ᵥ* (calgAinvN β ^ b)) ᵥ* calgB c = 0 := by
  have hN : ((calgNβ β : ℤ) ^ (M₀ - b)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (calgNβ_pos hβ0).ne')
  rw [calgW, vecMul_smul, vecMul_vecMul]
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left hN
  · intro h
    rw [h, smul_zero]

/-- Comparison of a nonphysical and the physical conjugate of `ξ(t)/c` for
`t = k (N_βA^{−1})^b`. -/
theorem calg_sep_conj_bounds (hP : IsPisot β) (hc : c ≠ 0) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ (k : Fin (dimP β) → ℤ) (b : ℕ) (σ : Emb β), k ≠ 0 →
      c₀ * ((calgNβ β : ℝ) / ‖σ (gen β)‖) ^ b ≤
          ‖σ (calgXi β (k ᵥ* (calgAinvN β ^ b)) / c)‖ * ‖k‖ ^ (dimP β - 1) ∧
        |((calgXi β (k ᵥ* (calgAinvN β ^ b)) / c : Fld β) : ℝ)| ≤
          C₀ * ‖k‖ * ((calgNβ β : ℝ) / β) ^ b := by
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  obtain ⟨c1, C1, hc1, hC1, hTD⟩ := calg_trace_dual (β := β)
  have hcR : ((c : Fld β) : ℝ) ≠ 0 := fun h => hc (Subtype.val_injective (by simpa using h))
  set S : ℝ := ∑ τ : Emb β, ‖τ c‖ + 1
  have hS : 0 < S := by positivity
  have hσc : ∀ σ : Emb β, 0 < ‖σ c‖ ∧ ‖σ c‖ ≤ S := fun σ => by
    refine ⟨norm_pos_iff.2 ((_root_.map_ne_zero σ).2 hc), ?_⟩
    have := Finset.single_le_sum (f := fun τ : Emb β => ‖τ c‖) (fun τ _ => norm_nonneg _)
      (Finset.mem_univ σ)
    simp only [S]
    linarith
  refine ⟨c1 / S, C1 / |((c : Fld β) : ℝ)|, by positivity,
    div_pos hC1 (abs_pos.2 hcR), fun k b σ hk => ⟨?_, ?_⟩⟩
  · have e1 : ‖σ (calgXi β (k ᵥ* (calgAinvN β ^ b)) / c)‖ =
        ((calgNβ β : ℝ) / ‖σ (gen β)‖) ^ b * ‖σ (calgXi β k)‖ / ‖σ c‖ := by
      rw [calgXi_vecMul_AinvN_pow hβ0, map_div₀, map_mul, map_pow, map_mul, map_inv₀,
        map_natCast, norm_div, norm_mul, norm_pow, norm_mul, norm_inv, Complex.norm_natCast]
      ring
    rw [e1]
    have h1 := (hTD k σ).2 hk
    have hσ := hσc σ
    have hY : 0 ≤ ((calgNβ β : ℝ) / ‖σ (gen β)‖) ^ b := by positivity
    have h2 : c1 / S ≤ ‖σ (calgXi β k)‖ * ‖k‖ ^ (dimP β - 1) / ‖σ c‖ := by
      rw [div_le_div_iff₀ hS hσ.1]
      have : 0 ≤ ‖σ (calgXi β k)‖ * ‖k‖ ^ (dimP β - 1) := by positivity
      nlinarith [hσ.2]
    calc c1 / S * ((calgNβ β : ℝ) / ‖σ (gen β)‖) ^ b
        ≤ ‖σ (calgXi β k)‖ * ‖k‖ ^ (dimP β - 1) / ‖σ c‖ *
          ((calgNβ β : ℝ) / ‖σ (gen β)‖) ^ b := mul_le_mul_of_nonneg_right h2 hY
      _ = _ := by ring
  · have hr := (hTD k (realEmb β)).1
    rw [realEmb_apply, coe_calgXi, Complex.norm_real, Real.norm_eq_abs] at hr
    have e : ((calgXi β (k ᵥ* (calgAinvN β ^ b)) / c : Fld β) : ℝ) =
        ((calgNβ β : ℝ) / β) ^ b * xiF β k / ((c : Fld β) : ℝ) := by
      rw [calgXi_vecMul_AinvN_pow hβ0]
      push_cast
      rw [coe_calgXi, coe_gen]
      ring
    rw [e, abs_div, abs_mul, abs_pow, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
      (by linarith [hP.2.1] : (0 : ℝ) ≤ β)), div_le_iff₀ (abs_pos.2 hcR)]
    have hNβ : 0 ≤ ((calgNβ β : ℝ) / β) ^ b :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith [hP.2.1])) _
    calc ((calgNβ β : ℝ) / β) ^ b * |xiF β k| ≤ ((calgNβ β : ℝ) / β) ^ b * (C1 * ‖k‖) :=
          mul_le_mul_of_nonneg_left hr hNβ
      _ = C1 / |((c : Fld β) : ℝ)| * ‖k‖ * ((calgNβ β : ℝ) / β) ^ b * |((c : Fld β) : ℝ)| := by
          field_simp

/-- Paper: c:pisot-separation, part 1, core (positive heights, case (P)). There is `C` such
that `k w_b ≠ 0` whenever `k ≠ 0`, `b ≤ M₀`, and `C|k|^d |σ(β)|^b < β^b` at one nonphysical
embedding `σ` (the nonphysical image of `ξ(k)β^{−b}` dominates its physical image). -/
theorem calg_sep_rowW_ne_zero (hP : IsPisot β) (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin (dimP β) → ℤ) (M₀ b : ℕ) (σ : Emb β), k ≠ 0 →
      C * ‖k‖ ^ dimP β * ‖σ (gen β)‖ ^ b < β ^ b → k ᵥ* calgW c M₀ b ≠ 0 := by
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hβpos : 0 < β := by linarith [hP.2.1]
  obtain ⟨c₀, C₀, hc₀, hC₀, hb⟩ := calg_sep_conj_bounds c hP hc
  refine ⟨C₀ / c₀, div_pos hC₀ hc₀, fun k M₀ b σ hk hlt h0 => ?_⟩
  rw [calg_rowW_eq_zero_iff c hβ0, calg_rowB_eq_zero_iff] at h0
  obtain ⟨q, hq⟩ := h0
  obtain ⟨h1, h2⟩ := hb k b σ hk
  set x := calgXi β (k ᵥ* (calgAinvN β ^ b)) / c
  -- `x` is rational, so all its conjugates coincide
  have hσx : σ x = ((x : ℝ) : ℂ) := by
    rw [hq, AlgHom.commutes]
    simp
  rw [hσx, Complex.norm_real, Real.norm_eq_abs] at h1
  have hk1 := calg_one_le_norm hk
  have hN : (0 : ℝ) < calgNβ β := by exact_mod_cast calgNβ_pos hβ0
  have hσg : 0 < ‖σ (gen β)‖ := norm_pos_iff.2 ((_root_.map_ne_zero σ).2 (calg_gen_ne_zero hP))
  -- combine: `c₀ (N/|σβ|)^b ≤ C₀ |k|^d (N/β)^b`
  have h3 : c₀ * ((calgNβ β : ℝ) / ‖σ (gen β)‖) ^ b ≤
      C₀ * ‖k‖ ^ dimP β * ((calgNβ β : ℝ) / β) ^ b := by
    calc c₀ * ((calgNβ β : ℝ) / ‖σ (gen β)‖) ^ b ≤ |(x : ℝ)| * ‖k‖ ^ (dimP β - 1) := h1
      _ ≤ C₀ * ‖k‖ * ((calgNβ β : ℝ) / β) ^ b * ‖k‖ ^ (dimP β - 1) := by gcongr
      _ = C₀ * ‖k‖ ^ dimP β * ((calgNβ β : ℝ) / β) ^ b := by
          have hd : ‖k‖ ^ dimP β = ‖k‖ * ‖k‖ ^ (dimP β - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel calg_dimP_pos]
          rw [hd]
          ring
  rw [div_pow, div_pow] at h3
  have hpN : 0 < (calgNβ β : ℝ) ^ b := by positivity
  have hpσ : 0 < ‖σ (gen β)‖ ^ b := by positivity
  have hpβ : 0 < β ^ b := by positivity
  have h4 : c₀ * β ^ b ≤ C₀ * ‖k‖ ^ dimP β * ‖σ (gen β)‖ ^ b := by
    have h5 := h3
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hpσ hpβ] at h5
    have : c₀ * β ^ b * (calgNβ β : ℝ) ^ b ≤
        C₀ * ‖k‖ ^ dimP β * ‖σ (gen β)‖ ^ b * (calgNβ β : ℝ) ^ b := by nlinarith
    exact le_of_mul_le_mul_right this hpN
  have h6 : C₀ / c₀ * ‖k‖ ^ dimP β * ‖σ (gen β)‖ ^ b * c₀ =
      C₀ * ‖k‖ ^ dimP β * ‖σ (gen β)‖ ^ b := by field_simp
  nlinarith

/-- Paper: c:pisot-separation, part 3, core: a lower bound for the rows `ℓA^{−b}B`,
`|ℓ (N_βA^{−1})^b B| ≫ |ℓ|^{1−d} (N_β/|σ(β)|)^b − O(|ℓ| (N_β/β)^b)`, stated multiplied out. -/
theorem calg_sep_row_lower (hP : IsPisot β) (hc : c ≠ 0) :
    ∃ c₀ C₀ C₂ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < C₂ ∧ ∀ (ℓ : Fin (dimP β) → ℤ) (b : ℕ) (σ : Emb β),
      ℓ ≠ 0 → c₀ * ((calgNβ β : ℝ) / ‖σ (gen β)‖) ^ b ≤
        ‖ℓ‖ ^ (dimP β - 1) * (C₀ * ‖ℓ‖ * ((calgNβ β : ℝ) / β) ^ b +
          C₂ * ‖(ℓ ᵥ* (calgAinvN β ^ b)) ᵥ* calgB c‖) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hb⟩ := calg_sep_conj_bounds c hP hc
  obtain ⟨C₂, hC₂, hrow⟩ := calg_rowB_bound (β := β) c
  refine ⟨c₀, C₀, C₂, hc₀, hC₀, hC₂, fun ℓ b σ hℓ => ?_⟩
  obtain ⟨h1, h2⟩ := hb ℓ b σ hℓ
  set t := ℓ ᵥ* (calgAinvN β ^ b)
  have h3 := hrow t σ
  have h4 : ‖σ (calgXi β t / c)‖ ≤ |((calgXi β t / c : Fld β) : ℝ)| + C₂ * ‖t ᵥ* calgB c‖ := by
    have := norm_sub_norm_le (σ (calgXi β t / c)) (((calgXi β t / c : Fld β) : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hp : 0 ≤ ‖ℓ‖ ^ (dimP β - 1) := by positivity
  calc c₀ * ((calgNβ β : ℝ) / ‖σ (gen β)‖) ^ b ≤ ‖σ (calgXi β t / c)‖ * ‖ℓ‖ ^ (dimP β - 1) := h1
    _ ≤ (|((calgXi β t / c : Fld β) : ℝ)| + C₂ * ‖t ᵥ* calgB c‖) * ‖ℓ‖ ^ (dimP β - 1) := by
        gcongr
    _ ≤ (C₀ * ‖ℓ‖ * ((calgNβ β : ℝ) / β) ^ b + C₂ * ‖t ᵥ* calgB c‖) * ‖ℓ‖ ^ (dimP β - 1) := by
        gcongr
    _ = _ := by ring

end GelfondSarnak.PisotNumeration
