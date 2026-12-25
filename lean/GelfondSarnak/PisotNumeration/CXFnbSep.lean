import GelfondSarnak.PisotNumeration.CXFnbTarget
import GelfondSarnak.PisotNumeration.CSepMain
import GelfondSarnak.PisotNumeration.CNegTSep

/-!
# The new nonzero mixed rows of the negative retained window

Paper, proof of Lemma `c:negative-window`, "Nonzero lower rows":

* same-side mixed rows `k w_{h+u_0} + ℓ w_{R_{*,-}}` of a negative discarded window
  `h = −rW`, `r ≠ m_- − 1` ("For same-group ordinary rows at heights … on the same side, the
  extreme height dominates physically on the negative side … If `t = 0`, the height-gap
  calculation in Lemma c:pisot-separation gives the same conjugate-norm contradiction below the
  target, and `|ξ(k)| > Q^{7/5}` above it");
* central mixed rows `k w_c + ℓ w_{R_{*,-}}` ("after cancelling the common norm factor,
  `|ℓ A^{-R_{*,-}} B| ≫ β^{-R_{*,-}} Q^{-dη_*} > 2Q^{F_1}`").

Both are elementary (no `c:small-coefficients`). For the same side we argue at the negative
depths `j₁ = rW − u_0`, `j₂ = j_*`: a zero row gives `β^{j₁} ξ(k) + β^{j₂} ξ(ℓ) = q ∈ ℚ`; every
nonphysical conjugate is `O(Q² ρ^{(A_1−1)W}) < 1/|L|`, so `q = 0`, and the relation
`β^{|j₁ − j₂|} ξ(k) = −ξ(ℓ)` (resp. `ξ(k) = −β^{|j₁−j₂|} ξ(ℓ)`) contradicts the norm of `ξ(k)`
(`csep_two_zero_lt`, gap `≥ W/2 − u_0`) resp. `|ξ(k)| ≤ Q^{7/5}` (`csep_two_zero_gt`, gap
`≥ 3W/2`). The case `j₁ = j₂` does not occur.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `k w_{-j} = N_β^{M₀} (k A^j) B`. -/
theorem cxfnb_cnegW_row (M₀ j : ℕ) (k : Fin (dimP β) → ℤ) :
    k ᵥ* cnegW β M₀ j = ((calgNβ β : ℤ) ^ M₀) • ((k ᵥ* (calgA β ^ j)) ᵥ* calgB (1 : Fld β)) := by
  rw [cnegW, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul]

/-- Paper: c:negative-window, same-side mixed rows, core: `k w_{-j₁} + ℓ w_{-j₂} ≠ 0` for
`k, ℓ ≠ 0`, `j₁ ≠ j₂`, under the explicit size conditions. -/
theorem cxfnb_same_core (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k ℓ : Fin (dimP β) → ℤ) (M₀ j₁ j₂ : ℕ) (U₁ U₂ S : ℝ),
      k ≠ 0 → ℓ ≠ 0 → j₁ ≠ j₂ → |xiF β k| ≤ U₁ →
      (∀ τ : Emb β, τ ≠ realEmb β → ‖τ (calgXi β k)‖ ≤ U₂) → 0 ≤ U₂ →
      ‖k‖ + ‖ℓ‖ ≤ S → C * S * (csampRho β ^ j₁ + csampRho β ^ j₂) < 1 →
      (j₂ < j₁ → C * ‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1) < β ^ (j₁ - j₂)) →
      (j₁ < j₂ → C * U₁ * ‖ℓ‖ ^ (dimP β - 1) < β ^ (j₂ - j₁)) →
      k ᵥ* cnegW β M₀ j₁ + ℓ ᵥ* cnegW β M₀ j₂ ≠ 0 := by
  obtain ⟨c1, C1, hc1, hC1, hTD⟩ := calg_trace_dual (β := β)
  obtain ⟨L, hL, hLint⟩ := csep_xi_integral (β := β)
  obtain ⟨σ₀, hσ₀⟩ := csep_exists_nonphys hd
  have hLpos : 0 < |(L : ℝ)| := abs_pos.2 (by exact_mod_cast hL)
  set Cz : ℝ := |(L : ℝ)| ^ dimP β * C1 * (C1 + 1) ^ (dimP β - 1) with hCzdef
  have hCz0 : 0 < Cz := by positivity
  refine ⟨|(L : ℝ)| * C1 + Cz + 1 / c1 + 1, by positivity, ?_⟩
  intro k ℓ M₀ j₁ j₂ U₁ U₂ S hk hℓ hne hU1 hU2 hU20 hS hsmall hlt hgt h0
  set C := |(L : ℝ)| * C1 + Cz + 1 / c1 + 1 with hC
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hg := calg_gen_ne_zero hP
  have hN : ((calgNβ β : ℤ) ^ M₀) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (calgNβ_pos hβ0).ne')
  have hρ0 := (csep_rho_pos hP hd).le
  -- the row vanishes iff `m B = 0`
  set m : Fin (dimP β) → ℤ := k ᵥ* (calgA β ^ j₁) + ℓ ᵥ* (calgA β ^ j₂) with hm
  rw [cxfnb_cnegW_row, cxfnb_cnegW_row, ← smul_add, ← Matrix.add_vecMul] at h0
  have h1 : m ᵥ* calgB (1 : Fld β) = 0 := (smul_eq_zero.1 h0).resolve_left hN
  obtain ⟨q, hq⟩ := (calg_rowB_eq_zero_iff (1 : Fld β) m).1 h1
  rw [div_one] at hq
  have hxi : calgXi β m = gen β ^ j₁ * calgXi β k + gen β ^ j₂ * calgXi β ℓ := by
    rw [hm, cnegT_calgXi_add, calgXi_vecMul_pow, calgXi_vecMul_pow]
  -- `q = 0`
  have hq0 : q = 0 := by
    by_contra hq0
    have hint : IsIntegral ℤ (algebraMap ℚ (Fld β) ((L : ℚ) * q)) := by
      rw [map_mul, map_intCast, ← hq]; exact hLint m
    rw [isIntegral_algebraMap_iff] at hint
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    have hLq : (1 : ℝ) ≤ |(L : ℝ)| * |(q : ℝ)| := by
      have hn0 : n ≠ 0 := by
        rintro rfl
        have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast hL
        simp only [map_zero] at hn
        exact mul_ne_zero hL0 hq0 hn.symm
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
        exact_mod_cast this
      have h2 : (n : ℝ) = (L : ℝ) * (q : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) hn
        simpa using this
      rw [← abs_mul, ← h2]; exact h1
    -- the nonphysical conjugate
    have hσq : σ₀ (calgXi β m) = (q : ℂ) := by rw [hq, AlgHom.commutes]; simp
    have hσb : ‖σ₀ (calgXi β m)‖ ≤ C1 * S * (csampRho β ^ j₁ + csampRho β ^ j₂) := by
      rw [hxi, map_add, map_mul, map_mul, map_pow, map_pow]
      have hs := csep_le_rho hσ₀
      have hsj : ∀ j : ℕ, ‖σ₀ (gen β) ^ j‖ ≤ csampRho β ^ j := fun j => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs j
      have hk' : ‖σ₀ (calgXi β k)‖ ≤ C1 * S :=
        (hTD k σ₀).1.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ℓ]) hC1.le)
      have hl' : ‖σ₀ (calgXi β ℓ)‖ ≤ C1 * S :=
        (hTD ℓ σ₀).1.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg k]) hC1.le)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have e1 := mul_le_mul (hsj j₁) hk' (norm_nonneg _) (pow_nonneg hρ0 _)
      have e2 := mul_le_mul (hsj j₂) hl' (norm_nonneg _) (pow_nonneg hρ0 _)
      nlinarith
    rw [hσq, show ‖(q : ℂ)‖ = |(q : ℝ)| by rw [← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs]] at hσb
    have hS0 : 0 ≤ S := le_trans (by positivity) hS
    have h3 : |(L : ℝ)| * |(q : ℝ)| ≤ |(L : ℝ)| * (C1 * S * (csampRho β ^ j₁ + csampRho β ^ j₂)) :=
      mul_le_mul_of_nonneg_left hσb (abs_nonneg _)
    have h4 : |(L : ℝ)| * C1 ≤ C := by
      have : 0 ≤ Cz + 1 / c1 + 1 := by positivity
      linarith
    have h5 : 0 ≤ S * (csampRho β ^ j₁ + csampRho β ^ j₂) := by positivity
    have h6 : |(L : ℝ)| * C1 * (S * (csampRho β ^ j₁ + csampRho β ^ j₂)) ≤
        C * (S * (csampRho β ^ j₁ + csampRho β ^ j₂)) := mul_le_mul_of_nonneg_right h4 h5
    nlinarith
  rw [hq0, map_zero] at hq
  have hz : gen β ^ j₁ * calgXi β k + gen β ^ j₂ * calgXi β ℓ = 0 := by rw [← hxi, hq]
  rcases Nat.lt_or_ge j₂ j₁ with h21 | h12
  · -- the target is above: `β^D ξ(k) = −ξ(ℓ)`
    obtain ⟨D, rfl⟩ : ∃ D, j₁ = j₂ + D := ⟨j₁ - j₂, by omega⟩
    have hz' : gen β ^ D * calgXi β k = -calgXi β ℓ := by
      have e : gen β ^ j₂ * (gen β ^ D * calgXi β k + calgXi β ℓ) = 0 := by
        rw [← hz]; ring
      have := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ hg)
      linear_combination this
    have hTDu : ∀ (m : Fin (dimP β) → ℤ) (τ : Emb β), ‖τ (calgXi β m)‖ ≤ C1 * ‖m‖ :=
      fun m τ => (hTD m τ).1
    have hb := csep_two_zero_lt hP hTDu hC1.le hL hLint hk hz' hU20 hU2
    have hlt' := hlt h21
    rw [show j₂ + D - j₂ = D by omega] at hlt'
    have hCzC : Cz ≤ C := by
      have : 0 ≤ |(L : ℝ)| * C1 + 1 / c1 + 1 := by positivity
      linarith
    have h0' : 0 ≤ ‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1) := by
      have : 0 ≤ U₂ + ‖ℓ‖ := by linarith [norm_nonneg ℓ]
      positivity
    have : Cz * (‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1)) ≤ C * ‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1) := by
      rw [mul_assoc C]; exact mul_le_mul_of_nonneg_right hCzC h0'
    rw [← hCzdef] at hb
    linarith
  · rcases Nat.lt_or_ge j₁ j₂ with h12' | h21'
    · -- the target is below: `ξ(k) = −β^D ξ(ℓ)`
      obtain ⟨D, rfl⟩ : ∃ D, j₂ = j₁ + D := ⟨j₂ - j₁, by omega⟩
      have hz' : calgXi β k = -(gen β ^ D * calgXi β ℓ) := by
        have e : gen β ^ j₁ * (calgXi β k + gen β ^ D * calgXi β ℓ) = 0 := by
          rw [← hz]; ring
        have := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ hg)
        linear_combination this
      have hTDl : ∀ (m : Fin (dimP β) → ℤ) (τ : Emb β), m ≠ 0 →
          c1 ≤ ‖τ (calgXi β m)‖ * ‖m‖ ^ (dimP β - 1) := fun m τ hm => (hTD m τ).2 hm
      have hb := csep_two_zero_gt hP hTDl hℓ hz' hU1
      have hgt' := hgt h12'
      rw [show j₁ + D - j₁ = D by omega] at hgt'
      have hU10 : 0 ≤ U₁ := (abs_nonneg _).trans hU1
      have hc : 1 / c1 ≤ C := by
        have : 0 ≤ |(L : ℝ)| * C1 + Cz + 1 := by positivity
        linarith
      have h0' : 0 ≤ U₁ * ‖ℓ‖ ^ (dimP β - 1) := by positivity
      have h7 : 1 / c1 * (U₁ * ‖ℓ‖ ^ (dimP β - 1)) ≤ C * U₁ * ‖ℓ‖ ^ (dimP β - 1) := by
        rw [mul_assoc C]; exact mul_le_mul_of_nonneg_right hc h0'
      have h8 : U₁ * ‖ℓ‖ ^ (dimP β - 1) < c1 * β ^ D := by
        have : 1 / c1 * (U₁ * ‖ℓ‖ ^ (dimP β - 1)) < β ^ D := by linarith
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hc1] at this
        linarith
      linarith
    · exact hne (by omega)

/-- Paper: c:negative-window, central mixed rows, core: `N_β^{M₀−b₀} k' + ℓ w_{-j} ≠ 0`
for `ℓ ≠ 0`, `b₀ ≤ M₀`, when `(C₂|k'| + C₁|ℓ|)|ℓ|^{d−1} < c₁ β^j`. -/
theorem cxfnb_cent_core (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ c₁ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ (k' : Fin (dimP β - 1) → ℤ)
      (ℓ : Fin (dimP β) → ℤ) (M₀ b₀ j : ℕ), ℓ ≠ 0 → b₀ ≤ M₀ →
      (C₂ * ‖k'‖ + C₁ * ‖ℓ‖) * ‖ℓ‖ ^ (dimP β - 1) < c₁ * β ^ j →
      ((calgNβ β : ℤ) ^ (M₀ - b₀)) • k' + ℓ ᵥ* cnegW β M₀ j ≠ 0 := by
  obtain ⟨c1, C1, hc1, hC1, hTD⟩ := calg_trace_dual (β := β)
  obtain ⟨C2, hC2, hrow⟩ := calg_rowB_bound (β := β) (1 : Fld β)
  obtain ⟨σ₀, hσ₀⟩ := csep_exists_nonphys hd
  refine ⟨c1, C1, C2, hc1, hC1, hC2, fun k' ℓ M₀ b₀ j hℓ hb hlt h0 => ?_⟩
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hβp : 0 < β := by linarith [hP.2.1]
  set n : ℤ := (calgNβ β : ℤ) with hn
  have hn1 : (1 : ℤ) ≤ n := by
    have : 1 ≤ calgNβ β := calgNβ_pos hβ0
    rw [hn]; exact_mod_cast this
  set m : Fin (dimP β) → ℤ := ℓ ᵥ* (calgA β ^ j) with hm
  set x := m ᵥ* calgB (1 : Fld β) with hx
  rw [cxfnb_cnegW_row] at h0
  have hsplit : n ^ M₀ = n ^ (M₀ - b₀) * n ^ b₀ := by rw [← pow_add]; congr 1; omega
  rw [hsplit, mul_smul, ← smul_add] at h0
  have h1 : k' + n ^ b₀ • x = 0 := (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by omega))
  -- `|x| ≤ |k'|`
  have hxk : ‖x‖ ≤ ‖k'‖ := by
    have e : k' = -(n ^ b₀ • x) := by rw [eq_neg_iff_add_eq_zero]; exact h1
    rw [e, norm_neg]
    have hnb : (1 : ℝ) ≤ ‖n ^ b₀‖ := by
      rw [norm_pow, Int.norm_eq_abs]
      exact one_le_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast hn1.trans (le_abs_self _))
    rw [norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) hnb
  -- the comparison of the embeddings of `ξ(m) = β^j ξ(ℓ)`
  have hb2 := hrow m σ₀
  simp only [div_one] at hb2
  have hreal : ((calgXi β m : Fld β) : ℝ) = β ^ j * xiF β ℓ := by
    rw [coe_calgXi, hm, calg_xiF_vecMul_pow]
  have hσ : ‖σ₀ (calgXi β m)‖ ≤ C1 * ‖ℓ‖ := by
    rw [hm, calgXi_vecMul_pow, map_mul, map_pow, norm_mul, norm_pow]
    have hs := (norm_emb_gen_lt_one hP σ₀ hσ₀).le
    have h1 : ‖σ₀ (gen β)‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    calc ‖σ₀ (gen β)‖ ^ j * ‖σ₀ (calgXi β ℓ)‖ ≤ 1 * (C1 * ‖ℓ‖) :=
          mul_le_mul h1 (hTD ℓ σ₀).1 (norm_nonneg _) zero_le_one
      _ = C1 * ‖ℓ‖ := one_mul _
  have hlow : c1 ≤ |xiF β ℓ| * ‖ℓ‖ ^ (dimP β - 1) := by
    have := (hTD ℓ (realEmb β)).2 hℓ
    rwa [realEmb_apply, coe_calgXi, Complex.norm_real, Real.norm_eq_abs] at this
  have htri : β ^ j * |xiF β ℓ| ≤ C2 * ‖k'‖ + C1 * ‖ℓ‖ := by
    have h3 : ‖(((calgXi β m : Fld β) : ℝ) : ℂ)‖ ≤
        ‖σ₀ (calgXi β m) - (((calgXi β m : Fld β) : ℝ) : ℂ)‖ + ‖σ₀ (calgXi β m)‖ := by
      have := norm_sub_le (σ₀ (calgXi β m)) (σ₀ (calgXi β m) - (((calgXi β m : Fld β) : ℝ) : ℂ))
      rw [sub_sub_cancel] at this
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, hreal, abs_mul,
      abs_of_pos (pow_pos hβp _)] at h3
    have h4 : C2 * ‖x‖ ≤ C2 * ‖k'‖ := mul_le_mul_of_nonneg_left hxk hC2.le
    rw [hreal, ← hx] at hb2
    linarith
  have hl0 : 0 ≤ ‖ℓ‖ ^ (dimP β - 1) := by positivity
  have h5 : c1 * β ^ j ≤ (C2 * ‖k'‖ + C1 * ‖ℓ‖) * ‖ℓ‖ ^ (dimP β - 1) := by
    calc c1 * β ^ j ≤ |xiF β ℓ| * ‖ℓ‖ ^ (dimP β - 1) * β ^ j :=
          mul_le_mul_of_nonneg_right hlow (pow_nonneg hβp.le _)
      _ = (β ^ j * |xiF β ℓ|) * ‖ℓ‖ ^ (dimP β - 1) := by ring
      _ ≤ (C2 * ‖k'‖ + C1 * ‖ℓ‖) * ‖ℓ‖ ^ (dimP β - 1) := mul_le_mul_of_nonneg_right htri hl0
  linarith

end GelfondSarnak.PisotNumeration
