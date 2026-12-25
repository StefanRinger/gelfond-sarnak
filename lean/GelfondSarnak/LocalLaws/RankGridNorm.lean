import GelfondSarnak.LocalLaws.RankInnerStatements
import GelfondSarnak.PisotNumeration.CAlgNorm

/-!
# The norm bounds (cllt:pinner)

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, paragraph "Nonzero modes":
"Whenever `λ ≠ 0` one has (cllt:pinner) `β^{−h+w−2u}(JK₀')^{1−d} ≪ |λ| ≪ JK₀'β^{−w}`. For the
lower bound multiply `λ` by `β^{ℓ_max}` […]. A fixed integer multiple is in `𝒪` by
(c:trace-dual). All conjugates are `O_β(JK₀')` since only nonnegative powers of the contracting
conjugates now occur. The nonzero norm and `ℓ_max < h − w + 2u` give the bound, including when
`β` is a non-unit."

* `rgrid_one_le_prod_norm_emb`: `1 ≤ ∏_τ ‖τ x‖` for a nonzero algebraic integer (copy of
  `Subspace.one_le_prod_norm_emb`, `Subspace/TraceDualBounds.lean`);
* `rgrid_pinner`: part (i) of `PlltInnerPhaseStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A nonzero algebraic integer of `ℚ(β)` has `∏_τ ‖τ x‖ ≥ 1`. (Copy of
`GelfondSarnak.Subspace.one_le_prod_norm_emb`, `Subspace/TraceDualBounds.lean`.) -/
theorem rgrid_one_le_prod_norm_emb {x : Fld β} (hx : IsIntegral ℤ x) (h0 : x ≠ 0) :
    1 ≤ ∏ τ : Emb β, ‖τ x‖ := by
  have h := Algebra.norm_eq_prod_embeddings (K := ℚ) (E := ℂ) x
  rw [← norm_prod, ← h]
  have hN := Algebra.isIntegral_norm (K := ℚ) hx
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hN
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact (Algebra.norm_ne_zero_iff.2 h0) hn.symm
  rw [← hn, eq_ratCast, Complex.norm_ratCast]
  simp only [algebraMap_int_eq, eq_intCast, Rat.cast_intCast]
  exact_mod_cast Int.one_le_abs hn0

theorem rgrid_modeFreq_eq (k : Fin (dimP β) → ℤ) : modeFreq β k = xiF β k := rfl

theorem rgrid_norm_le_of_abs_le {n : ℕ} {k : Fin n → ℤ} {K : ℕ} (hk : ∀ p, |k p| ≤ (K : ℤ)) :
    ‖k‖ ≤ K := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  rw [Int.norm_eq_abs]
  exact_mod_cast hk p

/-- Paper: (cllt:pinner), part (i) of `PlltInnerPhaseStatement`. -/
theorem rgrid_pinner (hP : IsPisot β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j K : ℕ) (ℓ : Fin j → ℕ) (k : Fin j → Fin (dimP β) → ℤ)
        (ℓlo ℓhi : ℕ), 1 ≤ j → 1 ≤ K → (∀ ν p, |k ν p| ≤ (K : ℤ)) →
        (∀ ν, ℓlo ≤ ℓ ν ∧ ℓ ν ≤ ℓhi) →
        |∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹| ≤ C * j * K * (β ^ ℓlo)⁻¹ ∧
        (∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹ ≠ 0 →
          (β ^ ℓhi)⁻¹ ≤ C * ((j : ℝ) * K) ^ (dimP β - 1) *
            |∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹|) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨_c₁, C₁, _hc₁, hC₁, hξ⟩ := calg_trace_dual_real (β := β)
  obtain ⟨_c₂, C₂, _hc₂, hC₂, hσ⟩ := calg_trace_dual (β := β)
  obtain ⟨L, hL, hLint⟩ := calg_exists_dual_denom (β := β)
  have hLpos : (0 : ℝ) < |(L : ℝ)| := abs_pos.2 (by exact_mod_cast hL)
  set C₃ : ℝ := |(L : ℝ)| * (|(L : ℝ)| * C₂) ^ (dimP β - 1) with hC₃
  refine ⟨max 1 (max C₁ C₃), le_max_left _ _, ?_⟩
  intro j K ℓ k ℓlo ℓhi hj hK hk hℓ
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hkn : ∀ ν, ‖k ν‖ ≤ K := fun ν => rgrid_norm_le_of_abs_le (hk ν)
  set lam := ∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹ with hlam
  constructor
  · -- the upper bound
    calc |lam| ≤ ∑ ν, |modeFreq β (k ν) * (β ^ ℓ ν)⁻¹| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ν : Fin j, C₁ * K * (β ^ ℓlo)⁻¹ := by
          refine Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_inv, abs_of_pos (pow_pos hβ0 _), rgrid_modeFreq_eq]
          have h1 : |xiF β (k ν)| ≤ C₁ * K :=
            ((hξ (k ν)).1).trans (mul_le_mul_of_nonneg_left (hkn ν) hC₁.le)
          have h2 : (β ^ ℓ ν)⁻¹ ≤ (β ^ ℓlo)⁻¹ :=
            inv_anti₀ (pow_pos hβ0 _) (pow_le_pow_right₀ hβ.le (hℓ ν).1)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = j * (C₁ * K * (β ^ ℓlo)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ max 1 (max C₁ C₃) * j * K * (β ^ ℓlo)⁻¹ := by
          have : C₁ ≤ max 1 (max C₁ C₃) := le_trans (le_max_left _ _) (le_max_right _ _)
          have h0 : 0 ≤ (j : ℝ) * K * (β ^ ℓlo)⁻¹ := by positivity
          nlinarith
  · -- the lower bound by the norm
    intro hlam0
    set y : Fld β := (L : Fld β) * ∑ ν, calgXi β (k ν) * gen β ^ (ℓhi - ℓ ν) with hy
    have hyint : IsIntegral ℤ y := by
      have e : y = ∑ ν, ((L : Fld β) * calgXi β (k ν)) * gen β ^ (ℓhi - ℓ ν) := by
        rw [hy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ => by ring
      rw [e]
      refine IsIntegral.sum _ fun ν _ => IsIntegral.mul ?_ (isIntegral_gen.pow _)
      have e2 : (L : Fld β) * calgXi β (k ν) = ∑ p, (k ν p : Fld β) * ((L : Fld β) * dualB β p) := by
        simp only [calgXi, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [e2]
      exact IsIntegral.sum _ fun p _ => IsIntegral.mul (calg_isIntegral_intCast _) (hLint p)
    have hyreal : ((y : Fld β) : ℝ) = (L : ℝ) * β ^ ℓhi * lam := by
      rw [hy, hlam]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [coe_calgXi, coe_gen, ← rgrid_modeFreq_eq]
      have hle := (hℓ ν).2
      have : β ^ ℓhi = β ^ (ℓhi - ℓ ν) * β ^ ℓ ν := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [this]
      field_simp
    have hy0 : y ≠ 0 := by
      intro h0
      have : ((y : Fld β) : ℝ) = 0 := by rw [h0]; rfl
      rw [hyreal] at this
      have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL
      exact hlam0 (by
        rcases mul_eq_zero.1 this with h | h
        · rcases mul_eq_zero.1 h with h' | h'
          · exact absurd h' hLr
          · exact absurd h' (pow_ne_zero _ hβ0.ne')
        · exact h)
    have hprod := rgrid_one_le_prod_norm_emb hyint hy0
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (realEmb β))] at hprod
    have hreal : ‖realEmb β y‖ = |(L : ℝ)| * β ^ ℓhi * |lam| := by
      rw [realEmb_apply, Complex.norm_real, Real.norm_eq_abs, hyreal, abs_mul, abs_mul,
        abs_of_pos (pow_pos hβ0 _)]
    set M : ℝ := |(L : ℝ)| * C₂ * (j * K) with hM
    have hM0 : 0 ≤ M := by positivity
    have hother : ∀ τ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), ‖τ y‖ ≤ M := by
      intro τ hτ
      have hτ' := Finset.ne_of_mem_erase hτ
      have hgen := norm_emb_gen_lt_one hP τ hτ'
      rw [hy, map_mul, map_intCast, norm_mul, Complex.norm_intCast, hM, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [map_sum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ ν, ‖τ (calgXi β (k ν) * gen β ^ (ℓhi - ℓ ν))‖ ≤ ∑ _ν : Fin j, C₂ * K := by
            refine Finset.sum_le_sum fun ν _ => ?_
            rw [map_mul, map_pow, norm_mul, norm_pow]
            have h1 : ‖τ (calgXi β (k ν))‖ ≤ C₂ * K :=
              ((hσ (k ν) τ).1).trans (mul_le_mul_of_nonneg_left (hkn ν) hC₂.le)
            have h2 : ‖τ (gen β)‖ ^ (ℓhi - ℓ ν) ≤ 1 := pow_le_one₀ (norm_nonneg _) hgen.le
            have h3 : 0 ≤ C₂ * K := by positivity
            nlinarith [norm_nonneg (τ (calgXi β (k ν))), pow_nonneg (norm_nonneg (τ (gen β)))
              (ℓhi - ℓ ν)]
        _ = C₂ * (j * K) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hprod_le : ∏ τ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), ‖τ y‖ ≤
        M ^ (dimP β - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), ‖τ y‖
          ≤ ∏ _τ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β), M :=
            Finset.prod_le_prod₀ (fun τ _ => norm_nonneg _) hother
        _ = M ^ (dimP β - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, card_emb]
    rw [hreal] at hprod
    have hkey : 1 ≤ |(L : ℝ)| * β ^ ℓhi * |lam| * M ^ (dimP β - 1) :=
      hprod.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
    have hMeq : M ^ (dimP β - 1) = (|(L : ℝ)| * C₂) ^ (dimP β - 1) * ((j : ℝ) * K) ^ (dimP β - 1) := by
      rw [hM, mul_pow]
    rw [hMeq] at hkey
    have hpow : 0 < β ^ ℓhi := pow_pos hβ0 _
    rw [inv_le_iff_one_le_mul₀ hpow]
    have hC3le : C₃ ≤ max 1 (max C₁ C₃) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h0 : 0 ≤ ((j : ℝ) * K) ^ (dimP β - 1) * |lam| * β ^ ℓhi := by positivity
    calc (1 : ℝ) ≤ C₃ * (((j : ℝ) * K) ^ (dimP β - 1) * |lam| * β ^ ℓhi) := by
          rw [hC₃]; nlinarith
      _ ≤ max 1 (max C₁ C₃) * (((j : ℝ) * K) ^ (dimP β - 1) * |lam| * β ^ ℓhi) :=
          mul_le_mul_of_nonneg_right hC3le h0
      _ = max 1 (max C₁ C₃) * ((j : ℝ) * K) ^ (dimP β - 1) * |lam| * β ^ ℓhi := by ring

end GelfondSarnak.LocalLaws
