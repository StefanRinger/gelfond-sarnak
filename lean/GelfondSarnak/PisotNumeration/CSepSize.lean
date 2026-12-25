import GelfondSarnak.PisotNumeration.CSepMixed

/-!
# Sizes of rows (Paper, proof of `c:pisot-separation`, last paragraph)

"Finally `N_β < β`, and every nonphysical conjugate has modulus at least `1/β` … Thus
`‖A^j‖ ≪ β^{|j|}` for all integral `j`. These facts and `ε < ν/(10^5F_2)` bound the stated rows
by `N^{10A_1}`."

* `csep_norm_le_of_conj`: `|k| ≤ D U` when all conjugates of `ξ(k)` are at most `U`
  (`k_i = Tr(ξ(k)β^i)`); this bounds the anisotropic range of part 2;
* `csep_rowW_norm_le`: `|k w_b| ≤ D β^{M₀} |k|` for `b ≤ M₀`;
* `csep_Nsmul_norm_le`: `|N_β^{M₀−b₀} k'| ≤ β^{M₀} |k'|`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

/-- `|k| ≤ D U` when every conjugate of `ξ(k)` has modulus at most `U`. -/
theorem csep_norm_le_of_conj :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : Fin (dimP β) → ℤ) (U : ℝ), 0 ≤ U →
      (∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ U) → ‖k‖ ≤ D * U := by
  set M : ℝ := ∑ τ : Emb β, ‖τ (gen β)‖ + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ τ : Emb β, ‖τ (gen β)‖ := by positivity
    linarith
  refine ⟨(dimP β) * M ^ dimP β + 1, by positivity, fun k U hU hk => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Int.norm_eq_abs]
  have htr := calg_trace_calgXi k i
  have hs := trace_eq_sum (β := β) (calgXi β k * gen β ^ (i : ℕ))
  rw [htr] at hs
  have hki : ((k i : ℝ) : ℂ) = ∑ ψ : Emb β, ψ (calgXi β k) * ψ (gen β) ^ (i : ℕ) := by
    have e : ∀ ψ : Emb β, ψ (calgXi β k) * ψ (gen β) ^ (i : ℕ) =
        ψ (calgXi β k * gen β ^ (i : ℕ)) := fun ψ => by rw [map_mul, map_pow]
    simp_rw [e]
    rw [← hs]
    push_cast
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hki]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ψ : Emb β, ‖ψ (calgXi β k) * ψ (gen β) ^ (i : ℕ)‖ ≤ U * M ^ dimP β := by
    intro ψ
    rw [norm_mul, norm_pow]
    refine mul_le_mul (hk ψ) ?_ (by positivity) hU
    calc ‖ψ (gen β)‖ ^ (i : ℕ) ≤ M ^ (i : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) (calg_norm_emb_gen_le ψ) _
      _ ≤ M ^ dimP β := pow_le_pow_right₀ hM1 i.2.le
  refine (Finset.sum_le_sum fun ψ _ => hterm ψ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_emb, nsmul_eq_mul]
  nlinarith [mul_nonneg hU (by positivity : (0 : ℝ) ≤ M ^ dimP β)]

variable (c : Fld β)

/-- `|k w_b| ≤ D β^{M₀} |k|` for `b ≤ M₀` (`d ≥ 2`, so that `N_β < β`). -/
theorem csep_rowW_norm_le (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : Fin (dimP β) → ℤ) (M₀ b : ℕ), b ≤ M₀ →
      ‖k ᵥ* calgW c M₀ b‖ ≤ D * β ^ M₀ * ‖k‖ := by
  obtain ⟨Cp, hCp, hpow⟩ := csep_vecMul_pow_le hP
  set EB : ℝ := ∑ i, ∑ m, |(calgB c i m : ℝ)| + 1 with hEB
  have hEB0 : 0 < EB := by positivity
  have hEBe : ∀ i m, |(calgB c i m : ℝ)| ≤ EB := fun i m => by
    have h1 : |(calgB c i m : ℝ)| ≤ ∑ m', |(calgB c i m' : ℝ)| :=
      Finset.single_le_sum (f := fun m' => |(calgB c i m' : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ m)
    have h2 : ∑ m', |(calgB c i m' : ℝ)| ≤ ∑ i', ∑ m', |(calgB c i' m' : ℝ)| :=
      Finset.single_le_sum (f := fun i' => ∑ m', |(calgB c i' m' : ℝ)|)
        (fun _ _ => by positivity) (Finset.mem_univ i)
    linarith
  have hβ1 : 1 ≤ β := hP.2.1.le
  have hNβ := (csep_Nbeta_lt hP hd).le
  refine ⟨(dimP β) * EB * Cp + 1, by positivity, fun k M₀ b hb => ?_⟩
  rw [csep_rowW_eq_vecMul_B, smul_vecMul]
  refine (norm_smul_le _ _).trans ?_
  rw [norm_pow, Int.norm_natCast]
  have h1 := csep_norm_vecMul_le (k ᵥ* (calgAinvN β ^ b)) (calgB c) hEB0.le hEBe
  have h2 := (hpow b k).2
  have h3 : (calgNβ β : ℝ) ^ (M₀ - b) ≤ β ^ (M₀ - b) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hNβ _
  have h4 : β ^ (M₀ - b) * β ^ b = β ^ M₀ := by rw [← pow_add, Nat.sub_add_cancel hb]
  calc (calgNβ β : ℝ) ^ (M₀ - b) * ‖(k ᵥ* (calgAinvN β ^ b)) ᵥ* calgB c‖
      ≤ β ^ (M₀ - b) * ((dimP β) * EB * (Cp * β ^ b * ‖k‖)) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (dimP β) * EB * Cp * (β ^ (M₀ - b) * β ^ b) * ‖k‖ := by ring
    _ ≤ ((dimP β) * EB * Cp + 1) * β ^ M₀ * ‖k‖ := by
        rw [h4]
        have : 0 ≤ β ^ M₀ * ‖k‖ := by positivity
        nlinarith

omit hβ in
/-- `|N_β^{M₀−b₀} k'| ≤ β^{M₀} |k'|`. -/
theorem csep_Nsmul_norm_le [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hd : 2 ≤ dimP β)
    {n : ℕ} (k' : Fin n → ℤ) (M₀ b₀ : ℕ) :
    ‖((calgNβ β : ℤ) ^ (M₀ - b₀)) • k'‖ ≤ β ^ M₀ * ‖k'‖ := by
  refine (norm_smul_le _ _).trans ?_
  rw [norm_pow, Int.norm_natCast]
  have hβ1 : 1 ≤ β := hP.2.1.le
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc (calgNβ β : ℝ) ^ (M₀ - b₀) ≤ β ^ (M₀ - b₀) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (csep_Nbeta_lt hP hd).le _
    _ ≤ β ^ M₀ := pow_le_pow_right₀ hβ1 (Nat.sub_le _ _)

end GelfondSarnak.PisotNumeration
