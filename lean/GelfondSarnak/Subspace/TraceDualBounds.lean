import GelfondSarnak.Subspace.ConjField

/-!
# Bounds for the trace-dual frequency `ξ(k)` (Paper, `c:trace-dual`)

"`|k|^{1−d} ≪_β |ξ(k)^σ| ≪_β |k|` (`k ≠ 0`). The lower bounds are the nonzero algebraic norm
bound after clearing that fixed denominator." Together with a height bound
`h(ξ(k)^σ) ≤ d [L:ℚ] log |k| + O(1)` in the field of conjugates `L` (`ξ(k) = ∑_j k_j β^∨_j`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Subspace

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration NumberField Height Real

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem calgXi_ne_zero {k : Fin (dimP β) → ℤ} (hk : k ≠ 0) : calgXi β k ≠ 0 := by
  intro h
  apply xiF_ne_zero hk
  rw [← coe_calgXi, h]
  rfl

/-- A fixed nonzero integer clears the denominators of the trace-dual basis. -/
theorem exists_int_mul_dualB_integral :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ j, IsIntegral ℤ ((D : Fld β) * dualB β j) := by
  choose D hD hint using fun j => exists_integral_multiple (dualB β j)
  refine ⟨∏ j, D j, Finset.prod_ne_zero_iff.2 fun j _ => hD j, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Int.cast_mul, mul_comm (D j : Fld β),
    mul_assoc]
  exact (isIntegral_intCast _).mul (hint j)

/-- A nonzero algebraic integer of `ℚ(β)` has `∏_τ ‖τ x‖ ≥ 1`. -/
theorem one_le_prod_norm_emb {x : Fld β} (hx : IsIntegral ℤ x) (h0 : x ≠ 0) :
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

theorem norm_emb_calgXi_le (k : Fin (dimP β) → ℤ) (τ : Emb β) :
    ‖τ (calgXi β k)‖ ≤ ‖k‖ * ∑ j, ‖τ (dualB β j)‖ := by
  have e : τ (calgXi β k) = ∑ j, (k j : ℂ) * τ (dualB β j) := by
    simp [calgXi, map_sum, map_mul, map_intCast]
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  gcongr
  have := norm_le_pi_norm k j
  rw [Int.norm_eq_abs] at this
  rw [Complex.norm_intCast]
  exact this

/-- `|ξ(k)^σ| ≫ |k|^{1−d}`. -/
theorem exists_norm_emb_calgXi_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → ∀ σ : Emb β,
      c ≤ ‖σ (calgXi β k)‖ * ‖k‖ ^ (dimP β - 1) := by
  classical
  obtain ⟨D, hD0, hD⟩ := exists_int_mul_dualB_integral (β := β)
  set B : ℝ := ∑ τ : Emb β, ∑ j, ‖τ (dualB β j)‖ + 1 with hB
  have hBpos : 0 < B := by
    have : 0 ≤ ∑ τ : Emb β, ∑ j, ‖τ (dualB β j)‖ := by positivity
    linarith
  have hup : ∀ k : Fin (dimP β) → ℤ, ∀ τ : Emb β, ‖τ (calgXi β k)‖ ≤ B * ‖k‖ := by
    intro k τ
    refine (norm_emb_calgXi_le k τ).trans ?_
    rw [mul_comm B]
    gcongr
    have := Finset.single_le_sum (f := fun τ : Emb β => ∑ j, ‖τ (dualB β j)‖)
      (fun τ _ => by positivity) (Finset.mem_univ τ)
    linarith
  have hDpos : 0 < |(D : ℝ)| := abs_pos.2 (by exact_mod_cast hD0)
  refine ⟨1 / (|(D : ℝ)| ^ dimP β * B ^ (dimP β - 1)), by positivity, fun k hk σ => ?_⟩
  obtain ⟨i, -⟩ := Function.ne_iff.1 hk
  have hd : 1 ≤ dimP β := i.pos
  set x : Fld β := (D : Fld β) * calgXi β k with hx
  have hxint : IsIntegral ℤ x := by
    have : x = ∑ j, (k j : Fld β) * ((D : Fld β) * dualB β j) := by
      rw [hx, calgXi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact IsIntegral.sum _ fun j _ => (isIntegral_intCast _).mul (hD j)
  have hx0 : x ≠ 0 := mul_ne_zero (by exact_mod_cast hD0) (calgXi_ne_zero hk)
  have h1 := one_le_prod_norm_emb hxint hx0
  have hτx : ∀ τ : Emb β, ‖τ x‖ = |(D : ℝ)| * ‖τ (calgXi β k)‖ := by
    intro τ
    rw [hx, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)] at h1
  have h2 : ∏ τ ∈ Finset.univ.erase σ, ‖τ x‖ ≤ (|(D : ℝ)| * (B * ‖k‖)) ^ (dimP β - 1) := by
    calc ∏ τ ∈ Finset.univ.erase σ, ‖τ x‖
        ≤ ∏ τ ∈ Finset.univ.erase σ, (|(D : ℝ)| * (B * ‖k‖)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun τ _ => by
            rw [hτx]; gcongr; exact hup k τ)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            card_emb]
  have h3 : 1 ≤ ‖σ x‖ * (|(D : ℝ)| * (B * ‖k‖)) ^ (dimP β - 1) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [hτx, mul_pow, mul_pow] at h3
  rw [div_le_iff₀ (by positivity)]
  have hpow : |(D : ℝ)| ^ dimP β = |(D : ℝ)| * |(D : ℝ)| ^ (dimP β - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow]
  have e : |(D : ℝ)| * ‖σ (calgXi β k)‖ *
      (|(D : ℝ)| ^ (dimP β - 1) * (B ^ (dimP β - 1) * ‖k‖ ^ (dimP β - 1))) =
      ‖σ (calgXi β k)‖ * ‖k‖ ^ (dimP β - 1) *
        (|(D : ℝ)| * |(D : ℝ)| ^ (dimP β - 1) * B ^ (dimP β - 1)) := by ring
  linarith

/-- The height of an integer: `h(n) ≤ w · log⁺ |n|`, `w` the total archimedean weight. -/
theorem logHeight₁_intCast_le {K : Type*} [Field K] [AdmissibleAbsValues K] (n : ℤ) :
    logHeight₁ (n : K) ≤ totalWeight K * log⁺ (|(n : ℝ)|) := by
  rw [Height.logHeight₁_eq]
  have hna : ∑ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), log⁺ (v.val (n : K)) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    rw [posLog_eq_zero_iff, abs_of_nonneg (AbsoluteValue.nonneg _ _)]
    exact (AdmissibleAbsValues.isNonarchimedean v.1 v.2).apply_intCast_le_one
      (map_zero_le v.1 1) (map_one v.1) (AbsoluteValue.map_neg v.1)
  rw [hna, add_zero, totalWeight]
  have hle : ∀ v ∈ AdmissibleAbsValues.archAbsVal (K := K),
      log⁺ (v (n : K)) ≤ log⁺ (|(n : ℝ)|) := by
    intro v _
    apply posLog_le_posLog (by linarith [v.nonneg (n : K)])
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · simpa using v.apply_nat_le_self m
    · simpa using v.apply_nat_le_self m
  calc _ ≤ ((AdmissibleAbsValues.archAbsVal (K := K)).map fun _ => log⁺ (|(n : ℝ)|)).sum :=
        Multiset.sum_map_le_sum_map _ _ hle
    _ = _ := by simp

/-- Corrected form of `h(ξ(k)^σ) ≤ d log |k| + O(1)`: Mathlib's `logHeight₁` is the
*non-normalized* height of `conjField β`, so the factor is `d · [conjField β : ℚ]`. -/
theorem exists_logHeight₁_conj_calgXi_le :
    ∃ C : ℝ, ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → ∀ σ : Emb β,
      logHeight₁ (conjEmb β σ (calgXi β k)) ≤
        ((dimP β : ℝ) * totalWeight (conjField β)) * log ‖k‖ + C := by
  set L := conjField β
  set M : ℝ := ∑ σ : Emb β, ∑ j, logHeight₁ (conjEmb β σ (dualB β j))
  refine ⟨totalWeight L * log (dimP β) + dimP β * M, fun k hk σ => ?_⟩
  have hk1 : 1 ≤ ‖k‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    calc (1 : ℝ) ≤ ‖k i‖ := by
          rw [Int.norm_eq_abs]
          exact_mod_cast Int.one_le_abs hi
      _ ≤ ‖k‖ := norm_le_pi_norm k i
  have e : conjEmb β σ (calgXi β k) = ∑ j, ((k j : ℤ) : L) * conjEmb β σ (dualB β j) := by
    simp [calgXi, map_sum, map_mul, map_intCast]
  rw [e]
  have hs := logHeight₁_sum_le (Finset.univ : Finset (Fin (dimP β)))
    (fun j => ((k j : ℤ) : L) * conjEmb β σ (dualB β j))
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have hterm : ∀ j, logHeight₁ (((k j : ℤ) : L) * conjEmb β σ (dualB β j)) ≤
      totalWeight L * log ‖k‖ + M := by
    intro j
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · refine (logHeight₁_intCast_le (K := L) (k j)).trans ?_
      gcongr
      have h1 : log⁺ (|((k j : ℤ) : ℝ)|) ≤ log⁺ ‖k‖ := by
        apply posLog_le_posLog (by linarith [abs_nonneg ((k j : ℤ) : ℝ)])
        have := norm_le_pi_norm k j
        rwa [Int.norm_eq_abs] at this
      rwa [posLog_eq_log (x := ‖k‖) (by rw [abs_of_nonneg (norm_nonneg _)]; exact hk1)] at h1
    · have h1 := Finset.single_le_sum (f := fun j => logHeight₁ (conjEmb β σ (dualB β j)))
        (fun j _ => zero_le_logHeight₁ _) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum
        (f := fun σ : Emb β => ∑ j, logHeight₁ (conjEmb β σ (dualB β j)))
        (fun σ _ => Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _) (Finset.mem_univ σ)
      linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  nlinarith

/-- `h(β_σ) ≤ C₀` for all conjugates. -/
theorem exists_logHeight₁_conj_gen_le :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : Emb β, logHeight₁ (conjEmb β σ (gen β)) ≤ C := by
  have h0 := Finset.sum_nonneg fun σ (_ : σ ∈ (Finset.univ : Finset (Emb β))) =>
    zero_le_logHeight₁ (conjEmb β σ (gen β))
  refine ⟨1 + ∑ σ : Emb β, logHeight₁ (conjEmb β σ (gen β)), by linarith, fun σ => ?_⟩
  have := Finset.single_le_sum (f := fun σ : Emb β => logHeight₁ (conjEmb β σ (gen β)))
    (fun σ _ => zero_le_logHeight₁ _) (Finset.mem_univ σ)
  linarith

end GelfondSarnak.Subspace
