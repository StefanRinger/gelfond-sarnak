import GelfondSarnak.PisotResidues.ResWord
import GelfondSarnak.PisotNumeration.CXFtsFrame

/-!
# Corollary `c:preperiod-residue`, complete

Paper, Corollary `c:preperiod-residue` ("The exact residual obstruction"):

* the count formula in case (P) and case (B) (`rw_caseP`, `rw_caseB`, from `ResWord.lean`);
* the congruence `z_λ(v) ≡ v + λ(C(v)) − ev(C(v)) (mod D)` for every `ev : 𝒪 → ℤ/D` with
  `ev(β) = 1`, and the existence of such an `ev` ("Evaluation at `β = 1` is well defined modulo
  `f(1)`"). Proof as in the paper: `C(v) = β^j v − ∑_{i ≥ −j} e_i β^{i+j} ∈ 𝒪`, so
  `ev(C(v)) = v − ∑_{i ≥ −j} e_i`. In Lean: `r_0(v) = v − Y_0(v)`, `Y_0(v) = ∑_{i ≥ 0} e_i β^i`,
  and `r_{−(k+1)} = βr_{−k} − e_{−(k+1)}`.

The final statement is `cpreperiodResidue_holds : CPreperiodResidueStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

variable {β : ℝ}

/-- `ℤ[β] ⊆ ℤ[1/β]` for an algebraic integer `β ≠ 0`. -/
theorem pr_order_le_zinv (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) : resOrder β ≤ ZInv β :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem_zinv_self hβ hβ0))

theorem pr_gen_mem (β : ℝ) : β ∈ resOrder β := Algebra.subset_adjoin (Set.mem_singleton β)

/-- The negative greedy remainders of an integer input lie in `𝒪 = ℤ[β]`, and every
`ev : 𝒪 → ℤ/D` with `ev(β) = 1` gives `ev(r_{−k}(v)) = v − ∑_{i ≥ −k} e_i(v)`. -/
theorem pr_remNeg (hβ : 1 < β) {D : ℕ} (ev : resOrder β →+* ZMod D)
    (hev : ev ⟨β, pr_gen_mem β⟩ = 1) (v : ℕ) (k : ℕ) :
    ∃ h : ccharRemNeg β (v : ℝ) k ∈ resOrder β,
      ev ⟨ccharRemNeg β (v : ℝ) k, h⟩ = (v : ZMod D) - (posDigitSum β (v : ℝ) : ZMod D) -
        ((∑ i ∈ range k, ccharNegDigit β (v : ℝ) i : ℕ) : ZMod D) := by
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  induction k with
  | zero =>
    -- `r_0(v) = v − Y_0(v)`
    have hr0 : ccharRemNeg β (v : ℝ) 0 = (v : ℝ) -
        ∑ i ∈ range (topPlace β v), (digitAt β v i : ℝ) * β ^ i := by
      have h1 := eq_pow_mul_Yh_add hβ (v : ℝ) 0
      simp only [pow_zero, one_mul] at h1
      have h2 := calg_Yh_zero_eq_sum hβ hx
      simp only [ccharRemNeg, Function.iterate_zero, id_eq]
      rw [cxfts_rem0_eq_rh hβ hx, ← h2]
      linarith
    have hmem : (v : ℝ) - ∑ i ∈ range (topPlace β v), (digitAt β v i : ℝ) * β ^ i ∈
        resOrder β := by
      refine Subalgebra.sub_mem _ (Subalgebra.natCast_mem _ v) (Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _)
          (Subalgebra.pow_mem _ (pr_gen_mem β) i))
    refine ⟨hr0 ▸ hmem, ?_⟩
    have e : (⟨ccharRemNeg β (v : ℝ) 0, hr0 ▸ hmem⟩ : resOrder β) =
        (v : resOrder β) - ∑ i ∈ range (topPlace β v),
          ((digitAt β v i : ℕ) : resOrder β) * (⟨β, pr_gen_mem β⟩ : resOrder β) ^ i := by
      apply Subtype.ext
      change ccharRemNeg β (v : ℝ) 0 = _
      rw [hr0]
      simp
    rw [e, map_sub, map_natCast, map_sum]
    simp only [map_mul, map_natCast, map_pow, hev, one_pow, mul_one, range_zero, sum_empty,
      Nat.cast_zero, sub_zero, posDigitSum]
    push_cast
    rfl
  | succ k ih =>
    obtain ⟨hk, hevk⟩ := ih
    set r := ccharRemNeg β (v : ℝ) k with hr
    have hr0 : 0 ≤ r := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [hr, h0]
        simp only [ccharRemNeg, Function.iterate_zero, id_eq]
        rw [cxfts_rem0_eq_rh hβ hx]
        exact (rh_mem hβ hx 0).1
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [hr]
        simp only [ccharRemNeg, Function.iterate_succ_apply', betaMap]
        exact Int.fract_nonneg _
    have hstep : ccharRemNeg β (v : ℝ) (k + 1) = β * r - (ccharNegDigit β (v : ℝ) k : ℝ) := by
      have h1 : ccharRemNeg β (v : ℝ) (k + 1) = betaMap β r := Function.iterate_succ_apply' _ _ _
      have h2 : ccharNegDigit β (v : ℝ) k = ⌊β * r⌋₊ := rfl
      rw [h1, h2, betaMap, ← Int.natCast_floor_eq_floor (mul_nonneg (by linarith) hr0),
        Int.cast_natCast]
    have hmem : β * r - (ccharNegDigit β (v : ℝ) k : ℝ) ∈ resOrder β :=
      Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (pr_gen_mem β) hk) (Subalgebra.natCast_mem _ _)
    refine ⟨hstep ▸ hmem, ?_⟩
    have e : (⟨ccharRemNeg β (v : ℝ) (k + 1), hstep ▸ hmem⟩ : resOrder β) =
        (⟨β, pr_gen_mem β⟩ : resOrder β) * ⟨r, hk⟩ - ((ccharNegDigit β (v : ℝ) k : ℕ) :
          resOrder β) := by
      apply Subtype.ext
      change ccharRemNeg β (v : ℝ) (k + 1) = _
      rw [hstep]
      simp
    rw [e, map_sub, map_mul, hev, one_mul, map_natCast, hevk, sum_range_succ]
    push_cast
    ring

/-- Paper: c:preperiod-residue, the congruence (`CPreperiodCongruence`). -/
theorem cpreperiodCongruence_holds : CPreperiodCongruence := by
  intro β _ hP _
  have hβ : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  refine ⟨⟨(calgEv β).comp (Subalgebra.inclusion
      (pr_order_le_zinv (Fact.out : IsIntegral ℤ β) hβ0)).toRingHom, ?_⟩, ?_⟩
  · simp only [RingHom.coe_comp, Function.comp_apply]
    exact calgEv_self hβ0
  · intro ev hev lam v
    obtain ⟨hC, hevC⟩ := pr_remNeg hβ ev hev v (ccharEntryIndex β (v : ℝ))
    refine ⟨hC, ?_⟩
    have hv : (0 : ℤ) ≤ (v : ℤ) := Nat.cast_nonneg v
    unfold ccharPreperiodScore
    rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
    have e1 : ((v : ℤ) : ℝ) = (v : ℝ) := Int.cast_natCast v
    simp only [e1]
    unfold ccharEntryState
    rw [hevC]
    push_cast
    ring

/-- Paper: Corollary `c:preperiod-residue`, complete. -/
theorem cpreperiodResidue_holds : CPreperiodResidueStatement :=
  ⟨rw_caseP, fun β _ hP hβZ h3 lam hlam P hPint hP1 hlead S hS hlin =>
    rw_caseB β hP hβZ h3 lam hlam P hPint hP1 hlead S hS hlin, cpreperiodCongruence_holds⟩

end GelfondSarnak.PisotResidues
