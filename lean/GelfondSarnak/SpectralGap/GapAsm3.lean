import GelfondSarnak.SpectralGap.GapAsm2
import GelfondSarnak.SpectralGap.GapPt
import GelfondSarnak.SpectralGap.GapIt
import GelfondSarnak.SpectralGap.GapTriang

/-!
# The transfer operator of the periodic test

Paper: e:period-test (proof), e:transfer. Expand `θ^{-q/2} J⁻¹ B_q(z* + r v) J` in the
stable and unstable eigencoordinates of the real vector `v`. For a fibre basis `J` making the
constant term within `κ/2` of its diagonal and for small `r`, the transfer operator built from
these coefficients satisfies the cone conditions of the operator lemma.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix
open scoped BigOperators ComplexConjugate

variable {d : ℕ}

theorem gapTrEnt_mul_le (X Y : Matrix (Fin d) (Fin d) ℂ) :
    gapTrEnt (X * Y) ≤ gapTrEnt X * gapTrEnt Y := by
  unfold gapTrEnt
  calc ∑ i, ∑ j, ‖(X * Y) i j‖ ≤ ∑ i, ∑ j, ∑ k, ‖X i k‖ * ‖Y k j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ = ∑ i, ∑ k, ‖X i k‖ * ∑ j, ‖Y k j‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, ‖X i k‖ * ∑ k', ∑ j, ‖Y k' j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k' => ∑ j, ‖Y k' j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k))
          (norm_nonneg _)
    _ = _ := by simp [Finset.sum_mul]

theorem gapTrEnt_smul (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    gapTrEnt (c • X) = ‖c‖ * gapTrEnt X := by
  simp [gapTrEnt, norm_mul, Finset.mul_sum]

variable (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ)

/-- Paper: e:period-test, e:transfer. The transfer operator of the periodic test with its
cone data, and the identification of its symbol at real points. -/
theorem gap_operator_data (hhyp : HyperbolicIncidence σ) (θ : ℝ) (hθ : 1 < θ) (q : ℕ)
    (hq : 1 ≤ q) (zs : GapT d) (htest : PeriodTest σ θ q zs) :
    ∃ (J : Matrix (Fin d) (Fin d) ℂ) (r : ℝ)
      (Bop : (GapS σ → ℕ) → (GapU σ → ℕ) → Matrix (Fin d) (Fin d) ℂ)
      (L : GapL2 (GapTrIdx (GapS σ) (GapU σ) d) →L[ℂ] GapL2 (GapTrIdx (GapS σ) (GapU σ) d))
      (D : OpConeData (GapL2 (GapTrIdx (GapS σ) (GapU σ) d))),
      IsUnit J ∧ 0 < r ∧ D.L = L ∧
      (∀ t : GapS σ → ℂ, (∀ α, ‖t α‖ < 1) → ∀ h : GapL2 ((GapU σ → ℕ) × Fin d),
        ∃ h' : GapL2 ((GapU σ → ℕ) × Fin d),
          L (gapTensor (gapTau t) h) = gapTensor (gapTau fun α => gapSv σ q α * t α) h' ∧
          ∀ x : GapU σ → ℂ, (∀ α, ‖x α‖ < 1) → ∀ i,
            HasSum (fun b => gapMono x b * h' (b, i))
              (∑ j, (∑' p : (GapS σ → ℕ) × (GapU σ → ℕ), gapMono t p.1 *
                  gapMono (fun α => gapUv σ q α * x α) p.2 * Bop p.1 p.2 i j) *
                ∑' b, gapMono (fun α => gapUv σ q α * x α) b * h (b, j))) ∧
      ∀ V : Fin d → ℝ,
        gapItPsi Bop (fun α : GapS σ => gapXi hirr α.1 (gapOfReal V))
          (fun α : GapU σ => gapXi hirr α.1 (gapOfReal V)) =
        ((gapSθ θ q : ℝ) : ℂ) • (J⁻¹ * additiveFourierProduct σ q (zs + gapPi (r • V)) * J) := by
  classical
  have hθ0 : 0 < θ := by linarith
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := gap_test_kappa σ hhyp θ hθ0 q hq zs htest
  obtain ⟨J, δ, N, hJ, hAJ, -, hNs, hδ⟩ :=
    gap_exists_near_diagonal (gapA0 σ θ q zs) (ε := κ / 2) (by positivity)
  obtain ⟨hdich, hfin⟩ := hκ δ hδ
  obtain ⟨Bc, hBsum, hB0, hBexp⟩ := gap_point_taylor σ hirr hhyp q zs
  have hJd : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).1 hJ
  have hJJ : J⁻¹ * (gapA0 σ θ q zs) * J = Matrix.diagonal δ + N := by
    rw [Matrix.mul_assoc, hAJ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul J hJd, Matrix.one_mul]
  set sθ := gapSθ θ q
  have hsθ : 0 < sθ := gapSθ_pos θ hθ0 q
  set EJ := gapTrEnt J⁻¹ * gapTrEnt J
  have hEJ : 0 ≤ EJ := mul_nonneg (gapTrEnt_nonneg _) (gapTrEnt_nonneg _)
  set ent : (GapS σ → ℕ) × (GapU σ → ℕ) → ℝ := fun p => ∑ i, ∑ j, ‖Bc p.1 p.2 i j‖
  have hent0 : ∀ p, 0 ≤ ent p := fun p => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS1 : Summable ent := (hBsum 1 zero_le_one).congr fun p => by simp only [one_pow, mul_one, ent]
  set S1 := ∑' p, ent p
  have hS10 : 0 ≤ S1 := tsum_nonneg hent0
  set r : ℝ := min 1 (κ / 2 / (sθ * EJ * S1 + 1))
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  set Bop : (GapS σ → ℕ) → (GapU σ → ℕ) → Matrix (Fin d) (Fin d) ℂ := fun c e =>
    ((sθ * r ^ (gapDeg c + gapDeg e) : ℝ) : ℂ) • (J⁻¹ * Bc c e * J)
  have hBle : ∀ p : (GapS σ → ℕ) × (GapU σ → ℕ),
      gapTrEnt (Bop p.1 p.2) ≤ sθ * EJ * (ent p * r ^ (gapDeg p.1 + gapDeg p.2)) := by
    intro p
    simp only [Bop]
    rw [gapTrEnt_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := (gapTrEnt_mul_le (J⁻¹ * Bc p.1 p.2) J).trans
      (mul_le_mul_of_nonneg_right (gapTrEnt_mul_le J⁻¹ (Bc p.1 p.2)) (gapTrEnt_nonneg _))
    have h2 : gapTrEnt (Bc p.1 p.2) = ent p := rfl
    calc sθ * r ^ (gapDeg p.1 + gapDeg p.2) * gapTrEnt (J⁻¹ * Bc p.1 p.2 * J)
        ≤ sθ * r ^ (gapDeg p.1 + gapDeg p.2) * (gapTrEnt J⁻¹ * gapTrEnt (Bc p.1 p.2) *
            gapTrEnt J) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [h2]; simp only [EJ]; ring
  have hB : Summable fun p : (GapS σ → ℕ) × (GapU σ → ℕ) => gapTrEnt (Bop p.1 p.2) :=
    Summable.of_nonneg_of_le (fun p => gapTrEnt_nonneg _) hBle ((hBsum r hr0.le).mul_left _)
  obtain ⟨L, -, hcone, hL3⟩ := gapTr_exists (gapSv σ q) (fun α => (norm_gapSv_lt σ q hq α).le)
    (gapUv σ q) (fun α => (norm_gapUv_lt σ q hq α).le) Bop hB
  have hB00 : Bop 0 0 = Matrix.diagonal δ + N := by
    simp only [Bop, gapDeg, Pi.zero_apply, Finset.sum_const_zero, add_zero, pow_zero, mul_one]
    rw [← hJJ, hB0, gapA0, Matrix.mul_smul, Matrix.smul_mul]
  have hsmall : gapTrEnt (Bop 0 0 - Matrix.diagonal δ) + ∑' p : (GapS σ → ℕ) × (GapU σ → ℕ),
      (if p = 0 then 0 else gapTrEnt (Bop p.1 p.2)) ≤ κ := by
    rw [hB00, add_sub_cancel_left]
    have hN : gapTrEnt N ≤ κ / 2 := hNs
    have hle : ∀ p : (GapS σ → ℕ) × (GapU σ → ℕ),
        (if p = 0 then 0 else gapTrEnt (Bop p.1 p.2)) ≤ r * (sθ * EJ * ent p) := by
      intro p
      split_ifs with hp
      · positivity
      · refine (hBle p).trans ?_
        have hdeg : 1 ≤ gapDeg p.1 + gapDeg p.2 := by
          by_contra h0
          push_neg at h0
          apply hp
          have h0' : gapDeg p.1 + gapDeg p.2 = 0 := by omega
          have e1 : p.1 = 0 := by
            funext α
            have := Finset.sum_eq_zero_iff.1 (Nat.eq_zero_of_add_eq_zero_right h0') α
              (Finset.mem_univ _)
            simpa using this
          have e2 : p.2 = 0 := by
            funext α
            have := Finset.sum_eq_zero_iff.1 (Nat.eq_zero_of_add_eq_zero_left h0') α
              (Finset.mem_univ _)
            simpa using this
          exact Prod.ext e1 e2
        have : r ^ (gapDeg p.1 + gapDeg p.2) ≤ r :=
          pow_le_of_le_one hr0.le hr1 (by omega)
        calc sθ * EJ * (ent p * r ^ (gapDeg p.1 + gapDeg p.2)) ≤ sθ * EJ * (ent p * r) := by
              gcongr
          _ = _ := by ring
    have hs2 : Summable fun p : (GapS σ → ℕ) × (GapU σ → ℕ) => r * (sθ * EJ * ent p) :=
      (hS1.mul_left _).mul_left _
    have hs1 : Summable fun p : (GapS σ → ℕ) × (GapU σ → ℕ) =>
        (if p = 0 then 0 else gapTrEnt (Bop p.1 p.2)) :=
      Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact le_rfl; exact gapTrEnt_nonneg _])
        hle hs2
    have hT : ∑' p : (GapS σ → ℕ) × (GapU σ → ℕ),
        (if p = 0 then 0 else gapTrEnt (Bop p.1 p.2)) ≤ κ / 2 := by
      refine (Summable.tsum_le_tsum hle hs1 hs2).trans ?_
      rw [tsum_mul_left, tsum_mul_left]
      have hden : 0 < sθ * EJ * S1 + 1 := by positivity
      calc r * (sθ * EJ * S1) ≤ κ / 2 / (sθ * EJ * S1 + 1) * (sθ * EJ * S1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ κ / 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hden]
            nlinarith [hκ0]
    linarith
  obtain ⟨D, hD⟩ := hcone δ κ hκ0 hκ1 hdich hfin hsmall
  refine ⟨J, r, Bop, L, D, hJ, hr0, hD, hL3, fun V => ?_⟩
  -- the symbol at real points
  have hexp := hBexp (r • V)
  have hxi : ∀ α : GapRoot σ, gapXi hirr α (gapOfReal (r • V)) =
      (r : ℂ) * gapXi hirr α (gapOfReal V) := fun α => by
    rw [gapOfReal_smul, gapXi_smul]
  ext i j
  set ℓ : Matrix (Fin d) (Fin d) ℂ →+ ℂ :=
    { toFun := fun X => (((sθ : ℝ) : ℂ) • (J⁻¹ * X * J)) i j
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul, mul_add] }
  have hℓ : Continuous ℓ := by
    have : (ℓ : Matrix (Fin d) (Fin d) ℂ → ℂ) = fun X =>
        ((sθ : ℝ) : ℂ) * ∑ l, (∑ k, J⁻¹ i k * X k l) * J l j := by
      funext X
      simp [ℓ, Matrix.mul_apply, Matrix.smul_apply]
    rw [this]
    exact continuous_const.mul (continuous_finset_sum _ fun l _ =>
      (continuous_finset_sum _ fun k _ => continuous_const.mul
        ((continuous_apply l).comp (continuous_apply k))).mul continuous_const)
  have hm := hexp.map ℓ hℓ
  simp only [gapItPsi]
  refine (HasSum.tsum_eq ?_).trans rfl
  convert hm using 1
  funext p
  simp only [Function.comp, ℓ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Bop, hxi]
  rw [gapMono_mul, gapMono_mul, gapMono_const, gapMono_const]
  simp only [Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

end GelfondSarnak.Spectral
