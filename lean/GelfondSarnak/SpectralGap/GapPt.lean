import GelfondSarnak.SpectralGap.GapFamK

/-!
# Taylor expansion of the Fourier product at a point in all eigen-directions

Paper: e:gram, e:analytic. Every entry of `B_q(z + πy)` is a finite sum of
`χ_{k_r}(z) e(k_r · y)`, and `k_r · y = Σ_α ξ_α(y) (k_r · v_α)`. Expanding each exponential
as a multivariable exponential series over all roots, and splitting the roots into stable and
unstable ones (hyperbolicity), gives a Taylor expansion of `B_q` at `z` in the stable and
unstable eigencoordinates, with coefficients of infinite radius of convergence.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix
open scoped BigOperators

variable {d : ℕ}

/-- Every root is either stable or unstable. -/
theorem gapPt_unstable_of_not_stable {σ : Substitution (Fin d)}
    (hhyp : HyperbolicIncidence σ) (α : GapRoot σ) (h : ¬ ‖(α : ℂ)‖ < 1) :
    1 < ‖(α : ℂ)‖ :=
  lt_of_le_of_ne (not_lt.1 h) (hhyp α.1 α.2).symm

/-- The roots as the disjoint union of the stable and the unstable roots. -/
def gapPtRootEquiv {σ : Substitution (Fin d)} (hhyp : HyperbolicIncidence σ) :
    GapS σ ⊕ GapU σ ≃ GapRoot σ :=
  (Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight fun α =>
      ⟨fun h => not_lt.2 h.le, fun h => gapPt_unstable_of_not_stable hhyp α h⟩)).trans
    (Equiv.sumCompl fun α : GapRoot σ => ‖(α : ℂ)‖ < 1)

@[simp] theorem gapPtRootEquiv_inl {σ : Substitution (Fin d)} (hhyp : HyperbolicIncidence σ)
    (α : GapS σ) : gapPtRootEquiv hhyp (Sum.inl α) = α.1 := rfl

@[simp] theorem gapPtRootEquiv_inr {σ : Substitution (Fin d)} (hhyp : HyperbolicIncidence σ)
    (α : GapU σ) : gapPtRootEquiv hhyp (Sum.inr α) = α.1 := rfl

/-- Pairs of stable and unstable multi-indices as multi-indices over all roots. -/
def gapPtIdx {σ : Substitution (Fin d)} (hhyp : HyperbolicIncidence σ) :
    (GapS σ → ℕ) × (GapU σ → ℕ) ≃ (GapRoot σ → ℕ) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (gapPtRootEquiv hhyp) (Equiv.refl ℕ))

theorem gapPtIdx_apply {σ : Substitution (Fin d)} (hhyp : HyperbolicIncidence σ)
    (p : (GapS σ → ℕ) × (GapU σ → ℕ)) (x : GapS σ ⊕ GapU σ) :
    gapPtIdx hhyp p (gapPtRootEquiv hhyp x) = Sum.elim p.1 p.2 x := by
  simp [gapPtIdx, Equiv.arrowCongr_apply, Equiv.sumArrowEquivProdArrow]

@[simp] theorem gapPtIdx_stable {σ : Substitution (Fin d)} (hhyp : HyperbolicIncidence σ)
    (p : (GapS σ → ℕ) × (GapU σ → ℕ)) (α : GapS σ) : gapPtIdx hhyp p α.1 = p.1 α :=
  gapPtIdx_apply hhyp p (Sum.inl α)

@[simp] theorem gapPtIdx_unstable {σ : Substitution (Fin d)} (hhyp : HyperbolicIncidence σ)
    (p : (GapS σ → ℕ) × (GapU σ → ℕ)) (α : GapU σ) : gapPtIdx hhyp p α.1 = p.2 α :=
  gapPtIdx_apply hhyp p (Sum.inr α)

theorem gapPt_mono {σ : Substitution (Fin d)} (hhyp : HyperbolicIncidence σ)
    (ξ : GapRoot σ → ℂ) (p : (GapS σ → ℕ) × (GapU σ → ℕ)) :
    gapMono (fun α : GapS σ => ξ α.1) p.1 * gapMono (fun α : GapU σ => ξ α.1) p.2 =
      gapMono ξ (gapPtIdx hhyp p) := by
  unfold gapMono
  rw [← Equiv.prod_comp (gapPtRootEquiv hhyp), Fintype.prod_sum_type]
  simp only [gapPtRootEquiv_inl, gapPtRootEquiv_inr, gapPtIdx_stable, gapPtIdx_unstable]

theorem gapPt_deg {σ : Substitution (Fin d)} (hhyp : HyperbolicIncidence σ)
    (p : (GapS σ → ℕ) × (GapU σ → ℕ)) :
    gapDeg p.1 + gapDeg p.2 = gapDeg (gapPtIdx hhyp p) := by
  unfold gapDeg
  rw [← Equiv.sum_comp (gapPtRootEquiv hhyp), Fintype.sum_sum_type]
  simp only [gapPtRootEquiv_inl, gapPtRootEquiv_inr, gapPtIdx_stable, gapPtIdx_unstable]

/-- The eigenvector pairings of the prefixes of `σ^q(i)`, for all roots. -/
def gapPtVel (σ : Substitution (Fin d)) (q : ℕ) : Fin d → ℕ → GapRoot σ → ℂ := fun i r α =>
  gapLam (gapEigvec σ α) ((iterateSubstitution σ q i).take r)

/-- At a real translate the Fourier product is the exponential sum in all eigencoordinates. -/
theorem gapPt_product {σ : Substitution (Fin d)} (hirr : IrreducibleIncidence σ) (q : ℕ)
    (z : GapT d) (y : Fin d → ℝ) :
    additiveFourierProduct σ q (z + gapPi y) =
      gapTaySum σ q (gapPtVel σ q) z (fun α => gapXi hirr α (gapOfReal y)) := by
  apply gapTaySum_eq_product
  intro i r _
  rw [gap_pre_dot σ hirr]
  apply Finset.sum_congr rfl; intro α _
  rw [gapPtVel, mul_comm]

/-- The matrix form of the exponential expansion. -/
theorem gapPt_hasSum_all {σ : Substitution (Fin d)} (hirr : IrreducibleIncidence σ) (q : ℕ)
    (z : GapT d) (y : Fin d → ℝ) :
    HasSum (fun b : GapRoot σ → ℕ =>
        gapMono (fun α => gapXi hirr α (gapOfReal y)) b • gapTay σ q (gapPtVel σ q) b z)
      (additiveFourierProduct σ q (z + gapPi y)) := by
  rw [gapPt_product hirr]
  refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
  simpa [Matrix.smul_apply, smul_eq_mul] using gapTay_hasSum (gapPtVel σ q) z _ i j

/-- The coefficients have infinite radius of convergence. -/
theorem gapPt_summable_all {σ : Substitution (Fin d)} (q : ℕ) (z : GapT d) (R : ℝ)
    (hR : 0 ≤ R) :
    Summable fun b : GapRoot σ → ℕ =>
      (∑ i, ∑ j, ‖gapTay σ q (gapPtVel σ q) b z i j‖) * R ^ gapDeg b := by
  simp only [Finset.sum_mul]
  refine summable_sum fun i _ => summable_sum fun j _ => ?_
  refine (gapTay_summable_norm (σ := σ) (n := q) (gapPtVel σ q) z (fun _ => (R : ℂ)) i j).congr fun b => ?_
  rw [norm_mul, gapMono_const, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR, mul_comm]

/-- Paper: e:gram, e:analytic. The Fourier product `B_q` has a Taylor expansion at every
point `z` in the stable and unstable eigencoordinates of a real translation, with matrix
coefficients of infinite radius of convergence and constant term `B_q(z)`. -/
theorem gap_point_taylor {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ)
    (hhyp : HyperbolicIncidence σ) (q : ℕ) (z : GapT d) :
    ∃ Bc : (GapS σ → ℕ) → (GapU σ → ℕ) → Matrix (Fin d) (Fin d) ℂ,
      (∀ R : ℝ, 0 ≤ R → Summable fun p : (GapS σ → ℕ) × (GapU σ → ℕ) =>
        (∑ i, ∑ j, ‖Bc p.1 p.2 i j‖) * R ^ (gapDeg p.1 + gapDeg p.2)) ∧
      Bc 0 0 = additiveFourierProduct σ q z ∧
      ∀ y : Fin d → ℝ, HasSum (fun p : (GapS σ → ℕ) × (GapU σ → ℕ) =>
        (gapMono (fun α : GapS σ => gapXi hirr α.1 (gapOfReal y)) p.1 *
          gapMono (fun α : GapU σ => gapXi hirr α.1 (gapOfReal y)) p.2) • Bc p.1 p.2)
        (additiveFourierProduct σ q (z + gapPi y)) := by
  set E := gapPtIdx hhyp
  have hexp : ∀ y : Fin d → ℝ, HasSum (fun p : (GapS σ → ℕ) × (GapU σ → ℕ) =>
      (gapMono (fun α : GapS σ => gapXi hirr α.1 (gapOfReal y)) p.1 *
        gapMono (fun α : GapU σ => gapXi hirr α.1 (gapOfReal y)) p.2) •
          gapTay σ q (gapPtVel σ q) (E (p.1, p.2)) z)
      (additiveFourierProduct σ q (z + gapPi y)) := by
    intro y
    have h := (Equiv.hasSum_iff E).2 (gapPt_hasSum_all hirr q z y)
    refine h.congr_fun fun p => ?_
    simp only [Function.comp, Prod.mk.eta]
    rw [gapPt_mono hhyp (fun α => gapXi hirr α (gapOfReal y)) p]
  refine ⟨fun s u => gapTay σ q (gapPtVel σ q) (E (s, u)) z, ?_, ?_, hexp⟩
  · intro R hR
    have h := (Equiv.summable_iff E).2 (gapPt_summable_all (σ := σ) q z R hR)
    refine h.congr fun p => ?_
    simp only [Function.comp, Prod.mk.eta]
    rw [gapPt_deg hhyp p]
  · have h0 := hexp 0
    have hpi : (gapPi (0 : Fin d → ℝ) : GapT d) = 0 := by funext a; simp [gapPi]
    have hre : (gapOfReal (0 : Fin d → ℝ)) = 0 := by funext a; simp [gapOfReal]
    rw [hpi, add_zero] at h0
    simp only [hre, map_zero, gapXi] at h0
    have hs : HasSum (fun p : (GapS σ → ℕ) × (GapU σ → ℕ) =>
        (gapMono (fun _ : GapS σ => (0 : ℂ)) p.1 * gapMono (fun _ : GapU σ => (0 : ℂ)) p.2) •
          gapTay σ q (gapPtVel σ q) (E (p.1, p.2)) z)
        (gapTay σ q (gapPtVel σ q) (E (0, 0)) z) := by
      convert hasSum_single (0 : (GapS σ → ℕ) × (GapU σ → ℕ)) _ using 1
      · simp [gapMono_zero]
      · intro p hp
        have hp' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
          by_contra hc; push Not at hc; exact hp (Prod.ext hc.1 hc.2)
        rw [gapMono_const, gapMono_const]
        rcases hp' with h1 | h1
        · have : gapDeg p.1 ≠ 0 := by
            intro hd; apply h1; funext a
            exact (Finset.sum_eq_zero_iff.1 hd) a (Finset.mem_univ a)
          simp [zero_pow this]
        · have : gapDeg p.2 ≠ 0 := by
            intro hd; apply h1; funext a
            exact (Finset.sum_eq_zero_iff.1 hd) a (Finset.mem_univ a)
          simp [zero_pow this]
    exact hs.unique (by simpa using h0)

end GelfondSarnak.Spectral
