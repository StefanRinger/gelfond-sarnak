import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# Multi-index series

Paper: e:gram. Multi-indices `b : ι → ℕ` over a finite set of eigenvalues, monomials, the
product formula for absolutely convergent multi-index series, the multivariable exponential
series and geometric series. These are the series manipulations behind the Taylor kernels.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Nat

/-- The monomial `ξ ^ b` of a multi-index. -/
def gapMono {ι R : Type*} [Fintype ι] [CommMonoid R] (ξ : ι → R) (b : ι → ℕ) : R :=
  ∏ i, ξ i ^ b i

/-- The total degree of a multi-index. -/
def gapDeg {ι : Type*} [Fintype ι] (b : ι → ℕ) : ℕ := ∑ i, b i

theorem gapMono_mul {ι R : Type*} [Fintype ι] [CommMonoid R] (ξ η : ι → R) (b : ι → ℕ) :
    gapMono (fun i => ξ i * η i) b = gapMono ξ b * gapMono η b := by
  simp [gapMono, mul_pow, Finset.prod_mul_distrib]

theorem gapMono_add {ι R : Type*} [Fintype ι] [CommMonoid R] (ξ : ι → R) (b c : ι → ℕ) :
    gapMono ξ (b + c) = gapMono ξ b * gapMono ξ c := by
  simp [gapMono, pow_add, Finset.prod_mul_distrib]

theorem gapMono_zero {ι R : Type*} [Fintype ι] [CommMonoid R] (ξ : ι → R) :
    gapMono ξ 0 = 1 := by
  simp [gapMono]

theorem norm_gapMono {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜] (ξ : ι → 𝕜) (b : ι → ℕ) :
    ‖gapMono ξ b‖ = gapMono (fun i => ‖ξ i‖) b := by
  simp [gapMono, norm_prod, norm_pow]

theorem gapMono_const {ι R : Type*} [Fintype ι] [CommMonoid R] (x : R) (b : ι → ℕ) :
    gapMono (fun _ => x) b = x ^ gapDeg b := by
  simp [gapMono, gapDeg, Finset.prod_pow_eq_pow_sum]

theorem gapMono_nonneg {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (h : ∀ i, 0 ≤ ξ i) (b : ι → ℕ) :
    0 ≤ gapMono ξ b :=
  Finset.prod_nonneg fun i _ => pow_nonneg (h i) _

theorem gapMono_le {ι : Type*} [Fintype ι] (ξ η : ι → ℝ) (h0 : ∀ i, 0 ≤ ξ i)
    (h : ∀ i, ξ i ≤ η i) (b : ι → ℕ) : gapMono ξ b ≤ gapMono η b := by
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (h0 i) _)
    (fun i _ => pow_le_pow_left₀ (h0 i) (h i) _)

section PiProd

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private def GapPiProp (𝕜 : Type*) [NormedField 𝕜] (ι : Type) [Fintype ι] : Prop :=
  ∀ f : ι → ℕ → 𝕜, (∀ i, Summable fun n => ‖f i n‖) →
    Summable (fun b : ι → ℕ => ‖∏ i, f i (b i)‖) ∧
      HasSum (fun b : ι → ℕ => ∏ i, f i (b i)) (∏ i, ∑' n, f i n)

private theorem gapPiProp_all (ι : Type) [Fintype ι] : GapPiProp 𝕜 ι := by
  refine Fintype.induction_empty_option (P := fun ι _ => GapPiProp 𝕜 ι) ?_ ?_ ?_ ι
  · intro α β _ e h f hf
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨h1, h2⟩ := h (fun a => f (e a)) (fun a => hf (e a))
    let E : (β → ℕ) ≃ (α → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
    have hprod : ∀ b : β → ℕ, (∏ i, f i (b i)) = ∏ a, f (e a) (E b a) := by
      intro b
      rw [← Equiv.prod_comp e (fun i => f i (b i))]
      simp [E]
    have hval : (∏ i, ∑' n, f i n) = ∏ a, ∑' n, f (e a) n :=
      (Equiv.prod_comp e (fun i => ∑' n, f i n)).symm
    refine ⟨?_, ?_⟩
    · have := (Equiv.summable_iff E).2 h1
      refine this.congr fun b => ?_
      simp only [Function.comp, hprod]
    · rw [hval]
      have := (Equiv.hasSum_iff E).2 h2
      refine this.congr_fun fun b => ?_
      simp only [Function.comp, hprod]
  · intro f _
    refine ⟨Summable.of_finite, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    convert hasSum_fintype (fun _ : PEmpty.{1} → ℕ => (1 : 𝕜))
    simp
  · intro α _ h f hf
    obtain ⟨h1, h2⟩ := h (fun a => f (some a)) (fun a => hf (some a))
    let E : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd
    have hprod : ∀ b : Option α → ℕ,
        (∏ i, f i (b i)) = f none (E b).1 * ∏ a, f (some a) ((E b).2 a) := by
      intro b
      rw [Fintype.prod_option]
      simp [E, Equiv.piOptionEquivProd]
    have hs : Summable fun p : ℕ × (α → ℕ) => ‖f none p.1 * ∏ a, f (some a) (p.2 a)‖ :=
      Summable.mul_norm (f := fun n => f none n)
        (g := fun b : α → ℕ => ∏ a, f (some a) (b a)) (hf none) h1
    have hS : HasSum (fun p : ℕ × (α → ℕ) => f none p.1 * ∏ a, f (some a) (p.2 a))
        ((∑' n, f none n) * ∏ a, ∑' n, f (some a) n) :=
      HasSum.mul (f := fun n => f none n) (g := fun b : α → ℕ => ∏ a, f (some a) (b a))
        (hf none).of_norm.hasSum h2 (Summable.of_norm hs)
    refine ⟨?_, ?_⟩
    · have := (Equiv.summable_iff E).2 hs
      refine this.congr fun b => ?_
      simp only [Function.comp, hprod]
    · rw [Fintype.prod_option]
      have := (Equiv.hasSum_iff E).2 hS
      refine this.congr_fun fun b => ?_
      simp only [Function.comp, hprod]

/-- The product formula for absolutely convergent multi-index series. -/
theorem gap_pi_prod {ι : Type} [Fintype ι] (f : ι → ℕ → 𝕜)
    (hf : ∀ i, Summable fun n => ‖f i n‖) :
    Summable (fun b : ι → ℕ => ‖∏ i, f i (b i)‖) ∧
      HasSum (fun b : ι → ℕ => ∏ i, f i (b i)) (∏ i, ∑' n, f i n) :=
  gapPiProp_all ι f hf

end PiProd

/-- Multi-index geometric series. -/
theorem gap_hasSum_mono_geom {ι : Type} [Fintype ι] (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i)
    (h1 : ∀ i, x i < 1) :
    HasSum (fun b : ι → ℕ => gapMono x b) (∏ i, (1 - x i)⁻¹) := by
  have hf : ∀ i, Summable fun n => ‖x i ^ n‖ := fun i => by
    simpa [Real.norm_eq_abs, abs_pow, abs_of_nonneg (h0 i)] using
      summable_geometric_of_lt_one (h0 i) (h1 i)
  have := (gap_pi_prod (fun i n => x i ^ n) hf).2
  simpa [gapMono, tsum_geometric_of_lt_one (h0 _) (h1 _)] using this

theorem gap_summable_mono {ι : Type} [Fintype ι] (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i)
    (h1 : ∀ i, x i < 1) : Summable (fun b : ι → ℕ => gapMono x b) :=
  (gap_hasSum_mono_geom x h0 h1).summable

/-- Square summability of the complex monomials inside the open unit polydisc. -/
theorem gap_summable_norm_mono_sq {ι : Type} [Fintype ι] (ξ : ι → ℂ) (h : ∀ i, ‖ξ i‖ < 1) :
    Summable (fun b : ι → ℕ => ‖gapMono ξ b‖ ^ 2) := by
  have := gap_summable_mono (fun i => ‖ξ i‖ ^ 2) (fun i => by positivity)
    (fun i => by have := norm_nonneg (ξ i); nlinarith [h i])
  refine this.congr fun b => ?_
  rw [norm_gapMono, gapMono, gapMono, ← Finset.prod_pow]
  congr 1; ext i; ring

theorem gap_summable_norm_mono {ι : Type} [Fintype ι] (ξ : ι → ℂ) (h : ∀ i, ‖ξ i‖ < 1) :
    Summable (fun b : ι → ℕ => ‖gapMono ξ b‖) := by
  have := gap_summable_mono (fun i => ‖ξ i‖) (fun i => norm_nonneg _) h
  exact this.congr fun b => (norm_gapMono ξ b).symm

/-- The exponential Taylor coefficient `c ^ b / b!` of a multi-index. -/
def gapExpCoef {ι : Type} [Fintype ι] (c : ι → ℂ) (b : ι → ℕ) : ℂ :=
  ∏ i, c i ^ b i / (b i)!

theorem norm_gapExpCoef {ι : Type} [Fintype ι] (c : ι → ℂ) (b : ι → ℕ) :
    ‖gapExpCoef c b‖ = ∏ i, ‖c i‖ ^ b i / (b i)! := by
  simp [gapExpCoef, norm_prod, norm_pow]

/-- The multivariable exponential series. -/
theorem gap_hasSum_expCoef {ι : Type} [Fintype ι] (c : ι → ℂ) :
    HasSum (fun b : ι → ℕ => gapExpCoef c b) (Complex.exp (∑ i, c i)) := by
  have hf : ∀ i, Summable fun n => ‖c i ^ n / (n ! : ℂ)‖ := fun i =>
    NormedSpace.norm_expSeries_div_summable (c i)
  have := (gap_pi_prod (fun i n => c i ^ n / (n ! : ℂ)) hf).2
  rw [Complex.exp_sum]
  have he : ∀ i, (∑' n, c i ^ n / (n ! : ℂ)) = Complex.exp (c i) := fun i => by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (c i)).tsum_eq
  simp only [he] at this
  exact this

theorem gap_hasSum_norm_expCoef {ι : Type} [Fintype ι] (c : ι → ℂ) :
    HasSum (fun b : ι → ℕ => ‖gapExpCoef c b‖) (Real.exp (∑ i, ‖c i‖)) := by
  have hf : ∀ i, Summable fun n => ‖‖c i‖ ^ n / (n ! : ℝ)‖ := fun i => by
    have := Real.summable_pow_div_factorial ‖c i‖
    refine this.congr fun n => ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have := (gap_pi_prod (fun i n => ‖c i‖ ^ n / (n ! : ℝ)) hf).2
  rw [Real.exp_sum]
  have he : ∀ i, (∑' n, ‖c i‖ ^ n / (n ! : ℝ)) = Real.exp ‖c i‖ := fun i => by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖c i‖).tsum_eq
  simp only [he] at this
  refine this.congr_fun fun b => ?_
  rw [norm_gapExpCoef]

theorem gap_summable_norm_expCoef {ι : Type} [Fintype ι] (c : ι → ℂ) :
    Summable (fun b : ι → ℕ => ‖gapExpCoef c b‖) :=
  (gap_hasSum_norm_expCoef c).summable

theorem gapExpCoef_zero {ι : Type} [Fintype ι] (c : ι → ℂ) : gapExpCoef c 0 = 1 := by
  simp [gapExpCoef]

theorem gapExpCoef_mul_mono {ι : Type} [Fintype ι] (c ξ : ι → ℂ) (b : ι → ℕ) :
    gapExpCoef c b * gapMono ξ b = gapExpCoef (fun i => c i * ξ i) b := by
  simp only [gapExpCoef, gapMono, ← Finset.prod_mul_distrib, mul_pow]
  congr 1; ext i; ring

/-- Bound of the nonconstant part of the exponential series. -/
theorem gap_tsum_norm_expCoef_ne_zero {ι : Type} [Fintype ι] (c : ι → ℂ) :
    HasSum (fun b : ι → ℕ => if b = 0 then 0 else ‖gapExpCoef c b‖)
      (Real.exp (∑ i, ‖c i‖) - 1) := by
  have h := gap_hasSum_norm_expCoef c
  have h0 : HasSum (fun b : ι → ℕ => if b = 0 then ‖gapExpCoef c b‖ else 0) 1 := by
    convert hasSum_ite_eq (0 : ι → ℕ) (‖gapExpCoef c 0‖) using 1
    · ext b; split_ifs with hb <;> simp [hb]
    · simp [gapExpCoef_zero]
  convert h.sub h0 using 1
  ext b; split_ifs <;> simp

end GelfondSarnak.Spectral
