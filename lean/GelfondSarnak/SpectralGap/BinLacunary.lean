import GelfondSarnak.Spectral.AdditiveCocycle
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Lacunary exponential deviations on a probability space with integral characters

A `BinCharacterBase` is a compact probability space together with a group of integral
characters whose nonzero members push the measure to circle Haar measure. The full letter torus
and the circle carrying a length line are the two instances. A lacunary sequence of frequencies is
dissociated, hence the exponential moments of its partial sums are bounded by a product.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Paper: e:binary-proof. A base space with its integral characters. -/
structure BinCharacterBase {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (Γ : Type*) [AddCommGroup Γ] where
  /-- The pairing of a frequency with a point -/
  pair : Γ → X → FrequencyCircle
  pair_add : ∀ m n x, pair (m + n) x = pair m x + pair n x
  pair_cont : ∀ n, Continuous (pair n)
  pair_mp : ∀ n, n ≠ 0 → MeasurePreserving (pair n) μ circleHaar

namespace BinCharacterBase

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {Γ : Type*} [AddCommGroup Γ] (B : BinCharacterBase μ Γ)

/-- The unimodular character of a frequency. -/
def char (n : Γ) (x : X) : ℂ := fourier 1 (B.pair n x)

theorem pair_zero (x : X) : B.pair 0 x = 0 := by
  have h := B.pair_add 0 0 x
  simpa using h

theorem pair_neg (n : Γ) (x : X) : B.pair (-n) x = - B.pair n x := by
  have h := B.pair_add n (-n) x
  rw [add_neg_cancel, pair_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem char_add (m n : Γ) (x : X) : B.char (m + n) x = B.char m x * B.char n x := by
  unfold char
  rw [B.pair_add, fourier_one_add]

theorem char_neg (n : Γ) (x : X) : B.char (-n) x = conj (B.char n x) := by
  unfold char
  rw [B.pair_neg, fourier_one, fourier_one, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

theorem norm_char (n : Γ) (x : X) : ‖B.char n x‖ = 1 := Circle.norm_coe _

theorem continuous_char (n : Γ) : Continuous (B.char n) :=
  (fourier 1).continuous.comp (B.pair_cont n)

theorem integral_char (n : Γ) (hn : n ≠ 0) : ∫ x, B.char n x ∂μ = 0 := by
  have hmp := B.pair_mp n hn
  have h : ∫ t, (fourier 1 t : ℂ) ∂circleHaar = ∫ x, B.char n x ∂μ := by
    rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable
      (fourier 1).continuous.aestronglyMeasurable
  rw [← h, integral_fourier_circleHaar]
  simp

/-- One real lacunary term. -/
def term (c : ℂ) (n : Γ) (x : X) : ℝ := (c * B.char n x).re

theorem continuous_term (c : ℂ) (n : Γ) : Continuous (B.term c n) :=
  Complex.continuous_re.comp (continuous_const.mul (B.continuous_char n))

theorem abs_term_le (c : ℂ) (n : Γ) (x : X) : |B.term c n x| ≤ ‖c‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, B.norm_char, mul_one]

theorem term_eq (c : ℂ) (n : Γ) (x : X) :
    (B.term c n x : ℂ) = c / 2 * B.char n x + conj c / 2 * B.char (-n) x := by
  unfold term
  rw [Complex.re_eq_add_conj, map_mul, B.char_neg]
  ring

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

theorem integrable_cont {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_three {f g h : X → ℂ} (a b c : ℂ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) :
    ∫ x, (a * f x + (b * g x + c * h x)) ∂μ =
      a * ∫ x, f x ∂μ + (b * ∫ x, g x ∂μ + c * ∫ x, h x ∂μ) := by
  have h1 : Integrable (fun x => b * g x + c * h x) μ := (hg.const_mul b).add (hh.const_mul c)
  rw [integral_add (hf.const_mul a) h1, integral_add (hg.const_mul b) (hh.const_mul c),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- The product of affine functions of lacunary terms. -/
def prodTerm (A b : ℝ) (c : ℂ) (n : ℕ → Γ) (m : ℕ) (x : X) : ℂ :=
  ∏ r ∈ Finset.range m, ((A : ℂ) + b * (B.term c (n r) x : ℂ))

theorem continuous_prodTerm (A b : ℝ) (c : ℂ) (n : ℕ → Γ) (m : ℕ) :
    Continuous (B.prodTerm A b c n m) :=
  continuous_finsetProd _ (fun r _ => continuous_const.add
    (continuous_const.mul (Complex.continuous_ofReal.comp (B.continuous_term c (n r)))))

theorem integral_char_mul_prodTerm (A b : ℝ) (c : ℂ) (n : ℕ → Γ) (ℓ : Γ →+ ℝ) (m : ℕ) :
    ∀ γ : Γ, (∑ r ∈ Finset.range m, |ℓ (n r)|) < |ℓ γ| →
      ∫ x, B.char γ x * B.prodTerm A b c n m x ∂μ = 0 := by
  induction m with
  | zero =>
      intro γ hγ
      have : γ ≠ 0 := by
        rintro rfl
        simp at hγ
      simpa [prodTerm] using B.integral_char γ this
  | succ m ih =>
      intro γ hγ
      rw [Finset.sum_range_succ] at hγ
      have h1 : (∑ r ∈ Finset.range m, |ℓ (n r)|) < |ℓ (γ + n m)| := by
        have := abs_sub_abs_le_abs_sub (ℓ γ) (-ℓ (n m))
        rw [abs_neg, sub_neg_eq_add] at this
        rw [map_add]; linarith
      have h2 : (∑ r ∈ Finset.range m, |ℓ (n r)|) < |ℓ (γ + -n m)| := by
        have := abs_sub_abs_le_abs_sub (ℓ γ) (ℓ (n m))
        rw [map_add, map_neg, ← sub_eq_add_neg]; linarith
      have h0 : (∑ r ∈ Finset.range m, |ℓ (n r)|) < |ℓ γ| := by
        linarith [abs_nonneg (ℓ (n m))]
      have hexp : ∀ x, B.char γ x * B.prodTerm A b c n (m + 1) x =
          (A : ℂ) * (B.char γ x * B.prodTerm A b c n m x) +
          ((b * c / 2 : ℂ) * (B.char (γ + n m) x * B.prodTerm A b c n m x) +
          (b * conj c / 2 : ℂ) * (B.char (γ + -n m) x * B.prodTerm A b c n m x)) := by
        intro x
        have hs : B.prodTerm A b c n (m + 1) x =
            B.prodTerm A b c n m x * ((A : ℂ) + b * (B.term c (n m) x : ℂ)) :=
          Finset.prod_range_succ _ _
        rw [hs, B.term_eq, B.char_add, B.char_add]
        ring
      have hc : ∀ δ : Γ, Integrable (fun x => B.char δ x * B.prodTerm A b c n m x) μ :=
        fun δ => integrable_cont μ ((B.continuous_char δ).mul (B.continuous_prodTerm A b c n m))
      simp_rw [hexp]
      rw [integral_three _ _ _ (hc _) (hc _) (hc _), ih _ h0, ih _ h1, ih _ h2]
      simp

/-- Paper: e:binary-proof. Dissociated products integrate to the product of constants. -/
theorem integral_prodTerm (A b : ℝ) (c : ℂ) (n : ℕ → Γ) (ℓ : Γ →+ ℝ)
    (h : ∀ m, (∑ r ∈ Finset.range m, |ℓ (n r)|) < |ℓ (n m)|) (m : ℕ) :
    ∫ x, B.prodTerm A b c n m x ∂μ = (A : ℂ) ^ m := by
  induction m with
  | zero => simp [prodTerm]
  | succ m ih =>
      have hexp : ∀ x, B.prodTerm A b c n (m + 1) x =
          (A : ℂ) * B.prodTerm A b c n m x +
          ((b * c / 2 : ℂ) * (B.char (n m) x * B.prodTerm A b c n m x) +
          (b * conj c / 2 : ℂ) * (B.char (-n m) x * B.prodTerm A b c n m x)) := by
        intro x
        have hs : B.prodTerm A b c n (m + 1) x =
            B.prodTerm A b c n m x * ((A : ℂ) + b * (B.term c (n m) x : ℂ)) :=
          Finset.prod_range_succ _ _
        rw [hs, B.term_eq]
        ring
      have hc : ∀ δ : Γ, Integrable (fun x => B.char δ x * B.prodTerm A b c n m x) μ :=
        fun δ => integrable_cont μ ((B.continuous_char δ).mul (B.continuous_prodTerm A b c n m))
      have h' : (∑ r ∈ Finset.range m, |ℓ (n r)|) < |ℓ (-n m)| := by
        rw [map_neg, abs_neg]; exact h m
      simp_rw [hexp]
      rw [integral_three _ _ _ (integrable_cont μ (B.continuous_prodTerm A b c n m)) (hc _) (hc _),
        ih,
        B.integral_char_mul_prodTerm A b c n ℓ m _ (h m),
        B.integral_char_mul_prodTerm A b c n ℓ m _ h']
      simp [pow_succ, mul_comm]

/-- Growth by a factor three makes a sequence dissociated. -/
theorem lacunary_sum_lt (f : ℕ → ℝ) (h0 : 0 < f 0) (h3 : ∀ m, 3 * f m ≤ f (m + 1)) (m : ℕ) :
    0 < f m ∧ (∑ r ∈ Finset.range m, f r) < f m := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have := h3 m
      constructor <;> linarith [ih.1, ih.2]

/-- Exponential moments of lacunary partial sums. -/
theorem integral_exp_le (c : ℂ) (n : ℕ → Γ) (ℓ : Γ →+ ℝ)
    (h : ∀ m, (∑ r ∈ Finset.range m, |ℓ (n r)|) < |ℓ (n m)|) (U s : ℝ) (hs : 0 ≤ s)
    (hc : ‖c‖ ≤ U) (hsU : s * U ≤ 1) (m : ℕ) :
    ∫ x, Real.exp (s * ∑ r ∈ Finset.range m, B.term c (n r) x) ∂μ ≤
      Real.exp ((s * U) ^ 2 * m) := by
  have hU : 0 ≤ U := (norm_nonneg _).trans hc
  have hreal : ∫ x, ∏ r ∈ Finset.range m, ((1 + (s * U) ^ 2) + s * B.term c (n r) x) ∂μ =
      (1 + (s * U) ^ 2) ^ m := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have := B.integral_prodTerm (1 + (s * U) ^ 2) s c n ℓ h m
    push_cast at this ⊢
    rw [← this]
    apply integral_congr_ae
    filter_upwards with x
    simp [prodTerm]
  calc
    _ ≤ ∫ x, ∏ r ∈ Finset.range m, ((1 + (s * U) ^ 2) + s * B.term c (n r) x) ∂μ := by
      apply integral_mono
      · exact integrable_cont μ (Real.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ (fun r _ => B.continuous_term c (n r)))))
      · exact integrable_cont μ (continuous_finsetProd _ (fun r _ => continuous_const.add
          (continuous_const.mul (B.continuous_term c (n r)))))
      · intro x
        simp only
        rw [Finset.mul_sum, Real.exp_sum]
        apply Finset.prod_le_prod₀ (fun r _ => (Real.exp_pos _).le)
        intro r _
        have ht := B.abs_term_le c (n r) x
        have h1 : |s * B.term c (n r) x| ≤ s * U := by
          rw [abs_mul, abs_of_nonneg hs]
          exact mul_le_mul_of_nonneg_left (ht.trans hc) hs
        have h2 := Real.abs_exp_sub_one_sub_id_le (h1.trans hsU)
        have h3 : (s * B.term c (n r) x) ^ 2 ≤ (s * U) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith [(abs_le.mp h2).2]
    _ = (1 + (s * U) ^ 2) ^ m := hreal
    _ ≤ Real.exp ((s * U) ^ 2) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp ((s * U) ^ 2)]
    _ = _ := by rw [← Real.exp_nat_mul, mul_comm]

/-- Paper: e:binary-proof. Exponential deviation of one lacunary partial sum. -/
theorem measure_sum_ge_le (U ν : ℝ) (hU : 0 < U) (hν : 0 < ν) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (c : ℂ) (n : ℕ → Γ) (ℓ : Γ →+ ℝ), ‖c‖ ≤ U →
      (∀ m, (∑ r ∈ Finset.range m, |ℓ (n r)|) < |ℓ (n m)|) →
      ∀ m K : ℕ, m ≤ K →
        μ.real {x | ν * K ≤ ∑ r ∈ Finset.range m, B.term c (n r) x} ≤ Real.exp (-κ * K) := by
  let s := min (1 / U) (ν / (2 * U ^ 2))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s * U ≤ 1 := by
    calc s * U ≤ 1 / U * U := mul_le_mul_of_nonneg_right (min_le_left _ _) hU.le
      _ = 1 := by field_simp
  have hs2 : s * U ^ 2 ≤ ν / 2 := by
    calc s * U ^ 2 ≤ ν / (2 * U ^ 2) * U ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ν / 2 := by field_simp
  refine ⟨s * ν / 2, by positivity, ?_⟩
  intro c n ℓ hc h m K hmK
  have hcont : Continuous (fun x => ∑ r ∈ Finset.range m, B.term c (n r) x) :=
    continuous_finsetSum _ (fun r _ => B.continuous_term c (n r))
  have hm := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ)
    (X := fun x => ∑ r ∈ Finset.range m, B.term c (n r) x) (ν * K) hs.le
    (integrable_cont μ (Real.continuous_exp.comp (continuous_const.mul hcont)))
  refine hm.trans ?_
  have hmgf : ProbabilityTheory.mgf (fun x => ∑ r ∈ Finset.range m, B.term c (n r) x) μ s ≤
      Real.exp ((s * U) ^ 2 * m) := B.integral_exp_le c n ℓ h U s hs.le hc hs1 m
  refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hK : (m : ℝ) ≤ K := by exact_mod_cast hmK
  have h1 : (s * U) ^ 2 * m ≤ s * (ν / 2) * K := by
    calc (s * U) ^ 2 * m ≤ (s * U) ^ 2 * K := by gcongr
      _ = s * (s * U ^ 2) * K := by ring
      _ ≤ s * (ν / 2) * K := by gcongr
  linarith

end BinCharacterBase

end GelfondSarnak.Spectral
