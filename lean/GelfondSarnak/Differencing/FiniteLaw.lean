module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Finite probability laws

Draws need not be uniform. The weight normalization is part of the law,
and all Cauchy--Schwarz and product identities are proved from it.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators ComplexConjugate

/-- Paper: a:vd. An arbitrary probability law on a finite sample space. -/
structure FiniteLaw (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

namespace FiniteLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Paper: a:vd. Real expectation under a finite law. -/
def real (p : FiniteLaw ι) (f : ι → ℝ) : ℝ := ∑ i, p.weight i * f i

/-- Paper: a:vd. Complex expectation under a finite law. -/
def complex (p : FiniteLaw ι) (f : ι → ℂ) : ℂ := ∑ i, (p.weight i : ℂ) * f i

@[simp] theorem real_const (p : FiniteLaw ι) (c : ℝ) : p.real (fun _ => c) = c := by
  simp only [real, ← Finset.sum_mul, p.total, one_mul]

@[simp] theorem complex_const (p : FiniteLaw ι) (c : ℂ) : p.complex (fun _ => c) = c := by
  rw [complex, ← Finset.sum_mul, ← Complex.ofReal_sum, p.total]
  simp

theorem real_add (p : FiniteLaw ι) (f g : ι → ℝ) :
    p.real (fun i => f i + g i) = p.real f + p.real g := by
  simp [real, mul_add, Finset.sum_add_distrib]

theorem real_sub (p : FiniteLaw ι) (f g : ι → ℝ) :
    p.real (fun i => f i - g i) = p.real f - p.real g := by
  simp [real, mul_sub, Finset.sum_sub_distrib]

theorem real_mul_const (p : FiniteLaw ι) (f : ι → ℝ) (c : ℝ) :
    p.real (fun i => f i * c) = p.real f * c := by
  simp only [real, ← mul_assoc, Finset.sum_mul]

theorem real_const_mul (p : FiniteLaw ι) (c : ℝ) (f : ι → ℝ) :
    p.real (fun i => c * f i) = c * p.real f := by
  simpa only [mul_comm] using p.real_mul_const f c

theorem complex_add (p : FiniteLaw ι) (f g : ι → ℂ) :
    p.complex (fun i => f i + g i) = p.complex f + p.complex g := by
  simp [complex, mul_add, Finset.sum_add_distrib]

theorem complex_sub (p : FiniteLaw ι) (f g : ι → ℂ) :
    p.complex (fun i => f i - g i) = p.complex f - p.complex g := by
  simp [complex, mul_sub, Finset.sum_sub_distrib]

theorem complex_mul_const (p : FiniteLaw ι) (f : ι → ℂ) (c : ℂ) :
    p.complex (fun i => f i * c) = p.complex f * c := by
  simp only [complex, ← mul_assoc, Finset.sum_mul]

theorem complex_const_mul (p : FiniteLaw ι) (c : ℂ) (f : ι → ℂ) :
    p.complex (fun i => c * f i) = c * p.complex f := by
  simpa only [mul_comm] using p.complex_mul_const f c

theorem complex_conj (p : FiniteLaw ι) (f : ι → ℂ) :
    p.complex (fun i => conj (f i)) = conj (p.complex f) := by
  simp [complex, map_sum, map_mul]

theorem complex_re (p : FiniteLaw ι) (f : ι → ℂ) :
    (p.complex f).re = p.real (fun i => (f i).re) := by
  simp [complex, real, Complex.mul_re]

theorem real_nonneg (p : FiniteLaw ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ p.real f := Finset.sum_nonneg fun i hi => mul_nonneg (p.nonneg i) (hf i)

theorem real_mono (p : FiniteLaw ι) {f g : ι → ℝ} (hf : ∀ i, f i ≤ g i) :
    p.real f ≤ p.real g :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i) (p.nonneg i)

theorem real_le_const (p : FiniteLaw ι) {f : ι → ℝ} (C : ℝ) (hf : ∀ i, f i ≤ C) :
    p.real f ≤ C := (p.real_mono hf).trans_eq (p.real_const C)

theorem norm_complex_le (p : FiniteLaw ι) (f : ι → ℂ) :
    ‖p.complex f‖ ≤ p.real (fun i => ‖f i‖) := by
  calc
    ‖p.complex f‖ ≤ ∑ i, ‖(p.weight i : ℂ) * f i‖ := norm_sum_le _ _
    _ = _ := by simp [real, norm_mul, Complex.norm_real, abs_of_nonneg (p.nonneg _)]

theorem norm_complex_le_const (p : FiniteLaw ι) (f : ι → ℂ) (C : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ C) : ‖p.complex f‖ ≤ C :=
  (p.norm_complex_le f).trans (p.real_le_const C hf)

/-- Paper: a:vd. Weighted real Cauchy--Schwarz, without a sign assumption on the values. -/
theorem real_sq_le (p : FiniteLaw ι) (f : ι → ℝ) :
    (p.real f) ^ 2 ≤ p.real (fun i => f i ^ 2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := p.weight) (g := fun i => p.weight i * f i ^ 2)
    (r := fun i => p.weight i * f i)
    (fun i hi => p.nonneg i)
    (fun i hi => mul_nonneg (p.nonneg i) (sq_nonneg _))
    (fun i hi => by nlinarith)
  simpa only [p.total, one_mul, real] using h

/-- Paper: a:vd. Weighted complex Cauchy--Schwarz. -/
theorem norm_complex_sq_le (p : FiniteLaw ι) (f : ι → ℂ) :
    ‖p.complex f‖ ^ 2 ≤ p.real (fun i => ‖f i‖ ^ 2) := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (p.norm_complex_le f) 2).trans
    (p.real_sq_le (fun i => ‖f i‖))

/-- Paper: a:vd. A product law represents independent draws. -/
def prod (p : FiniteLaw ι) (q : FiniteLaw κ) : FiniteLaw (ι × κ) where
  weight x := p.weight x.1 * q.weight x.2
  nonneg x := mul_nonneg (p.nonneg x.1) (q.nonneg x.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, q.total, mul_one, p.total]

/-- Paper: a:vd. Independent real expectations iterate. -/
theorem prod_real (p : FiniteLaw ι) (q : FiniteLaw κ) (f : ι × κ → ℝ) :
    (p.prod q).real f = p.real (fun i => q.real (fun j => f (i,j))) := by
  simp only [real, prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Paper: a:vd. Independent complex expectations iterate. -/
theorem prod_complex (p : FiniteLaw ι) (q : FiniteLaw κ) (f : ι × κ → ℂ) :
    (p.prod q).complex f = p.complex (fun i => q.complex (fun j => f (i,j))) := by
  simp only [complex, prod, Fintype.sum_prod_type, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

/-- Paper: a:vd. The uniform probability law on a nonempty finite space. -/
def uniform (ι : Type*) [Fintype ι] [Nonempty ι] : FiniteLaw ι where
  weight _ := (Fintype.card ι : ℝ)⁻¹
  nonneg _ := inv_nonneg.2 (Nat.cast_nonneg _)
  total := by
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hcard]

/-- Paper: a:vd. Uniform expectation is the normalized sum. -/
theorem uniform_complex [Nonempty ι] (f : ι → ℂ) :
    (uniform ι).complex f = (Fintype.card ι : ℂ)⁻¹ * ∑ i, f i := by
  simp only [complex, uniform, Complex.ofReal_inv, Complex.ofReal_natCast, Finset.mul_sum]

/-- Paper: a:vd. Real expectations commute with a finite sum. -/
theorem real_sum (p : FiniteLaw ι) (f : κ → ι → ℝ) :
    p.real (fun i => ∑ j, f j i) = ∑ j, p.real (f j) := by
  simp only [real, Finset.mul_sum]
  exact Finset.sum_comm

/-- Paper: a:vd. Complex expectations commute with a finite sum. -/
theorem complex_sum (p : FiniteLaw ι) (f : κ → ι → ℂ) :
    p.complex (fun i => ∑ j, f j i) = ∑ j, p.complex (f j) := by
  simp only [complex, Finset.mul_sum]
  exact Finset.sum_comm

/-- Paper: a:vd. Independent products factor exactly. -/
theorem prod_complex_mul (p : FiniteLaw ι) (q : FiniteLaw κ) (f : ι → ℂ) (g : κ → ℂ) :
    (p.prod q).complex (fun x => f x.1 * g x.2) = p.complex f * q.complex g := by
  rw [prod_complex]
  simp_rw [q.complex_const_mul]
  exact p.complex_mul_const f _

/-- Paper: a:vd. The squared norm is the real part of the independent-copy correlation. -/
theorem norm_complex_sq_eq_pair (p : FiniteLaw ι) (f : ι → ℂ) :
    ‖p.complex f‖ ^ 2 =
      ((p.prod p).complex (fun x => f x.2 * conj (f x.1))).re := by
  have h := p.prod_complex_mul p (fun i => conj (f i)) f
  simp only [p.complex_conj] at h
  rw [show (fun x : ι × ι => f x.2 * conj (f x.1)) =
      (fun x => conj (f x.1) * f x.2) by funext x; ring, h]
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re]
  <;> ring

/-- Paper: a:vd. Uniform real expectation is the normalized sum. -/
theorem uniform_real [Nonempty ι] (f : ι → ℝ) :
    (uniform ι).real f = (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i := by
  simp only [real, uniform, Finset.mul_sum]

end FiniteLaw

end GelfondSarnak
