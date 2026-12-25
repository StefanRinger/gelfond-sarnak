module

public import GelfondSarnak.Differencing.FiniteLaw

@[expose] public section

/-! # Prefix-dependent finite probability laws

A later law may depend on every earlier draw. Integrating a normalized
later kernel preserves the original prefix marginal without independence.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GelfondSarnak.FiniteLaw

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Paper: b:sp-iteration. Adjoin a draw whose law is fixed by the prefix. -/
def bind (p : FiniteLaw α) (k : α → FiniteLaw β) : FiniteLaw (α × β) where
  weight x := p.weight x.1 * (k x.1).weight x.2
  nonneg x := mul_nonneg (p.nonneg x.1) ((k x.1).nonneg x.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, (k _).total, mul_one, p.total]

/-- Paper: b:sp-iteration. Exact iterated real expectation. -/
theorem bind_real (p : FiniteLaw α) (k : α → FiniteLaw β) (f : α × β → ℝ) :
    (p.bind k).real f = p.real (fun a => (k a).real (fun b => f (a, b))) := by
  simp only [real, bind, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Paper: b:sp-iteration. Exact iterated complex expectation. -/
theorem bind_complex (p : FiniteLaw α) (k : α → FiniteLaw β) (f : α × β → ℂ) :
    (p.bind k).complex f = p.complex (fun a => (k a).complex (fun b => f (a, b))) := by
  simp only [complex, bind, Fintype.sum_prod_type, Complex.ofReal_mul,
    Finset.mul_sum, mul_assoc]

/-- Paper: b:sp-iteration. Adaptive future draws preserve every prefix marginal. -/
theorem bind_prefix_real (p : FiniteLaw α) (k : α → FiniteLaw β) (f : α → ℝ) :
    (p.bind k).real (fun x => f x.1) = p.real f := by
  rw [bind_real]
  simp only [real_const]

/-- Paper: b:sp-iteration. The same marginal identity for complex tests. -/
theorem bind_prefix_complex (p : FiniteLaw α) (k : α → FiniteLaw β) (f : α → ℂ) :
    (p.bind k).complex (fun x => f x.1) = p.complex f := by
  rw [bind_complex]
  simp only [complex_const]

/-- Paper: b:sp-iteration. A kernel-wise bound passes to the original law. -/
theorem bind_real_le (p : FiniteLaw α) (k : α → FiniteLaw β)
    (f : α × β → ℝ) (bound : α → ℝ)
    (hbound : ∀ a, (k a).real (fun b => f (a, b)) ≤ bound a) :
    (p.bind k).real f ≤ p.real bound := by
  rw [bind_real]
  exact p.real_mono hbound

/-- Paper: b:sp-iteration. Taking the norm after drawing a prefix costs no independence. -/
theorem norm_bind_complex_le (p : FiniteLaw α) (k : α → FiniteLaw β)
    (f : α × β → ℂ) :
    ‖(p.bind k).complex f‖ ≤ p.real (fun a => ‖(k a).complex (fun b => f (a, b))‖) := by
  rw [bind_complex]
  exact p.norm_complex_le _

/-- Paper: conditioning order in the proof of b:local-window.
A later adaptive draw integrates out before a test of the untouched draw. -/
theorem last_active_real (p : FiniteLaw α) (k : α → FiniteLaw β)
    (future : α × β → FiniteLaw γ) (f : α × β → ℝ) :
    ((p.bind k).bind future).real (fun x => f x.1) =
      p.real (fun a => (k a).real (fun b => f (a, b))) := by
  rw [bind_prefix_real, bind_real]

/-- Paper: conditioning order in the proof of b:local-window.
Independent siblings can be integrated first after the prefix is fixed. -/
theorem bind_product_real_swap (p : FiniteLaw α) (k : α → FiniteLaw β)
    (sibling : α → FiniteLaw γ) (f : α × (β × γ) → ℝ) :
    (p.bind (fun a => (k a).prod (sibling a))).real f =
      p.real (fun a => (sibling a).real (fun c => (k a).real (fun b => f (a, (b, c))))) := by
  rw [bind_real]
  apply congrArg p.real
  funext a
  rw [prod_real]
  simp only [real, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  ring

end GelfondSarnak.FiniteLaw
