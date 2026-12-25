module

public import GelfondSarnak.Probability.Kernels

@[expose] public section

/-! # Exact finite pushforwards for common stage sample spaces -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.FiniteLaw

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The original image law, summing every fiber without restricting or renormalizing it. -/
def map (p : FiniteLaw α) (f : α → β) : FiniteLaw β where
  weight b := ∑ a, if f a = b then p.weight a else 0
  nonneg b := Finset.sum_nonneg (fun a _ => by split_ifs; exact p.nonneg a; exact le_rfl)
  total := by
    rw [Finset.sum_comm]
    simpa using p.total

/-- Paper: `b:sp-iteration`, changing the finite sample representation preserves the exact original
real expectation. -/
theorem map_real (p : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    (p.map f).real g = p.real (fun a => g (f a)) := by
  simp only [real, map, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Paper: `b:sp-iteration`, original complex expectations also survive the sample representation
exactly. -/
theorem map_complex (p : FiniteLaw α) (f : α → β) (g : β → ℂ) :
    (p.map f).complex g = p.complex (fun a => g (f a)) := by
  simp only [complex, map, Complex.ofReal_sum, Finset.sum_mul, apply_ite, Complex.ofReal_zero,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- A deterministic unused coordinate has total mass one. -/
def dirac (a : α) : FiniteLaw α where
  weight x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  total := by simp

/-- Paper: `b:sp-iteration`, unused common sample coordinates integrate out exactly. -/
theorem dirac_real (a : α) (f : α → ℝ) : (dirac a).real f = f a := by
  simp [real, dirac]

/-- Paper: `b:sp-iteration`, deterministic coordinates do not change a complex average. -/
theorem dirac_complex (a : α) (f : α → ℂ) : (dirac a).complex f = f a := by
  simp [complex, dirac, apply_ite]

/-- Paper: original offset marginals in b:local-window.
A common finite pool representation preserves every tested original coordinate. -/
theorem map_reader_real (p : FiniteLaw α) (embed : α → β) (read : β → α)
    (hread : ∀ a, read (embed a) = a) (f : α → ℝ) :
    (p.map embed).real (fun b => f (read b)) = p.real f := by
  rw [map_real]
  simp only [hread]

/-- Paper: original offset marginals in b:local-window.
The same coordinate identity preserves the full original Fourier law. -/
theorem map_reader_complex (p : FiniteLaw α) (embed : α → β) (read : β → α)
    (hread : ∀ a, read (embed a) = a) (f : α → ℂ) :
    (p.map embed).complex (fun b => f (read b)) = p.complex f := by
  rw [map_complex]
  simp only [hread]

end GelfondSarnak.FiniteLaw
