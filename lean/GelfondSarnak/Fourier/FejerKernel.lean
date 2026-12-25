module

/-
Adapted from `LambertDigits`, lean/LambertDigits/Primes/ShortSums/FejerFinite.lean, revision
c71cbfc0124c4b0a50bb669d94f092af56ac11f6. Apache-2.0; see the license of `LambertDigits`. See
THIRD_PARTY.md.
-/
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The finite Fejér kernel: positive weights and exact Fourier expansion

The coefficients are defined as finite difference frequencies.
No statement about infinite Fourier series is used.
-/

noncomputable section
open Finset Complex
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Fourier

def fejerFrequencies (L : ℕ) : Finset ℤ := by
  classical
  exact (univ : Finset (Fin L × Fin L)).image
    (fun ab => (ab.1.val : ℤ) - (ab.2.val : ℤ))

def fejerMultiple (L : ℕ) (c : ℤ) : ℕ := by
  classical
  exact ((univ : Finset (Fin L × Fin L)).filter
    (fun ab => (ab.1.val : ℤ) - (ab.2.val : ℤ) = c)).card

def fejerWeight (L : ℕ) (c : ℤ) : ℝ := (fejerMultiple L c : ℝ) / L

def fejerKernel (L : ℕ) (θ : UnitAddCircle) : ℝ :=
  ‖∑ a : Fin L, fourier (a.val : ℤ) θ‖ ^ 2 / L

/-- Paper: a:fejer. -/
theorem fejer_weight_nonneg (L : ℕ) (c : ℤ) : 0 ≤ fejerWeight L c := by
  unfold fejerWeight
  positivity

/-- Paper: a:fejer. -/
theorem fejer_kernel_nonneg (L : ℕ) (θ : UnitAddCircle) : 0 ≤ fejerKernel L θ := by
  unfold fejerKernel
  positivity

/-- Paper: a:fejer. -/
theorem fejer_fourier_expansion (L : ℕ) (θ : UnitAddCircle) :
    (∑ c ∈ fejerFrequencies L, (fejerWeight L c : ℂ) * fourier c θ) =
      (fejerKernel L θ : ℂ) := by
  classical
  have hnorm : ((‖∑ a : Fin L, fourier (a.val : ℤ) θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ ab : Fin L × Fin L, fourier ((ab.1.val : ℤ) - (ab.2.val : ℤ)) θ := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [map_sum, sum_mul, mul_sum, Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [sub_eq_add_neg, fourier_add, fourier_neg]
  have hgroup := Finset.sum_comp (s := (univ : Finset (Fin L × Fin L)))
    (fun c : ℤ => fourier c θ) (fun ab => (ab.1.val : ℤ) - (ab.2.val : ℤ))
  unfold fejerKernel
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  simp_rw [fejerWeight, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_eq_mul_div]
  rw [← sum_div, hnorm]
  congr 1
  simpa only [fejerFrequencies, fejerMultiple, nsmul_eq_mul] using hgroup.symm

/-- Paper: a:fejer. -/
theorem fejer_kernel_le (L : ℕ) (θ : UnitAddCircle) : fejerKernel L θ ≤ L := by
  by_cases hL : L = 0
  · simp [hL, fejerKernel]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hnorm : ‖∑ a : Fin L, fourier (a.val : ℤ) θ‖ ≤ L := by
    apply (norm_sum_le _ _).trans
    simpa only [fourier_apply, Circle.norm_coe, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using
      (le_rfl : (L : ℝ) ≤ L)
  unfold fejerKernel
  apply (div_le_iff₀ hL0).mpr
  simpa only [pow_two] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Paper: a:fejer.  For the required positive frequencies, an explicit injection
of R pairs suffices; the full triangle formula is not assumed. -/
theorem le_fejer_multiple {R n : ℕ} (hR : 1 ≤ R) (hn : n ≤ R) :
    R ≤ fejerMultiple (2 * R) (n : ℤ) := by
  classical
  let e : Fin R → Fin (2 * R) × Fin (2 * R) := fun i =>
    (⟨i.val + n, by omega⟩, ⟨i.val, by omega⟩)
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun z : Fin (2 * R) × Fin (2 * R) => z.2.val) hij
  have hm (i : Fin R) : e i ∈ (univ : Finset (Fin (2 * R) × Fin (2 * R))).filter
      (fun ab => (ab.1.val : ℤ) - (ab.2.val : ℤ) = (n : ℤ)) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    dsimp [e]
    push_cast
    ring
  have h := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin R))) e
    (fun i _ => hm i) (fun i _ j _ hij => he hij)
  simpa only [card_univ, Fintype.card_fin, fejerMultiple] using h

/-- Paper: a:fejer. -/
theorem fejer_weight_ge_half {R n : ℕ} (hR : 1 ≤ R) (hn : n ≤ R) :
    (1 / 2 : ℝ) ≤ fejerWeight (2 * R) (n : ℤ) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  unfold fejerWeight
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * R : ℕ))).mpr
  have h := le_fejer_multiple hR hn
  have hc : (R : ℝ) ≤ fejerMultiple (2 * R) (n : ℤ) := by exact_mod_cast h
  push_cast
  linarith

/-- Paper: a:fejer. -/
theorem mem_fejer_frequencies {R n : ℕ} (hR : 1 ≤ R) (hn : n ≤ R) :
    (n : ℤ) ∈ fejerFrequencies (2 * R) := by
  classical
  apply mem_image.mpr
  refine ⟨(⟨n, by omega⟩, ⟨0, by omega⟩), mem_univ _, ?_⟩
  simp


end GelfondSarnak.Fourier
