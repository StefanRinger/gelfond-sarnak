import GelfondSarnak.Automata.TwoEndsCoefficients
import GelfondSarnak.Automata.ProgressionIntervalFibres
import GelfondSarnak.Arithmetic.Convolution
import GelfondSarnak.GRH.PolynomialHigherMinorArcs
import GelfondSarnak.GRH.PolynomialBase
import GelfondSarnak.Foundation.Characters

/-!
# Quantitative signed bounds for the actual structured two-ends table

The all-degree GRH progression theorem is applied to the actual moving
interval fibres. All coefficients, moduli, end lengths and real polynomial
phases remain uniform. The final estimate keeps the original low and high
reset counts explicitly; it does not use the automatic comparison.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: cor:automatic-rate. The proved all-degree GRH progression
estimate controls every actual finite family of interval fibres, with its
exact number of coefficient terms and arbitrary real polynomial phase. -/
theorem grh_signed_interval_family_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (degree : ℕ) :
    ∃ constant : ℝ, 0 < constant ∧
      ∀ (Index : Type*) [Fintype Index] (N : ℕ), 2 ≤ N →
      ∀ phase : Polynomial ℝ, phase.natDegree ≤ degree →
      ∀ modulus : ℕ, 1 ≤ modulus →
      ∀ (residue : Index → ZMod modulus) (coefficient : Index → ℂ)
        (interval : Index → Finset ℕ),
      (∀ i, ‖coefficient i‖ ≤ 1) →
      (∀ i, Set.OrdConnected (interval i : Set ℕ)) →
      (∀ i n, n ∈ interval i → 1 ≤ n) →
      (∀ i n, n ∈ interval i → n ≤ N) →
      ∀ weight : Targets.ArithmeticWeight, GRH.IsSignedWeight weight →
      ‖∑ i, coefficient i * ∑ n ∈ (interval i).filter
        (fun n : ℕ => (n : ZMod modulus) = residue i),
          (weight.value n : ℂ) * e (phase.eval (n : ℝ))‖ ≤
        (Fintype.card Index : ℝ) * (constant * (N : ℝ) ^ (1 - GRH.polynomialExponent degree)) := by
  obtain ⟨constant, hconstant, hestimate⟩ := GRH.grh_polynomialTwistEstimate_all_degrees hGRH degree
  refine ⟨constant, hconstant, ?_⟩
  intro Index _ N hN phase hphase modulus hmodulus residue coefficient interval
    hcoefficient hconnected hlower hupper weight hweight
  have hfiber (i : Index) :
      ‖∑ n ∈ (interval i).filter (fun n : ℕ => (n : ZMod modulus) = residue i),
        (weight.value n : ℂ) * e (phase.eval (n : ℝ))‖ ≤
          constant * (N : ℝ) ^ (1 - GRH.polynomialExponent degree) := by
    obtain ⟨lower, upper, _horder, hbound, hinterval⟩ :=
      positive_ordConnected_finset_eq_Ioc (interval i) N (hconnected i) (hlower i) (hupper i)
    have hset : Finset.Ioc lower upper = Finset.Icc (lower + 1) upper := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [hinterval, hset]
    exact hestimate N hN phase hphase modulus hmodulus (residue i)
      (lower + 1) upper (by omega) hbound weight hweight
  calc
    _ ≤ ∑ i, ‖coefficient i * ∑ n ∈ (interval i).filter
        (fun n : ℕ => (n : ZMod modulus) = residue i),
          (weight.value n : ℂ) * e (phase.eval (n : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Index, constant * (N : ℝ) ^ (1 - GRH.polynomialExponent degree) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hcoefficient i) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hfiber i)
    _ = _ := by simp

/-- Paper: cor:automatic-rate. A bounded table on the original
input residue and a monotone high readout has the explicit uniform GRH
bound, including the actual number of residue/high fibres. -/
theorem grh_signed_intervalFiberTag_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (degree : ℕ) :
    ∃ constant : ℝ, 0 < constant ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ phase : Polynomial ℝ, phase.natDegree ≤ degree →
      ∀ (modulus highCount : ℕ), 1 ≤ modulus → ∀ hhigh : 0 < highCount,
      ∀ cutoff : ℕ, 1 ≤ cutoff → ∀ (value : ℕ → ℕ)
        (coefficient : ZMod modulus × Fin highCount → ℂ),
      MonotoneOn value (Set.Ici cutoff) →
      (∀ n ∈ Finset.Ico cutoff N, value n < highCount) →
      (∀ i, ‖coefficient i‖ ≤ 1) →
      ∀ weight : Targets.ArithmeticWeight, GRH.IsSignedWeight weight →
      ‖∑ n ∈ Finset.Ico cutoff N,
        coefficient (intervalFiberTag modulus highCount hhigh value n) *
          ((weight.value n : ℂ) * e (phase.eval (n : ℝ)))‖ ≤
        ((modulus * highCount : ℕ) : ℝ) *
          (constant * (N : ℝ) ^ (1 - GRH.polynomialExponent degree)) := by
  obtain ⟨constant, hconstant, hfamily⟩ := grh_signed_interval_family_bound hGRH degree
  refine ⟨constant, hconstant, ?_⟩
  intro N hN phase hphase modulus highCount hmodulus hhigh cutoff hcutoff
    value coefficient hmono hvalue hcoefficient weight hweight
  letI : NeZero modulus := ⟨by omega⟩
  rw [sum_intervalFiberTag_eq_fibres modulus highCount hhigh cutoff N value hvalue]
  have h := hfamily (ZMod modulus × Fin highCount) N hN phase hphase modulus hmodulus
    (fun i => i.1) coefficient (fun i => orderedWindowFiber value cutoff N i.2.val)
    hcoefficient (fun i => orderedWindowFiber_ordConnected value cutoff N i.2.val hmono)
    (fun i n hn => hcutoff.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1)
    (fun i n hn => (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2.le) weight hweight
  simpa only [Fintype.card_prod, ZMod.card, Fintype.card_fin] using h

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

end ResetFrame
end
end GelfondSarnak.Automata
