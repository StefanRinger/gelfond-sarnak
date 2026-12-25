import GelfondSarnak.Spectral.TorusPhases
import Mathlib.Algebra.Polynomial.Roots

/-!
# An integral direction separating a finite frequency set

The moment curve supplies an actual integral direction on which the
frequencies in any prescribed finite set are distinct. The proof avoids
every zero of one finite product of nonzero integer polynomials.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Polynomial

/-- The coefficient polynomial of an integral frequency row. -/
def frequencyEncodingPolynomial {d : ℕ} (k : Fin d → ℤ) : ℤ[X] :=
  ∑ i : Fin d, Polynomial.monomial i.val (k i)

/-- Paper: e:scalar. The encoding polynomial retains each original
integer frequency coordinate as its exact coefficient. -/
theorem frequencyEncodingPolynomial_coeff {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    (frequencyEncodingPolynomial k).coeff i.val = k i := by
  classical
  simp only [frequencyEncodingPolynomial, Polynomial.finset_sum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact if_neg (fun h => hji (Fin.ext h))
  · simp

/-- Paper: e:scalar. Distinct integral frequency rows have distinct
encoding polynomials, including the zero-dimensional case. -/
theorem frequencyEncodingPolynomial_injective {d : ℕ} :
    Function.Injective (frequencyEncodingPolynomial (d := d)) := by
  intro k l h
  ext i
  have hc := congrArg (fun p : ℤ[X] => p.coeff i.val) h
  simpa only [frequencyEncodingPolynomial_coeff] using hc

/-- Paper: e:scalar. For every original finite frequency set, an
actual integral moment-curve direction separates all its frequencies. -/
theorem exists_integer_frequency_separator {d : ℕ} (S : Finset (Fin d → ℤ)) :
    ∃ v : Fin d → ℤ, Set.InjOn (fun k : Fin d → ℤ => ∑ i, k i * v i) (↑S : Set _) := by
  classical
  let p : ℤ[X] := ∏ k ∈ S, ∏ l ∈ S.erase k,
    (frequencyEncodingPolynomial k - frequencyEncodingPolynomial l)
  have hp : p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    apply Finset.prod_ne_zero_iff.mpr
    intro l hl
    apply sub_ne_zero.mpr
    intro he
    exact (Finset.ne_of_mem_erase hl)
      (frequencyEncodingPolynomial_injective he).symm
  obtain ⟨n, hn⟩ := (Polynomial.eventually_eval_ne_zero_cofinite hp).exists
  refine ⟨fun i => n ^ i.val, ?_⟩
  intro k hk l hl he
  by_contra hkl
  have hzero : p.eval n = 0 := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub]
    apply Finset.prod_eq_zero hk
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hkl, hl⟩)
    apply sub_eq_zero.mpr
    simpa only [frequencyEncodingPolynomial, Polynomial.eval_finset_sum,
      Polynomial.eval_monomial] using he
  exact hn hzero

end GelfondSarnak.Spectral
