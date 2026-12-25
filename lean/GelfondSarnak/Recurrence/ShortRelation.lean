module

public import GelfondSarnak.Recurrence.IntegerCharacters
public import GelfondSarnak.Differencing.InverseWeyl

@[expose] public section

/-! # A short approximate relation forced by failure of recurrence -/

set_option autoImplicit false

noncomputable section

open Finset Polynomial
open scoped BigOperators

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. Combining the positive Fourier test and the
inverse Weyl estimate gives one common integer relation for all coordinates. -/
theorem short_relation_of_no_return {m k H N L : ℕ}
    (hk : 2 ≤ k) (hH : 0 < H) (hN : 0 < N) (hL : 0 < L)
    (r gap : ℝ) (hr : 0 < r) (hrone : r ≤ 1) (hgap : 0 < gap)
    (α : Fin m → ℝ)
    (hfar : ∀ z : ℕ, 1 ≤ z → z ≤ N → ∃ i, 2 * r < circleNorm (α i * (z : ℝ) ^ k))
    (hcutoff : 1 / (4 * (L : ℝ) * r) < r ^ m / 2)
    (herror : (k - 1 : ℕ) / (H : ℝ) + vdError (k - 1) H N + 1 / (2 * N * gap) <
      (r ^ m / 2) ^ (2 ^ (k - 1))) :
    ∃ a : Fin m → ℤ, (∃ i, a i ≠ 0) ∧
      (∀ i, (a i).natAbs ≤ k.factorial * H ^ (k - 1) * L) ∧
      circleNorm (∑ i, (a i : ℝ) * α i) < gap := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨v, hv, hvbound, hvlarge⟩ := exists_integer_mode_of_no_return
    (FiniteLaw.uniform (Fin N)) hL r hr hrone α (fun z => (z.val : ℝ) + 1) k
    (by
      intro z
      have h := hfar (z.val + 1) (by omega) (by have := z.isLt; omega)
      simpa only [Nat.cast_add, Nat.cast_one] using h) hcutoff
  let c : ℝ := ∑ i, (v i : ℝ) * α i
  let P : ℝ[X] := C c * X ^ k
  have hP : P.natDegree ≤ k := natDegree_C_mul_X_pow_le c k
  have hcoeff : P.coeff k = c := by simp [P]
  have hlarge : r ^ m / 2 ≤ ‖intervalMean 1 N (fun y => e (P.eval (y : ℝ)))‖ := by
    rw [intervalMean_eq_uniform 1 hN]
    have heq : (fun z : Fin N => e (P.eval ((1 : ℤ) + z.val : ℤ))) =
        (fun z : Fin N => e (c * ((z.val : ℝ) + 1) ^ k)) := by
      funext z
      simp [P, add_comm]
    simpa only [heq] using hvlarge.le
  obtain ⟨q, hqpos, hqbound, _hqdiv, hqrelation⟩ := interval_weyl_inverse_multiplier
    hk hH hN P hP 1 (r ^ m / 2) gap (by positivity) hgap hlarge herror
  refine ⟨fun i => (q : ℤ) * v i, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hv
    exact ⟨i, mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) hi⟩
  · intro i
    have hvnat : (v i).natAbs ≤ L := by
      have h : ((v i).natAbs : ℤ) ≤ L := by
        simpa only [Int.natCast_natAbs] using (hvbound i).le
      exact_mod_cast h
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Nat.mul_le_mul hqbound hvnat
  · rw [hcoeff] at hqrelation
    convert hqrelation using 1
    simp only [c, Finset.mul_sum, Int.cast_mul, Int.cast_natCast, mul_assoc]

end GelfondSarnak.Recurrence
