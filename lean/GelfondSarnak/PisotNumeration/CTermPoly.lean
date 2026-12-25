import GelfondSarnak.PisotNumeration.CTermStatement
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Integer-valued polynomials and the class modulus `s!M`

Paper, Lemma `c:ray-tori`: "If `P(n+j)+b_j = P(j)+b_j+(s!)^{−1}∑_l a_{jl}n^l` ... The rational
part is fixed modulo `M` on classes modulo `s!M`."

For a rational polynomial `P` of degree `s` that is integer-valued on `ℕ`, `s!P` has integral
coefficients (Newton's forward-difference formula, `shift_eq_sum_fwdDiff_iter`, in the binomial
basis `n(n−1)⋯(n−k+1) = k!·C(n,k)`):

* `cterm_factorial_poly`: an integral `G` of degree `≤ s` with `G(n) = s!P(n)`;
* `cterm_shift_coeffs`: integral `a_{jl}` with `s!(P(n+j) − P(j)) = ∑_l a_{jl}n^{l+1}`;
* `cterm_intEval_modEq`: `P(n+j) ≡ P(u+j) (mod M)` whenever `n ≡ u (mod s!M)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Polynomial Finset

/-- The integer value of an integer-valued polynomial is its floor. -/
theorem cterm_intEval_cast {P : Polynomial ℚ} (hP : IntegerValued P) (n : ℕ) :
    ((intEval P n : ℤ) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨m, hm⟩ := hP n
  unfold intEval
  rw [hm, Int.floor_intCast]

/-- Paper: c:ray-tori. For an integer-valued `P` of degree `s`, there is an integral
polynomial `G` of degree `≤ s` with `G(n) = s!P(n)` on `ℕ`. -/
theorem cterm_factorial_poly (P : Polynomial ℚ) (hP : IntegerValued P) :
    ∃ G : Polynomial ℤ, G.natDegree ≤ P.natDegree ∧
      ∀ n : ℕ, ((G.eval (n : ℤ) : ℤ) : ℚ) = (P.natDegree.factorial : ℚ) * P.eval (n : ℚ) := by
  set s := P.natDegree with hs
  set f : ℚ → ℚ := P.eval with hf
  -- the forward differences at `0` are integers
  set dZ : ℕ → ℤ := fun k => ∑ i ∈ range (k + 1),
    (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * intEval P i with hdZ
  have hd : ∀ k, ((dZ k : ℤ) : ℚ) = (fwdDiff 1)^[k] f 0 := by
    intro k
    rw [fwdDiff_iter_eq_sum_shift]
    simp only [hdZ]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cterm_intEval_cast hP i, zsmul_eq_mul]
    simp [hf]
  -- Newton's formula restricted to `k ≤ s`
  have hnewton : ∀ n : ℕ, f n = ∑ k ∈ range (s + 1), (n.choose k : ℚ) * (dZ k : ℚ) := by
    intro n
    have h := shift_eq_sum_fwdDiff_iter (1 : ℚ) f n 0
    rw [zero_add, nsmul_eq_mul, mul_one] at h
    rw [h]
    have e1 : ∑ k ∈ range (n + 1), n.choose k • (fwdDiff 1)^[k] f 0 =
        ∑ k ∈ range (n + s + 1), (n.choose k : ℚ) * (dZ k : ℚ) := by
      rw [← Finset.sum_subset (range_subset_range.2 (by omega : n + 1 ≤ n + s + 1))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [nsmul_eq_mul, hd]
      · intro k hk hk'
        rw [mem_range] at hk hk'
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    rw [e1]
    symm
    refine Finset.sum_subset (range_subset_range.2 (by omega)) fun k hk hk' => ?_
    rw [mem_range] at hk hk'
    have hz := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P) (n := k) (by omega)
    rw [hd, hf, hz]
    simp
  set G : Polynomial ℤ := ∑ k ∈ range (s + 1),
    C (dZ k * ((s.factorial / k.factorial : ℕ) : ℤ)) * descPochhammer ℤ k with hG
  refine ⟨G, ?_, fun n => ?_⟩
  · refine (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    rw [mem_range] at hk
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    omega
  · have hev : G.eval (n : ℤ) = ∑ k ∈ range (s + 1),
        dZ k * ((s.factorial / k.factorial : ℕ) : ℤ) * (n.descFactorial k : ℤ) := by
      rw [hG, eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
    have hn' := hnewton n
    simp only [hf] at hn'
    rw [hev, hn', Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial (show k ≤ s by omega)
    rw [hm, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
    push_cast
    ring

/-- Paper: c:ray-tori. For an integer-valued `P` of degree `s` and a shift `j`, there are
integers `a_{jl}` with `s!(P(n + j) − P(j)) = ∑_{l<s} a_{jl}n^{l+1}` for all `n`, and they come
from an integral polynomial `Q` of degree `≤ s` with `Q(n) = s!P(n + j)`. -/
theorem cterm_shift_coeffs (P : Polynomial ℚ) (hP : IntegerValued P) (j : ℕ) :
    ∃ (Q : Polynomial ℤ), Q.natDegree ≤ P.natDegree ∧
      (∀ n : ℕ, ((Q.eval (n : ℤ) : ℤ) : ℚ) =
        (P.natDegree.factorial : ℚ) * P.eval ((n + j : ℕ) : ℚ)) ∧
      ∀ n : ℕ, ((P.natDegree.factorial : ℕ) : ℚ) * (P.eval ((n + j : ℕ) : ℚ) - P.eval (j : ℚ)) =
        ∑ l : Fin P.natDegree, ((Q.coeff ((l : ℕ) + 1) : ℤ) : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1) := by
  obtain ⟨G, hGdeg, hGev⟩ := cterm_factorial_poly P hP
  set s := P.natDegree with hs
  set Q : Polynomial ℤ := G.comp (X + C (j : ℤ)) with hQ
  have hQdeg : Q.natDegree ≤ s := by
    rw [hQ]
    refine natDegree_comp_le.trans ?_
    rw [natDegree_X_add_C, mul_one]
    exact hGdeg
  have hQev : ∀ n : ℕ, ((Q.eval (n : ℤ) : ℤ) : ℚ) = (s.factorial : ℚ) * P.eval ((n + j : ℕ) : ℚ) := by
    intro n
    rw [hQ, eval_comp]
    simp only [eval_add, eval_X, eval_C]
    have := hGev (n + j)
    push_cast at this ⊢
    exact this
  refine ⟨Q, hQdeg, hQev, fun n => ?_⟩
  have hsum : ∀ m : ℕ, ((Q.eval (m : ℤ) : ℤ) : ℚ) =
      ∑ i ∈ range (s + 1), ((Q.coeff i : ℤ) : ℚ) * (m : ℚ) ^ i := by
    intro m
    rw [eval_eq_sum_range' (n := s + 1) (by omega)]
    push_cast
    rfl
  have h0 : ((Q.coeff 0 : ℤ) : ℚ) = (s.factorial : ℚ) * P.eval (j : ℚ) := by
    have := hQev 0
    rw [hsum 0] at this
    rw [Finset.sum_range_succ'] at this
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at this
    have e : ∑ i ∈ range s, ((Q.coeff (i + 1) : ℤ) : ℚ) * (0 : ℚ) ^ (i + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    rw [e, zero_add] at this
    exact this
  have h1 := hsum n
  rw [hQev n, Finset.sum_range_succ', h0] at h1
  simp only [pow_zero, mul_one] at h1
  rw [mul_sub, h1]
  simp only [add_sub_cancel_right]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((Q.coeff (i + 1) : ℤ) : ℚ) * (n : ℚ) ^ (i + 1)) s]

/-- Paper: c:ray-tori. "The rational part is fixed modulo `M` on classes modulo `s!M`":
`P(n + j) ≡ P(u + j) (mod M)` whenever `n ≡ u (mod s!M)`. -/
theorem cterm_intEval_modEq (P : Polynomial ℚ) (hP : IntegerValued P) (j M : ℕ) {n u : ℕ}
    (hnu : n ≡ u [MOD P.natDegree.factorial * M]) :
    (M : ℤ) ∣ intEval P (n + j) - intEval P (u + j) := by
  obtain ⟨Q, -, hQev, -⟩ := cterm_shift_coeffs P hP j
  set s := P.natDegree
  have hQ : (s.factorial : ℤ) * (intEval P (n + j) - intEval P (u + j)) =
      Q.eval (n : ℤ) - Q.eval (u : ℤ) := by
    have h1 := hQev n
    have h2 := hQev u
    rw [← cterm_intEval_cast hP] at h1 h2
    have : ((Q.eval (n : ℤ) - Q.eval (u : ℤ) : ℤ) : ℚ) =
        (((s.factorial : ℤ) * (intEval P (n + j) - intEval P (u + j)) : ℤ) : ℚ) := by
      push_cast; rw [h1, h2]; ring
    exact_mod_cast this.symm
  have hdvd : ((s.factorial * M : ℕ) : ℤ) ∣ Q.eval (n : ℤ) - Q.eval (u : ℤ) := by
    have hmod : ((s.factorial * M : ℕ) : ℤ) ∣ (n : ℤ) - (u : ℤ) := hnu.symm.dvd
    exact hmod.trans (Polynomial.sub_dvd_eval_sub _ _ _)
  rw [← hQ] at hdvd
  push_cast at hdvd
  exact (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast (Nat.factorial_pos s).ne') hdvd)

end GelfondSarnak.PisotNumeration
