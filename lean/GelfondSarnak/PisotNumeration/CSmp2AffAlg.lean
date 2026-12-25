import GelfondSarnak.PisotNumeration.CSampMove

/-!
# The expansion behind the affine test

Paper, proof of Proposition `c:arithmetic-sampling`, paragraph "The affine and slope tests
for this same measure": "Expand `B_0P(x+j) = ∑_l A_{jl}x^l` with integral coefficients …
The other terms, up to fixed integer factors, are `w_{b'} D_*^{k−1} α m_i^l y^r u^k z^{l−r−k} t^k`
(`1 ≤ k ≤ l − r`, `0 ≤ r < l ≤ s`). The term `r = s − 1` is exactly `w_{b'} v_i t`."

Here `B_p P(x) = ∑_{l ≤ s} a_l x^l` with integers `a_l` (`csmp2PolyR`), `E = L_0 N_β^{M_0}`,
`D = B_p E`, and the polynomial argument is `m(y+z) + j`. The step is `h = D u t`.

* `csmp2_add_pow_ext`: `(x + y)^n = ∑_{k ≤ s} C(n,k) x^k y^{n−k}` for `n ≤ s`;
* `csmp2_expand`: `P(m(y+z+Dut)+j) − P(m(y+z)+j) = E ∑_{l,k,e,ρ ≤ s} n_{lkeρ} m^{e+k+1}
  y^ρ u^{k+1}` with integers `n_{lkeρ} = a_l C(l,k+1) C(l−k−1,e) C(e,ρ) j^{l−k−1−e} B_p^k E^k
  z^{e−ρ} t^{k+1}` (`csmp2Coef`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- The real polynomial `P(x) = B_p^{-1} ∑_{l ≤ s} a_l x^l`. -/
def csmp2PolyR (s : ℕ) (a : ℕ → ℤ) (Bp : ℕ) (x : ℝ) : ℝ :=
  (∑ l ∈ range (s + 1), (a l : ℝ) * x ^ l) / Bp

/-- The integral coefficient `n_{lkeρ}` of the expansion. -/
def csmp2Coef (a : ℕ → ℤ) (Bp E : ℕ) (j z t : ℤ) (l k e ρ : ℕ) : ℤ :=
  a l * ((l.choose (k + 1) * (l - (k + 1)).choose e * e.choose ρ : ℕ) : ℤ) *
    j ^ (l - (k + 1) - e) * ((Bp : ℤ) ^ k * (E : ℤ) ^ k) * z ^ (e - ρ) * t ^ (k + 1)

/-- The binomial theorem with the summation range extended to `[0, s]`. -/
theorem csmp2_add_pow_ext (x y : ℝ) {n s : ℕ} (hn : n ≤ s) :
    (x + y) ^ n = ∑ k ∈ range (s + 1), (n.choose k : ℝ) * x ^ k * y ^ (n - k) := by
  rw [add_pow]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n + 1 ≤ s + 1)) ?_).trans ?_
  · intro k hk hk'
    simp only [mem_range] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- `(X + H)^l − X^l = ∑_{k < s} C(l, k+1) X^{l−k−1} H^{k+1}` for `l ≤ s`. -/
theorem csmp2_pow_sub_pow (X H : ℝ) {l s : ℕ} (hl : l ≤ s) :
    (X + H) ^ l - X ^ l =
      ∑ k ∈ range s, (l.choose (k + 1) : ℝ) * X ^ (l - (k + 1)) * H ^ (k + 1) := by
  rw [add_comm X H, csmp2_add_pow_ext H X hl, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Paper: c:arithmetic-sampling (the affine test, expansion). -/
theorem csmp2_expand (s : ℕ) (a : ℕ → ℤ) {Bp : ℕ} (hBp : Bp ≠ 0) (E : ℕ) (m j y z u t : ℤ) :
    csmp2PolyR s a Bp ((m : ℝ) * ((y : ℝ) + z + ((Bp * E : ℕ) : ℝ) * u * t) + j) -
        csmp2PolyR s a Bp ((m : ℝ) * ((y : ℝ) + z) + j) =
      (E : ℝ) * ∑ l ∈ range (s + 1), ∑ k ∈ range s, ∑ e ∈ range (s + 1), ∑ ρ ∈ range (s + 1),
        (csmp2Coef a Bp E j z t l k e ρ : ℝ) * ((m : ℝ) ^ (e + k + 1) * (y : ℝ) ^ ρ *
          (u : ℝ) ^ (k + 1)) := by
  have hB : (Bp : ℝ) ≠ 0 := by exact_mod_cast hBp
  unfold csmp2PolyR
  rw [← sub_div, ← Finset.sum_sub_distrib, div_eq_iff hB, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hls : l ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have hsplit : (m : ℝ) * ((y : ℝ) + z + ((Bp * E : ℕ) : ℝ) * u * t) + j =
      ((m : ℝ) * ((y : ℝ) + z) + j) + (m : ℝ) * ((Bp * E : ℕ) : ℝ) * u * t := by ring
  rw [hsplit, ← mul_sub, csmp2_pow_sub_pow _ _ hls, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hks : k < s := mem_range.mp hk
  rw [csmp2_add_pow_ext ((m : ℝ) * ((y : ℝ) + z)) (j : ℝ) (n := l - (k + 1)) (s := s)
    (by omega)]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  have hes : e ≤ s := Nat.lt_succ_iff.mp (mem_range.mp he)
  rw [mul_pow, csmp2_add_pow_ext (y : ℝ) (z : ℝ) hes]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  unfold csmp2Coef
  push_cast
  have hpw : (m : ℝ) ^ (e + k + 1) = (m : ℝ) ^ e * (m : ℝ) ^ (k + 1) := by
    rw [← pow_add]; ring_nf
  rw [hpw]
  field_simp
  ring

end GelfondSarnak.PisotNumeration
