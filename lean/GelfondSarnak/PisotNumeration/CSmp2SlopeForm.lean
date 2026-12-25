import GelfondSarnak.PisotNumeration.CSmp2SlopeMass

/-!
# The slope forms are reserved arrays

Paper, proof of Proposition `c:arithmetic-sampling`: "Each slope test is `u ∑_i a_iR_i^*(y)`
for a nonzero integral array … The extra factor is `sB_0A_0` in Type II and `sB_0A_0m_1^s` in
Type I."

For velocities `v_i = λ_i F m_i^s y^{s−1} u α` (rows of the weight with multipliers `m_i`;
Type II: `λ_i = 1`, Type I: the weight has multiplier one and `λ = m_1^s`) and an integral row
array `n_i`, `∑_i n_i · v_i = u ∑_R a_R R(y)` over the reserved rows, with
`a_R = F λ_{i(R)} n_{i(R), c(R)}` (`csmp2_form_eq`). The array is nonzero when `n` is, `F` and
the `λ_i` being nonzero (`csmp2_arr_ne_zero`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

variable {g r s : ℕ} {lset : Finset ℕ}

/-- The reserved row `(i, c, s, s − 1)`. -/
def csmp2ResIdx (hs : 1 ≤ s) (hsl : s ∈ lset) (i : Fin g) (c : Fin r) : CSampResv g r s lset :=
  ⟨⟨(i, c, ⟨s, by omega⟩, ⟨s - 1, by omega⟩), hsl, by simp; omega⟩,
    ⟨rfl, by simp [CSampRowIdx.deg]; omega⟩⟩

theorem csmp2_resIdx_eq (hs : 1 ≤ s) (hsl : s ∈ lset) (R : CSampResv g r s lset) :
    csmp2ResIdx hs hsl R.1.grp R.1.coord = R := by
  obtain ⟨⟨⟨i, c, l, ρ⟩, h1, h2⟩, h3, h4⟩ := R
  simp only [CSampRowIdx.pw, CSampRowIdx.deg] at h3 h4
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
  · exact Fin.ext h3.symm
  · exact Fin.ext (by simp only [csmp2ResIdx]; omega)

/-- The reserved rows are the pairs `(i, c)`. -/
def csmp2ResEquiv (hs : 1 ≤ s) (hsl : s ∈ lset) : CSampResv g r s lset ≃ Fin g × Fin r where
  toFun R := (R.1.grp, R.1.coord)
  invFun p := csmp2ResIdx hs hsl p.1 p.2
  left_inv R := csmp2_resIdx_eq hs hsl R
  right_inv _ := rfl

/-- The reserved array of a row array. -/
def csmp2Arr (F : ℤ) (lam : Fin g → ℤ) (n : Fin g → Fin r → ℤ) (R : CSampResv g r s lset) : ℤ :=
  F * lam R.1.grp * n R.1.grp R.1.coord

/-- Paper: c:arithmetic-sampling. The slope forms are `u` times reserved arrays. -/
theorem csmp2_form_eq (hs : 1 ≤ s) (hsl : s ∈ lset) (α : Fin r → ℝ) (mm : Fin g → ℤ)
    (F : ℤ) (lam : Fin g → ℤ) (y : ℝ) (u : ℤ) (vel : Fin g → Fin r → ℝ)
    (hvel : ∀ i c, vel i c = (F : ℝ) * lam i * (mm i : ℝ) ^ s * y ^ (s - 1) * u * α c)
    (n : Fin g → Fin r → ℤ) :
    ∑ i, cupRow (n i) (vel i) =
      (u : ℝ) * csmp2ResVal α mm (csmp2Arr (s := s) (lset := lset) F lam n) y := by
  unfold csmp2ResVal csmp2Arr
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (csmp2ResEquiv (g := g) (r := r) hs hsl).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cupRow
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [csmp2ResEquiv, Equiv.coe_fn_symm_mk, csmp2ResIdx, csampRowValue, CSampRowIdx.grp,
    CSampRowIdx.coord, CSampRowIdx.pw, CSampRowIdx.deg, hvel]
  push_cast
  ring

theorem csmp2_arr_ne_zero (hs : 1 ≤ s) (hsl : s ∈ lset) {F : ℤ} (hF : F ≠ 0) {lam : Fin g → ℤ}
    (hlam : ∀ i, lam i ≠ 0) {n : Fin g → Fin r → ℤ} (hn : n ≠ 0) :
    csmp2Arr (s := s) (lset := lset) F lam n ≠ 0 := by
  intro h0
  apply hn
  funext i c
  have := congrFun h0 (csmp2ResIdx hs hsl i c)
  simp only [csmp2Arr, csmp2ResIdx, CSampRowIdx.grp, CSampRowIdx.coord, Pi.zero_apply,
    mul_eq_zero] at this
  rcases this with (h | h) | h
  · exact absurd h hF
  · exact absurd h (hlam i)
  · exact h

end GelfondSarnak.PisotNumeration
