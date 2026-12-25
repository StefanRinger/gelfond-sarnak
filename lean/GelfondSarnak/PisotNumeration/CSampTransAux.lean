import GelfondSarnak.PisotNumeration.CSampMove
import GelfondSarnak.PisotNumeration.CSampReserved
import GelfondSarnak.PisotNumeration.CUpStatement
import GelfondSarnak.Transfer.WeightedTranslation

/-!
# Auxiliary facts for the weighted translation

* `CSampRowIndep`: the inequality `c:row-independence` at one point `y` for the monomial rows;
* `csamp_rowIndep_sum`: the same nonresonance on constrained ⊕ reserved rows;
* conversions between uniform finite laws on `Fin M`, `intervalMean 1 M` and `cupMean M`;
* `csampLocalMean`: the weighted local mean `𝔼_{u∈[U]} 𝒲(y,u) 𝔼_{x∈[N2], t∈[T]} F(y+x+Dut)`;
* `csamp_card_rows_le`: at most `g r (s+1)^2` rows.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer

variable {g r s : ℕ} {lset : Finset ℕ}

/-- Paper: c:row-independence, the inner inequality at one point `y`: every nonzero integral
array `f` on all rows of the family with `max |f_R| ≤ N^{K²}` has
`‖∑_R f_R R(y)‖ ≥ N^{−K⁴}`. -/
def CSampRowIndep (g r s : ℕ) (lset : Finset ℕ) (α : Fin r → ℝ) (mm : Fin g → ℤ) (N : ℝ)
    (K : ℕ) (y : ℝ) : Prop :=
  RowNonresonance (fun R : CSampRowIdx g r s lset => csampRowValue α mm R y)
    (N ^ ((K : ℝ) ^ 2)) (N ^ (-((K : ℝ) ^ 4)))

/-- The constrained ⊕ reserved form of a nonresonance statement on all rows. -/
theorem csamp_rowIndep_sum (value : CSampRowIdx g r s lset → ℝ) {F gap : ℝ}
    (h : RowNonresonance value F gap) :
    RowNonresonance (Sum.elim (fun R : CSampConstr g r s lset => value R.1)
      (fun R : CSampResv g r s lset => value R.1)) F gap := by
  classical
  let e : CSampConstr g r s lset ⊕ CSampResv g r s lset ≃ CSampRowIdx g r s lset :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun R => CSampReservedRow R))
  intro f hf hb
  have he : ∀ x, value (e x) = Sum.elim (fun R : CSampConstr g r s lset => value R.1)
      (fun R : CSampResv g r s lset => value R.1) x := by
    rintro (x | x) <;> rfl
  have hf' : (fun R => f (e.symm R)) ≠ 0 := by
    intro h0
    apply hf
    funext x
    have := congrFun h0 (e x)
    simpa using this
  have := h (fun R => f (e.symm R)) hf' (fun R => hb _)
  have hsum : ∑ R, ((f (e.symm R) : ℤ) : ℝ) * value R =
      ∑ x, (f x : ℝ) * Sum.elim (fun R : CSampConstr g r s lset => value R.1)
        (fun R : CSampResv g r s lset => value R.1) x := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.symm_apply_apply, he]
  rw [hsum] at this
  exact this

/-- There are at most `g r (s+1)^2` monomial rows. -/
theorem csamp_card_rows_le : Fintype.card (CSampRowIdx g r s lset) ≤ g * r * (s + 1) ^ 2 := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  apply le_of_eq; ring

theorem csamp_card_constr_le (hg : g ≤ 2) :
    Fintype.card (CSampConstr g r s lset) ≤ 2 * r * (s + 1) ^ 2 := by
  refine (Fintype.card_subtype_le _).trans (csamp_card_rows_le.trans ?_)
  gcongr

/-! ### Means -/

theorem csamp_sum_fin_succ (M : ℕ) {β : Type} [AddCommMonoid β] (f : ℤ → β) :
    ∑ u : Fin M, f ((u : ℕ) + 1 : ℤ) = ∑ n ∈ Finset.Icc 1 M, f (n : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun u => f ((u : ℕ) + 1 : ℤ)) M]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun n _ => ?_
  congr 1; push_cast; ring

/-- The uniform law on `Fin M`, shifted by one, is the mean over `[M] = {1, …, M}`. -/
theorem csamp_uniform_complex_cupMean (M : ℕ) [Nonempty (Fin M)] (f : ℤ → ℂ) :
    (FiniteLaw.uniform (Fin M)).complex (fun u => f ((u : ℕ) + 1 : ℤ)) = cupMean M f := by
  rw [FiniteLaw.uniform_complex, Fintype.card_fin, cupMean, csamp_sum_fin_succ]

theorem csamp_uniform_real_cupRealMean (M : ℕ) [Nonempty (Fin M)] (f : ℤ → ℝ) :
    (FiniteLaw.uniform (Fin M)).real (fun u => f ((u : ℕ) + 1 : ℤ)) = cupRealMean M f := by
  rw [FiniteLaw.uniform_real, Fintype.card_fin, cupRealMean, csamp_sum_fin_succ]

theorem csamp_intervalMean_one (M : ℕ) (f : ℤ → ℂ) : intervalMean 1 M f = cupMean M f := by
  unfold intervalMean intervalSum cupMean
  congr 1
  rw [← csamp_sum_fin_succ M f, Fin.sum_univ_eq_sum_range (fun u => f ((u : ℕ) + 1 : ℤ)) M]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1; ring

theorem csamp_cupMean_ofReal (M : ℕ) (f : ℤ → ℝ) :
    cupMean M (fun u => (f u : ℂ)) = ((cupRealMean M f : ℝ) : ℂ) := by
  unfold cupMean cupRealMean
  push_cast
  rfl

/-- Paper: c:weighted-translation. The weighted local mean
`𝔼_{u∈[U]} 𝒲(y,u) 𝔼_{x∈[N2]} 𝔼_{t∈[T]} F(y + x + D u t)`. -/
def csampLocalMean (U N2 T D : ℕ) (Wt : ℤ → ℝ) (F : ℤ → ℂ) (y : ℤ) : ℂ :=
  cupMean U fun u => (Wt u : ℂ) *
    cupMean N2 fun x => cupMean T fun t => F (y + x + (D : ℤ) * u * t)

end GelfondSarnak.PisotNumeration
