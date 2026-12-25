import GelfondSarnak.ArithmeticTools.Statements
import GelfondSarnak.GRH.MangoldtProgressions
import GelfondSarnak.GRH.PolynomialHigherMinorArcs
import GelfondSarnak.Unconditional.GRHProved

/-!
# `master:A`

Paper: `master:A` (`sections/framework.tex`), "Arithmetic transfer and rational modes".

* (i) `masterAPartOneExplicitStatement_holds`, `masterAPartOneStatement_holds`. The correlation
  hypothesis `eq:main-type-II` (`MainTypeIICorrelation`) gives the norm form
  `Arithmetic.TypeIIEstimate` (Lemma `a:l2-bilinear`: `Arithmetic.productCutoff_correlation`,
  `Arithmetic.bilinear_l2_normalization`); then the common weight transfer
  (`Arithmetic.common_weight_transfer`, `…_progressions`, `unit_weight_transfer(_progression)`)
  applies with the constant `max C 1`. The unit weight keeps the constant `C` itself.
* (ii) `GRH.progressionEstimate_of_GRH` with the proved Dirichlet GRH
  `Unconditional.grhDirichlet`.
* (iii) `GRH.grh_polynomialTwistEstimate_all_degrees` with `Unconditional.grhDirichlet`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open scoped BigOperators ComplexConjugate
open GelfondSarnak.Arithmetic

/-- The Type-I hypothesis is monotone in its constant (`E ≥ 0`, `X ≥ 0`). -/
theorem typeIEstimate_mono {X U E C C' : ℝ} {f : ℕ → ℂ} (hX : 0 ≤ X) (hE : 0 ≤ E)
    (hCC' : C ≤ C') (h : TypeIEstimate X U E C f) : TypeIEstimate X U E C' f := by
  intro interval m hm hmU
  refine (h interval m hm hmU).trans ?_
  have : 0 ≤ (X / (m : ℝ)) * E := by positivity
  nlinarith

/-- The correlation hypothesis `eq:main-type-II` is monotone in its constant. -/
theorem mainTypeIICorrelation_mono {X U E C C' : ℝ} {f : ℕ → ℂ}
    (hCC' : C ≤ C') (h : MainTypeIICorrelation X U E C f) :
    MainTypeIICorrelation X U E C' f := by
  intro interval M Y hM hY hlow hhigh
  refine (h interval M Y hM hY hlow hhigh).trans ?_
  have : 0 ≤ (M : ℝ) ^ 2 * (Y : ℝ) * E ^ 2 := by positivity
  nlinarith

/-- A Type-I hypothesis forces `C ≥ 0` (test it on the empty interval with `m = 1`). -/
theorem typeIEstimate_const_nonneg {X U E C : ℝ} {f : ℕ → ℂ} (hX : 0 < X) (hE : 0 < E)
    (hU : 1 ≤ U) (h : TypeIEstimate X U E C f) : 0 ≤ C := by
  have hUsq : (1 : ℝ) ≤ U ^ 2 := one_le_pow₀ hU
  have h1 := h (SummationInterval.empty X) 1 le_rfl (by simpa using hUsq)
  have h0 : 0 ≤ C * (X / ((1 : ℕ) : ℝ)) * E := (norm_nonneg _).trans h1
  simp only [Nat.cast_one, div_one] at h0
  by_contra hC'
  have hC : C < 0 := lt_of_not_ge hC'
  have : C * X * E < 0 := by
    have := mul_neg_of_neg_of_pos hC hX
    exact mul_neg_of_neg_of_pos this hE
  linarith

/-- Paper: Lemma `a:l2-bilinear` applied to `eq:main-type-II`. The correlation form of the
Type-II hypothesis gives its norm form `Arithmetic.TypeIIEstimate` with the same constant. -/
theorem typeIIEstimate_of_mainTypeIICorrelation {X U E C : ℝ} {f : ℕ → ℂ}
    (hC : 0 ≤ C) (hE : 0 ≤ E) (h : MainTypeIICorrelation X U E C f) :
    TypeIIEstimate X U E C f := by
  classical
  intro interval M Y _hM _hY hMU hYU hlow hhigh a b ha
  have hcorr := h interval M Y hMU hYU hlow hhigh
  have hbudget :
      (∑ first ∈ Finset.Ico M (2 * M), ∑ second ∈ Finset.Ico M (2 * M),
        ‖rowCorrelation (Finset.Ico Y (2 * Y))
          (productCutoffKernel f (interval.indices : Set ℕ)) first second‖) ≤
        C * (M : ℝ) ^ 2 * (Y : ℝ) * E ^ 2 := by
    refine le_of_eq_of_le ?_ hcorr
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    rw [productCutoff_correlation]
    congr 2
    ext n
    simp only [Finset.mem_filter, Finset.mem_coe]
  have key := bilinear_l2_normalization (Finset.Ico M (2 * M)) (Finset.Ico Y (2 * Y))
    (productCutoffKernel f (interval.indices : Set ℕ)) a b C M Y E hC (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hE ha hbudget
  refine le_of_eq_of_le ?_ key
  unfold typeIISum
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  simp only [productCutoffKernel, Finset.mem_coe]

/-- Paper: `master:A` (i) (`sections/framework.tex`), with the explicit constant
`K = 204800 · max C 1` for the four nonunit weights and the constant `C` itself for `h = 1`.
The progression part needs the linear-phase uniformity of both hypotheses, "with the same
constants" (`Arithmetic.common_weight_transfer_progressions`). -/
theorem masterAPartOneExplicitStatement_holds : MasterAPartOneExplicitStatement := by
  intro C X U E f hX hU hUX hE hE1 hf
  have hXpos : 0 < X := by linarith
  have hEpos : 0 < E := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hE
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  have hCmax : C ≤ max C 1 := le_max_left _ _
  refine ⟨?_, ?_⟩
  · intro typeI typeII
    have typeI' := typeIEstimate_mono hXpos.le hEpos.le hCmax typeI
    have typeII' := typeIIEstimate_of_mainTypeIICorrelation (by linarith) hEpos.le
      (mainTypeIICorrelation_mono hCmax typeII)
    have htransfer := common_weight_transfer hX hU hUX hE hE1 hC1 hf typeI' typeII'
    refine ⟨unit_weight_transfer (by linarith) hU typeI, ?_⟩
    intro weight hweight interval
    exact htransfer.2 weight hweight interval
  · intro typeI typeII d hd a interval
    have : NeZero d := ⟨by omega⟩
    have hC0 : 0 ≤ C := typeIEstimate_const_nonneg hXpos hEpos hU (typeI 0)
    have typeI' : ∀ θ : ℝ, TypeIEstimate X U E (max C 1) (fun n => f n * e (θ * (n : ℝ))) :=
      fun θ => typeIEstimate_mono hXpos.le hEpos.le hCmax (typeI θ)
    have typeII' : ∀ θ : ℝ, TypeIIEstimate X U E (max C 1) (fun n => f n * e (θ * (n : ℝ))) :=
      fun θ => typeIIEstimate_of_mainTypeIICorrelation (by linarith) hEpos.le
        (mainTypeIICorrelation_mono hCmax (typeII θ))
    have htransfer := common_weight_transfer_progressions hX hU hUX hE hE1 hC1 hf typeI' typeII'
      interval d a
    refine ⟨unit_weight_transfer_progression (by linarith) hU hEpos.le hC0 typeI interval d a, ?_⟩
    intro weight hweight
    exact htransfer.2 weight hweight

/-- Paper: `master:A` (i) (`sections/framework.tex`): for every `C` the constant
`K = 204800 · max C 1` works. -/
theorem masterAPartOneStatement_holds : MasterAPartOneStatement := by
  intro C
  refine ⟨204800 * max C 1, by positivity, ?_⟩
  intro X U E f hX hU hUX hE hE1 hf
  exact masterAPartOneExplicitStatement_holds C X U E f hX hU hUX hE hE1 hf

/-- Paper: `master:A` (`sections/framework.tex`), all three interfaces: (i)
`masterAPartOneStatement_holds`; (ii) `eq:main-grh` from Dirichlet GRH
(`GRH.progressionEstimate_of_GRH`, `Unconditional.grhDirichlet`); (iii)
`eq:main-polynomial-twist` in every degree (`GRH.grh_polynomialTwistEstimate_all_degrees`). -/
theorem masterAStatement_holds : MasterAStatement :=
  ⟨masterAPartOneStatement_holds,
    GRH.progressionEstimate_of_GRH Unconditional.grhDirichlet,
    fun k => GRH.grh_polynomialTwistEstimate_all_degrees Unconditional.grhDirichlet k⟩

end GelfondSarnak.ArithmeticTools
