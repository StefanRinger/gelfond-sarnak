import GelfondSarnak.Automata.ProductOutputLaws

/-!
# Exponential concentration for actual product word laws

The finite product distribution is the actual product of the output
laws. The estimates do not assume a variance, concentration theorem, or
normality conclusion. The selection of sufficiently many positions in the
original arithmetic input is done in the modules that use these estimates.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.OutputLaw

noncomputable section
open Classical
open scoped BigOperators

variable {A J : Type*} [Fintype A] [Fintype J]

/-- The centered letter count on an actual selected set of positions. -/
def centeredLetterCount (laws : J → OutputLaw A) (positions : Finset J)
    (letter : A) (word : J → A) : ℝ :=
  ∑ j ∈ positions, ((if word j = letter then 1 else 0) - (laws j).mass letter)

/-- Paper: b:automatic-normality. Exponential moments of the
actual centered selected letter count have a bound depending only on
the number of selected positions, regardless of the other marginals. -/
theorem centeredLetterCount_exp_moment (laws : J → OutputLaw A)
    (positions : Finset J) (letter : A) (t : ℝ) (ht : |t| ≤ 1) :
    (product laws).realExpectation (fun word =>
      Real.exp (t * centeredLetterCount laws positions letter word)) ≤
        Real.exp ((positions.card : ℝ) * t ^ 2) := by
  let f : J → A → ℝ := fun j a =>
    if j ∈ positions then t * ((if a = letter then 1 else 0) - (laws j).mass letter) else 0
  have hsum (word : J → A) :
      t * centeredLetterCount laws positions letter word = ∑ j, f j (word j) := by
    simp only [centeredLetterCount, Finset.mul_sum, f]
    simp
  simp_rw [hsum]
  rw [product_realExpectation_exp_sum]
  have hbound (j : J) :
      (laws j).realExpectation (fun a => Real.exp (f j a)) ≤
        Real.exp (if j ∈ positions then t ^ 2 else 0) := by
    by_cases hj : j ∈ positions
    · simp only [f, if_pos hj]
      exact realExpectation_exp_centered_le (laws j) _
        (centered_indicator_abs_le_one (laws j) letter)
        (centered_indicator_mean (laws j) letter) t ht
    · simp only [f, if_neg hj, Real.exp_zero, realExpectation, mul_one, total_mass]
      exact le_rfl
  calc
    _ ≤ ∏ j : J, Real.exp (if j ∈ positions then t ^ 2 else 0) :=
      Finset.prod_le_prod₀
        (fun j _ => Finset.sum_nonneg (fun a _ =>
          mul_nonneg ((laws j).nonnegative a) (Real.exp_pos _).le))
        (fun j _ => hbound j)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp

/-- Paper: b:automatic-normality. The actual upper-tail event
for a selected letter count has exponential small probability. This
holds for every family of original one-letter laws. -/
theorem centeredLetterCount_upper_tail (laws : J → OutputLaw A)
    (positions : Finset J) (letter : A) (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1) :
    (product laws).eventProbability
      (Finset.univ.filter fun word => epsilon * (positions.card : ℝ) ≤
        centeredLetterCount laws positions letter word) ≤
          Real.exp (-(epsilon ^ 2 * (positions.card : ℝ)) / 4) := by
  let t : ℝ := epsilon / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htabsolute : |t| ≤ 1 := by rw [abs_of_pos ht]; dsimp [t]; linarith
  have hmarkov := eventProbability_le_exp_moment (product laws)
    (fun word => t * centeredLetterCount laws positions letter word)
    (Finset.univ.filter fun word => epsilon * (positions.card : ℝ) ≤
      centeredLetterCount laws positions letter word)
    (t * (epsilon * (positions.card : ℝ)))
    (fun word hword => mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hword).2 ht.le)
  calc
    _ ≤ Real.exp (-(t * (epsilon * (positions.card : ℝ)))) *
        (product laws).realExpectation (fun word =>
          Real.exp (t * centeredLetterCount laws positions letter word)) := hmarkov
    _ ≤ Real.exp (-(t * (epsilon * (positions.card : ℝ)))) *
        Real.exp ((positions.card : ℝ) * t ^ 2) :=
      mul_le_mul_of_nonneg_left (centeredLetterCount_exp_moment laws positions letter t htabsolute)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring

/-- Paper: b:automatic-normality. The actual lower-tail event
has the same exponential bound, using the negative exponential moment
of the same product law. -/
theorem centeredLetterCount_lower_tail (laws : J → OutputLaw A)
    (positions : Finset J) (letter : A) (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1) :
    (product laws).eventProbability
      (Finset.univ.filter fun word => centeredLetterCount laws positions letter word ≤
        -(epsilon * (positions.card : ℝ))) ≤
          Real.exp (-(epsilon ^ 2 * (positions.card : ℝ)) / 4) := by
  let t : ℝ := -(epsilon / 2)
  have ht : t < 0 := by dsimp [t]; linarith
  have htabsolute : |t| ≤ 1 := by rw [abs_of_neg ht]; dsimp [t]; linarith
  have hmarkov := eventProbability_le_exp_moment (product laws)
    (fun word => t * centeredLetterCount laws positions letter word)
    (Finset.univ.filter fun word => centeredLetterCount laws positions letter word ≤
      -(epsilon * (positions.card : ℝ)))
    (t * (-(epsilon * (positions.card : ℝ))))
    (fun word hword => mul_le_mul_of_nonpos_left (Finset.mem_filter.mp hword).2 ht.le)
  calc
    _ ≤ Real.exp (-(t * (-(epsilon * (positions.card : ℝ))))) *
        (product laws).realExpectation (fun word =>
          Real.exp (t * centeredLetterCount laws positions letter word)) := hmarkov
    _ ≤ Real.exp (-(t * (-(epsilon * (positions.card : ℝ))))) *
        Real.exp ((positions.card : ℝ) * t ^ 2) :=
      mul_le_mul_of_nonneg_left (centeredLetterCount_exp_moment laws positions letter t htabsolute)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring

end
end GelfondSarnak.Automata.OutputLaw
