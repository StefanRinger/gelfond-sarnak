import GelfondSarnak.Targets.Main
import GelfondSarnak.Targets.Global
import GelfondSarnak.Targets.FiniteFourier
import GelfondSarnak.Targets.PowerSaving
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From the global estimate to joint word counts

The main word theorem is deduced from the global theorem (Theorem B) by finite Fourier
inversion and the omission of a finite initial interval.
-/

set_option autoImplicit false

open scoped BigOperators
open Filter

namespace GelfondSarnak
namespace Targets

noncomputable section

/-- Paper: def:inputs, omission of an initial interval.
Every admissible fixed input has nonnegative integer floors eventually. -/
theorem AdmissibleInput.eventually_nonnegative (input : AdmissibleInput) :
    ∃ start : ℕ, ∀ n : ℕ, start ≤ n → nonnegativeArgument input.eval n := by
  cases input with
  | polynomial p hdegree hleading =>
    have hp : Tendsto (fun x : ℝ => p.eval x) atTop atTop :=
      p.tendsto_atTop_of_leadingCoeff_nonneg
        (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)) hleading.le
    have hnat : Tendsto (fun n : ℕ => p.eval (n : ℝ)) atTop atTop :=
      hp.comp tendsto_natCast_atTop_atTop
    obtain ⟨start, hstart⟩ := eventually_atTop.mp (hnat.eventually (eventually_ge_atTop (0 : ℝ)))
    refine ⟨start, fun n hn => ?_⟩
    exact Int.floor_nonneg.mpr (hstart n hn)
  | power scale exponent hscale hexponent hnoninteger =>
    refine ⟨0, fun n _ => ?_⟩
    exact Int.floor_nonneg.mpr (mul_nonneg hscale.le (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- A fixed finite set of strictly positive reals has a common positive lower
bound. Empty sets are included, which is convenient for character modes. -/
theorem exists_positive_lower_bound {α : Type*} (indices : Finset α) (value : α → ℝ)
    (positive : ∀ a ∈ indices, 0 < value a) :
    ∃ lower : ℝ, 0 < lower ∧ ∀ a ∈ indices, lower ≤ value a := by
  classical
  induction indices using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a indices ha ih =>
    obtain ⟨lower, hlower, hbound⟩ := ih (fun b hb => positive b (Finset.mem_insert_of_mem hb))
    refine ⟨min lower (value a), lt_min hlower (positive a (Finset.mem_insert_self _ _)), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hbound b hb)

/-- Each component is bounded above by the global maximum defect. -/
theorem globalDefect_ge_component (data : GlobalData) (frequency : GlobalFrequency data)
    (i : Fin data.bases.count) (j : Fin (data.positionCount i)) :
    circleNorm (((data.bases.base i : ℝ) - 1) * frequency i j) ≤ globalDefect data frequency := by
  unfold globalDefect
  apply le_csSup (Set.finite_range _).bddAbove
  exact ⟨⟨i, j⟩, rfl⟩

/-- One word position in one base. -/
abbrev MainLabel (data : MainData) := Fin data.bases.count × Fin data.wordLength

instance mainModulusNeZero (data : MainData) (i : Fin data.bases.count) :
    NeZero (data.modulus i) := ⟨by have := data.modulus_ge_two i; omega⟩

/-- The residue-ring family indexed by base-position labels. -/
abbrev mainModulus (data : MainData) (label : MainLabel data) : ℕ := data.modulus label.1

instance mainLabelModulusNeZero (data : MainData) (label : MainLabel data) :
    NeZero (mainModulus data label) := mainModulusNeZero data label.1

/-- The frequency space for a prescribed joint word. -/
abbrev MainFrequency (data : MainData) := ResidueTuple (mainModulus data)

/-- The fixed global configuration associated to a joint word length. -/
def mainGlobalData (data : MainData) : GlobalData where
  bases := data.bases
  positionCount := fun _ => data.wordLength
  positionCount_pos := fun _ => data.wordLength_pos
  twistDegree := 1
  twistDegree_pos := le_refl _

/-- Consecutive word positions as an injective list in each base. -/
def mainPositions (data : MainData) : GlobalPosition (mainGlobalData data) :=
  fun _ j => j.val

/-- Rational representatives of the finite Fourier frequencies. -/
def mainGlobalFrequency (data : MainData) (frequency : MainFrequency data) :
    GlobalFrequency (mainGlobalData data) :=
  fun i j => ((frequency (i, j)).val : ℝ) / (data.modulus i : ℝ)

/-- Every nonzero word frequency has positive global defect. This uses exactly
the coprimality hypotheses of the main theorem, with no hypothesis between bases. -/
theorem mainGlobalDefect_pos (data : MainData) (frequency : MainFrequency data)
    (frequency_nonzero : frequency ≠ 0) :
    0 < globalDefect (mainGlobalData data) (mainGlobalFrequency data frequency) := by
  classical
  have hcomponent : ∃ label : MainLabel data, frequency label ≠ 0 := by
    by_contra hnone
    apply frequency_nonzero
    funext label
    exact not_not.mp (not_exists.mp hnone label)
  obtain ⟨⟨i, j⟩, hij⟩ := hcomponent
  have hpositive := circleNorm_coprime_frequency_pos (data.bases.base_ge_two i)
    (data.modulus_coprime i) (frequency (i, j)) hij
  exact hpositive.trans_le (globalDefect_ge_component (mainGlobalData data)
    (mainGlobalFrequency data frequency) i j)

/-- A simultaneous positive defect gap for the finitely many nonzero word modes. -/
theorem mainGlobalDefect_gap (data : MainData) :
    ∃ lower : ℝ, 0 < lower ∧ ∀ frequency : MainFrequency data, frequency ≠ 0 →
      lower ≤ globalDefect (mainGlobalData data) (mainGlobalFrequency data frequency) := by
  classical
  obtain ⟨lower, hpositive, hbound⟩ := exists_positive_lower_bound
    ((Finset.univ : Finset (MainFrequency data)).erase 0)
    (fun frequency => globalDefect (mainGlobalData data) (mainGlobalFrequency data frequency))
    (fun frequency hfrequency => mainGlobalDefect_pos data frequency
      (Finset.ne_of_mem_erase hfrequency))
  exact ⟨lower, hpositive, fun frequency hfrequency =>
    hbound frequency (Finset.mem_erase.mpr ⟨hfrequency, Finset.mem_univ _⟩)⟩

/-- The residue tuple at a starting index; negative arguments are handled by
`mainWeight`, so this total function is never used without the proper cutoff. -/
def mainSample (data : MainData) (n : ℕ) : MainFrequency data :=
  fun label => (floorDigitSum (data.bases.base label.1) data.input.eval
    (n + label.2.val) : ZMod (data.modulus label.1))

/-- A residue word, viewed as an uncurried tuple. -/
def mainWordTuple (data : MainData) (word : ResidueWord data) : MainFrequency data :=
  fun label => word label.1 label.2

/-- The common nonnegativity test for all positions of a word. -/
def mainNonnegative (data : MainData) (n : ℕ) : Prop :=
  ∀ j : Fin data.wordLength, nonnegativeArgument data.input.eval (n + j.val)

/-- The exact zero extension needed in the Fourier count. -/
def mainWeight (data : MainData) (weight : ArithmeticWeight) (n : ℕ) : ℂ := by
  classical
  exact if mainNonnegative data n then (weight.value n : ℂ) else 0

/-- The two sampling weights in the main theorem. -/
def mainSamplingWeight (primeStarts : Bool) : ArithmeticWeight :=
  if primeStarts then .prime else .unit

/-- The full positive summation interval as a modulus-one progression. -/
def fullProgressionCut (N : ℕ) : ProgressionCut where
  lower := 1
  upper := N
  residue := 0
  modulus := 1
  modulus_pos := le_refl _

@[simp] theorem fullProgressionCut_indices (N : ℕ) :
    (fullProgressionCut N).indices N = Finset.Icc 1 N := by
  classical
  change (Finset.Icc 1 N).filter (fun n : ℕ =>
    1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ) ∧ Int.ModEq 1 (n : ℤ) 0) = Finset.Icc 1 N
  apply Finset.filter_eq_self.mpr
  intro n hn
  exact ⟨by exact_mod_cast (Finset.mem_Icc.mp hn).1,
    by exact_mod_cast (Finset.mem_Icc.mp hn).2, by simp [Int.ModEq]⟩

/-- The product density agrees with the exact main term in theorem master:B. -/
theorem mainTupleDensity (data : MainData) :
    tupleDensity (mainModulus data) = (jointWordDensity data : ℂ) := by
  simp only [tupleDensity, mainModulus, jointWordDensity, MainLabel,
    Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    inv_pow]

/-- Equality of residue tuples is exactly the joint family of residue tests. -/
theorem mainSample_eq_word_iff (data : MainData) (word : ResidueWord data) (n : ℕ) :
    mainSample data n = mainWordTuple data word ↔
      ∀ (i : Fin data.bases.count) (j : Fin data.wordLength),
        (floorDigitSum (data.bases.base i) data.input.eval (n + j.val) :
          ZMod (data.modulus i)) = word i j := by
  constructor
  · intro h i j
    exact congrFun h (i, j)
  · intro h
    funext label
    exact h label.1 label.2

/-- Paper: master:B, exact interpretation of the Fourier weighted count. -/
theorem mainWeightedTupleCount (data : MainData) (word : ResidueWord data)
    (N : ℕ) (primeStarts : Bool) :
    weightedTupleCount (mainModulus data) (Finset.Icc 1 N) (mainSample data)
      (mainWeight data (mainSamplingWeight primeStarts)) (mainWordTuple data word) =
        (jointWordCount data word N primeStarts : ℂ) := by
  classical
  unfold weightedTupleCount jointWordCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro n hn
  have hnzero : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp only [mainSample_eq_word_iff]
  cases primeStarts <;>
    by_cases hnonnegative : mainNonnegative data n <;>
    by_cases hword : ∀ (i : Fin data.bases.count) (j : Fin data.wordLength),
      (floorDigitSum (data.bases.base i) data.input.eval (n + j.val) :
        ZMod (data.modulus i)) = word i j <;>
    by_cases hprime : Nat.Prime n <;>
    simp [mainWeight, mainSamplingWeight, ArithmeticWeight.value, hnzero,
      hnonnegative, mainNonnegative, hword, hprime] at *

/-- Rational tuple characters are exactly the digital phases in the digital estimate. -/
theorem mainTupleCharacter (data : MainData) (frequency : MainFrequency data) (n : ℕ) :
    tupleCharacter (mainModulus data) frequency (mainSample data n) =
      e (∑ i : Fin data.bases.count, ∑ j : Fin data.wordLength,
        mainGlobalFrequency data frequency i j *
          (floorDigitSum (data.bases.base i) data.input.eval (n + j.val) : ℝ)) := by
  unfold tupleCharacter
  rw [Fintype.prod_prod_type]
  simp_rw [mainSample, mainModulus, stdAddChar_mul_natCast_eq_e]
  simp_rw [e_sum]
  rfl

/-- The repeated base index does not change the nonnegativity condition. -/
theorem mainNonnegative_iff_global (data : MainData) (n : ℕ) :
    (∀ (i : Fin data.bases.count) (j : Fin data.wordLength),
      nonnegativeArgument data.input.eval (n + (mainPositions data) i j)) ↔
      mainNonnegative data n := by
  constructor
  · intro h j
    exact h ⟨0, by change 0 < data.bases.count; have := data.bases.count_pos; omega⟩ j
  · intro h _ j
    exact h j

/-- Paper: master:B, connection between its finite Fourier modes and
exactly the zero-extended global sums in b:digital-estimate. -/
theorem mainExponentialSum_eq_global (data : MainData) (frequency : MainFrequency data)
    (weight : ArithmeticWeight) (N : ℕ) :
    tupleExponentialSum (mainModulus data) (Finset.Icc 1 N) (mainSample data)
      (mainWeight data weight) frequency =
      globalWeightedSum (mainGlobalData data) data.input.eval (mainPositions data)
        (mainGlobalFrequency data frequency) 0 (fullProgressionCut N) weight N := by
  classical
  unfold tupleExponentialSum globalWeightedSum
  rw [fullProgressionCut_indices]
  apply Finset.sum_congr rfl
  intro n _
  rw [mainTupleCharacter]
  unfold globalPhase
  change (if mainNonnegative data n then (weight.value n : ℂ) else 0) * _ = _
  by_cases hn : mainNonnegative data n
  · have hh : ∀ (i : Fin (mainGlobalData data).bases.count)
        (j : Fin ((mainGlobalData data).positionCount i)),
        nonnegativeArgument data.input.eval (n + mainPositions data i j) := fun _ j => hn j
    simp only [ite_eq_left hn, ite_eq_left hh, Polynomial.eval_zero, zero_add]
    rfl
  · have hh : ¬ ∀ (i : Fin (mainGlobalData data).bases.count)
        (j : Fin ((mainGlobalData data).positionCount i)),
        nonnegativeArgument data.input.eval (n + mainPositions data i j) := by
      intro h
      apply hn
      intro j
      exact h ⟨0, by change 0 < data.bases.count; have := data.bases.count_pos; omega⟩ j
    simp only [ite_eq_right hn, ite_eq_right hh, zero_mul, mul_zero]

/-- A uniformly bounded difference supported in the first `start` indices
has total norm at most `start`, uniformly in the summation cutoff. -/
theorem initial_interval_sum_bound (start N : ℕ) (first second : ℕ → ℂ)
    (bounded : ∀ n ∈ Finset.Icc 1 N, ‖first n - second n‖ ≤ 1)
    (eventually_equal : ∀ n : ℕ, start ≤ n → first n = second n) :
    ‖(∑ n ∈ Finset.Icc 1 N, first n) - (∑ n ∈ Finset.Icc 1 N, second n)‖ ≤
      (start : ℝ) := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖first n - second n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, if n < start then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases h : n < start
      · simpa only [ite_eq_left h] using bounded n hn
      · simp [h, eventually_equal n (Nat.le_of_not_gt h)]
    _ = (((Finset.Icc 1 N).filter fun n => n < start).card : ℝ) := Finset.sum_boole _ _
    _ ≤ (start : ℝ) := by
      have hsubset : (Finset.Icc 1 N).filter (fun n => n < start) ⊆ Finset.range start := by
        intro n hn
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      exact_mod_cast (Finset.card_le_card hsubset).trans_eq (Finset.card_range start)

/-- The two sampling weights have absolute value at most one everywhere. -/
theorem mainSamplingWeight_norm_le_one (primeStarts : Bool) (n : ℕ) :
    ‖((mainSamplingWeight primeStarts).value n : ℂ)‖ ≤ 1 := by
  cases primeStarts <;>
    simp only [mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true, ArithmeticWeight.value]
  all_goals split_ifs <;> norm_num

/-- The baseline in the two word estimates. -/
def mainBaseline (N : ℕ) (primeStarts : Bool) : ℕ :=
  if primeStarts then primeCount N else N

/-- Exact total sampling weight, before discarding negative digital arguments. -/
theorem mainSamplingWeight_sum (N : ℕ) (primeStarts : Bool) :
    (∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight primeStarts).value n : ℂ)) =
      (mainBaseline N primeStarts : ℂ) := by
  cases primeStarts
  · simp only [mainSamplingWeight, mainBaseline, Bool.false_eq_true, ite_false]
    calc
      _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnzero : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp [ArithmeticWeight.value, hnzero]
      _ = (N : ℂ) := by simp
  · simp only [mainSamplingWeight, mainBaseline, ite_true, ArithmeticWeight.value, primeCount,
      apply_ite, Complex.ofReal_one, Complex.ofReal_zero, Finset.sum_boole]

/-- Paper: def:inputs, master:B. The zero extension changes either
sampling baseline by a uniformly bounded initial contribution. -/
theorem mainWeight_sum_error (data : MainData) (start : ℕ)
    (input_nonnegative : ∀ n : ℕ, start ≤ n → nonnegativeArgument data.input.eval n)
    (N : ℕ) (primeStarts : Bool) :
    ‖(∑ n ∈ Finset.Icc 1 N, mainWeight data (mainSamplingWeight primeStarts) n) -
        (mainBaseline N primeStarts : ℂ)‖ ≤ (start : ℝ) := by
  rw [← mainSamplingWeight_sum]
  apply initial_interval_sum_bound start N
  · intro n _
    unfold mainWeight
    split_ifs
    · simp
    · simpa using mainSamplingWeight_norm_le_one primeStarts n
  · intro n hn
    have hgood : mainNonnegative data n := by
      intro j
      exact input_nonnegative (n + j.val) (by omega)
    simp [mainWeight, hgood]

/-- The reciprocal-cardinality density has norm at most one. -/
theorem mainTupleDensity_norm_le_one (data : MainData) :
    ‖tupleDensity (mainModulus data)‖ ≤ 1 := by
  rw [tupleDensity_eq_inv_card]
  simp only [norm_inv, Complex.norm_natCast]
  apply inv_le_one_of_one_le₀
  exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (MainFrequency data) from ⟨0⟩)

/-- Paper: master:B. Finite Fourier bounds transfer to the exact main
terms, including a rigorous allowance for the omitted initial indices. -/
theorem mainWordCount_error_of_modes (data : MainData) (start : ℕ)
    (input_nonnegative : ∀ n : ℕ, start ≤ n → nonnegativeArgument data.input.eval n)
    (N : ℕ) (primeStarts : Bool) (word : ResidueWord data)
    (bound : ℝ) (bound_nonneg : 0 ≤ bound)
    (mode_bound : ∀ frequency : MainFrequency data, frequency ≠ 0 →
      ‖globalWeightedSum (mainGlobalData data) data.input.eval (mainPositions data)
        (mainGlobalFrequency data frequency) 0 (fullProgressionCut N)
        (mainSamplingWeight primeStarts) N‖ ≤ bound) :
    |(jointWordCount data word N primeStarts : ℝ) -
      (mainBaseline N primeStarts : ℝ) * jointWordDensity data| ≤ bound + (start : ℝ) := by
  classical
  let total : ℂ := ∑ n ∈ Finset.Icc 1 N,
    mainWeight data (mainSamplingWeight primeStarts) n
  have hfourier :
      ‖(jointWordCount data word N primeStarts : ℂ) -
        tupleDensity (mainModulus data) * total‖ ≤ bound := by
    have h := weightedTupleCount_error_le (mainModulus data) (Finset.Icc 1 N)
      (mainSample data) (mainWeight data (mainSamplingWeight primeStarts))
      (mainWordTuple data word) bound bound_nonneg (by
        intro frequency hfrequency
        rw [mainExponentialSum_eq_global]
        exact mode_bound frequency hfrequency)
    simpa only [mainWeightedTupleCount] using h
  have hprefix : ‖total - (mainBaseline N primeStarts : ℂ)‖ ≤ (start : ℝ) :=
    mainWeight_sum_error data start input_nonnegative N primeStarts
  have hfull :
      ‖(jointWordCount data word N primeStarts : ℂ) -
        tupleDensity (mainModulus data) * (mainBaseline N primeStarts : ℂ)‖ ≤
      bound + (start : ℝ) := by
    calc
      _ = ‖((jointWordCount data word N primeStarts : ℂ) -
            tupleDensity (mainModulus data) * total) +
          tupleDensity (mainModulus data) * (total - (mainBaseline N primeStarts : ℂ))‖ := by
            congr 1
            ring
      _ ≤ ‖(jointWordCount data word N primeStarts : ℂ) -
            tupleDensity (mainModulus data) * total‖ +
          ‖tupleDensity (mainModulus data) * (total - (mainBaseline N primeStarts : ℂ))‖ :=
            norm_add_le _ _
      _ ≤ bound + (start : ℝ) := by
        apply add_le_add hfourier
        rw [norm_mul]
        calc
          _ ≤ 1 * (start : ℝ) := mul_le_mul (mainTupleDensity_norm_le_one data)
            hprefix (norm_nonneg _) zero_le_one
          _ = (start : ℝ) := one_mul _
  rw [mainTupleDensity] at hfull
  have hcast :
      (jointWordCount data word N primeStarts : ℂ) -
        (jointWordDensity data : ℂ) * (mainBaseline N primeStarts : ℂ) =
      (((jointWordCount data word N primeStarts : ℝ) -
        (mainBaseline N primeStarts : ℝ) * jointWordDensity data : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast] at hfull
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hfull

/-- Fixed consecutive positions lie in every positive power range eventually. -/
theorem mainPositions_eventually_admissible (data : MainData) (epsilon : ℝ)
    (epsilon_pos : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop,
      GlobalPosition.admissible (mainGlobalData data) (mainPositions data) N epsilon := by
  have htendsto : Tendsto (fun N : ℕ => Real.rpow (N : ℝ) epsilon) atTop atTop :=
    (tendsto_rpow_atTop epsilon_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [htendsto.eventually (eventually_ge_atTop (data.wordLength : ℝ))] with N hN
  refine ⟨fun _ => Fin.val_injective, ?_⟩
  intro i j
  change (j.val : ℝ) ≤ Real.rpow (N : ℝ) epsilon
  exact (by exact_mod_cast Nat.le_of_lt j.isLt : (j.val : ℝ) ≤ (data.wordLength : ℝ)).trans hN

/-- The frequency-uniform global estimate gives a single envelope for all
nonzero word modes and both sampling weights. -/
theorem mainModes_bound_of_globalEstimate (data : MainData)
    (epsilon c C₀ C₁ lower : ℝ) (N : ℕ)
    (c_pos : 0 < c) (C₀_pos : 0 < C₀) (C₁_nonneg : 0 ≤ C₁) (lower_pos : 0 < lower)
    (N_ge_two : 2 ≤ N) (log_ge_one : 1 ≤ Real.log (N : ℝ))
    (positions_admissible : GlobalPosition.admissible (mainGlobalData data) (mainPositions data) N epsilon)
    (gap : ∀ frequency : MainFrequency data, frequency ≠ 0 →
      lower ≤ globalDefect (mainGlobalData data) (mainGlobalFrequency data frequency))
    (estimate : GlobalEstimate (mainGlobalData data) data.input.eval epsilon c C₀ C₁ N)
    (primeStarts : Bool) (frequency : MainFrequency data) (frequency_nonzero : frequency ≠ 0) :
    ‖globalWeightedSum (mainGlobalData data) data.input.eval (mainPositions data)
      (mainGlobalFrequency data frequency) 0 (fullProgressionCut N)
      (mainSamplingWeight primeStarts) N‖ ≤
      C₀ * (N : ℝ) * Real.rpow (Real.log (2 * (N : ℝ))) C₁ *
        Real.exp (-c * lower ^ 2 * Real.log (N : ℝ)) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogtwo : 1 ≤ Real.log (2 * (N : ℝ)) :=
    log_ge_one.trans (Real.log_le_log hNpos (by linarith))
  have hloss : globalLogLoss (mainSamplingWeight primeStarts) C₁ N ≤
      Real.rpow (Real.log (2 * (N : ℝ))) C₁ := by
    unfold globalLogLoss
    split_ifs
    · exact Real.one_le_rpow hlogtwo C₁_nonneg
    · exact le_rfl
  have hbound := estimate (mainPositions data) positions_admissible
    (mainGlobalFrequency data frequency) 0 (by simp [mainGlobalData])
    (fullProgressionCut N) (mainSamplingWeight primeStarts)
  have hgap := gap frequency frequency_nonzero
  have hdefect : 0 ≤ globalDefect (mainGlobalData data) (mainGlobalFrequency data frequency) :=
    lower_pos.le.trans hgap
  have hsquare : lower ^ 2 ≤
      (globalDefect (mainGlobalData data) (mainGlobalFrequency data frequency)) ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr hgap) (add_nonneg hdefect lower_pos.le)
    nlinarith
  have hexponential :
      Real.exp (-c * (globalDefect (mainGlobalData data) (mainGlobalFrequency data frequency)) ^ 2 *
        Real.log (N : ℝ)) ≤ Real.exp (-c * lower ^ 2 * Real.log (N : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsquare
      (mul_nonneg c_pos.le (by linarith : 0 ≤ Real.log (N : ℝ)))
    nlinarith
  calc
    _ ≤ C₀ * (N : ℝ) * globalLogLoss (mainSamplingWeight primeStarts) C₁ N *
        Real.exp (-c * (globalDefect (mainGlobalData data) (mainGlobalFrequency data frequency)) ^ 2 *
          Real.log (N : ℝ)) := hbound
    _ ≤ C₀ * (N : ℝ) * Real.rpow (Real.log (2 * (N : ℝ))) C₁ *
        Real.exp (-c * (globalDefect (mainGlobalData data) (mainGlobalFrequency data frequency)) ^ 2 *
          Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloss (by positivity))
        (Real.exp_pos _).le
    _ ≤ C₀ * (N : ℝ) * Real.rpow (Real.log (2 * (N : ℝ))) C₁ *
        Real.exp (-c * lower ^ 2 * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hexponential
        (mul_nonneg (mul_nonneg C₀_pos.le hNpos.le)
          (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (2 * (N : ℝ))) C₁))

/-- Paper: master:B.
The complete joint word conclusion follows from the fixed-input global
estimate B. No independent main-word assumption, prime number theorem,
or GRH hypothesis is used. -/
theorem mainConclusion_of_global (data : MainData)
    (global : GlobalConclusion (mainGlobalData data) data.input) : MainConclusion data := by
  classical
  obtain ⟨epsilon, c, C₀, C₁, N₀, hepsilon, hc, hC₀, hC₁, hN₀, hglobal⟩ := global
  obtain ⟨start, hstart⟩ := data.input.eventually_nonnegative
  obtain ⟨lower, hlower, hgap⟩ := mainGlobalDefect_gap data
  have hgain : 0 < c * lower ^ 2 := mul_pos hc (sq_pos_of_pos hlower)
  obtain ⟨eta, C, heta, hC, henvelope⟩ := eventually_envelope_power_saving
    C₀ C₁ (c * lower ^ 2) (start : ℝ) hC₀ hgain (Nat.cast_nonneg start)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((hcast.eventually henvelope).and
      ((mainPositions_eventually_admissible data epsilon hepsilon).and (eventually_ge_atTop N₀)))
  refine ⟨eta, C, max N₁ 2, heta, hC, Nat.le_max_right _ _, ?_⟩
  intro N hN word
  obtain ⟨⟨hrealN, hlogN, henvelopeN⟩, hpositionsN, hglobalN⟩ := hN₁ N (by omega)
  have hNtwo : 2 ≤ N := by exact_mod_cast hrealN
  have hlogtwo : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  let bound : ℝ := C₀ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ C₁ *
    Real.exp (-(c * lower ^ 2) * Real.log (N : ℝ))
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  have hcount (primeStarts : Bool) :
      |(jointWordCount data word N primeStarts : ℝ) -
        (mainBaseline N primeStarts : ℝ) * jointWordDensity data| ≤
        C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) := by
    apply (mainWordCount_error_of_modes data start hstart N primeStarts word bound hbound ?_).trans
    · exact henvelopeN
    · intro frequency hfrequency
      simpa only [bound, Real.rpow_eq_pow, neg_mul] using
        mainModes_bound_of_globalEstimate data epsilon c C₀ C₁ lower N
          hc hC₀ hC₁ hlower hNtwo hlogN hpositionsN hgap (hglobal N hglobalN)
          primeStarts frequency hfrequency
  have hweak : C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) ≤
      C * (N : ℝ) ^ (1 - eta) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log (N : ℝ))).mpr
    exact le_mul_of_one_le_right (by positivity) hlogN
  constructor
  · simpa only [mainBaseline, Bool.false_eq_true, ite_false, Real.rpow_eq_pow] using
      (hcount false).trans hweak
  · simpa only [mainBaseline, ite_true, Real.rpow_eq_pow] using hcount true

end
end Targets
end GelfondSarnak
