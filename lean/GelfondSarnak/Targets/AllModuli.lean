import GelfondSarnak.Targets.Theorems
import GelfondSarnak.Targets.InactiveFourier

/-! Arbitrary output moduli with the exact input-residue main term. -/

set_option autoImplicit false

open scoped BigOperators
open Filter

namespace GelfondSarnak
namespace Targets

noncomputable section

/-- Fixed data for the arbitrary-modulus theorem, with arbitrary distinct
nonnegative positions rather than only consecutive positions. -/
structure AllModuliData where
  input : AdmissibleInput
  base : ℕ
  base_ge_two : 2 ≤ base
  modulus : ℕ
  modulus_ge_two : 2 ≤ modulus
  positionCount : ℕ
  positionCount_pos : 1 ≤ positionCount
  position : Fin positionCount → ℕ
  position_injective : Function.Injective position

instance allModuliNeZero (data : AllModuliData) : NeZero data.modulus :=
  ⟨by have := data.modulus_ge_two; omega⟩

/-- The residue word or finite Fourier frequency for an arbitrary modulus. -/
abbrev AllModuliWord (data : AllModuliData) := Fin data.positionCount → ZMod data.modulus

/-- The exact gcd of the output modulus and the digit congruence modulus. -/
def allModuliGcd (data : AllModuliData) : ℕ := data.modulus.gcd (data.base - 1)

/-- The shared nonnegative-floor cutoff on both sides of Theorem `b:thm-all-moduli`. -/
def allModuliNonnegative (data : AllModuliData) (n : ℕ) : Prop :=
  ∀ j : Fin data.positionCount, nonnegativeArgument data.input.eval (n + data.position j)

/-- The original digital residues. -/
def allModuliSample (data : AllModuliData) (n : ℕ) : AllModuliWord data :=
  fun j => (floorDigitSum data.base data.input.eval (n + data.position j) : ZMod data.modulus)

/-- The exact zero extension shared by the digit count and its residue main term. -/
def allModuliWeight (data : AllModuliData) (weight : ArithmeticWeight) (n : ℕ) : ℂ := by
  classical
  exact if allModuliNonnegative data n then (weight.value n : ℂ) else 0

/-- The original count of prescribed digital residues. -/
def allModuliDigitCount (data : AllModuliData) (word : AllModuliWord data)
    (N : ℕ) (primeStarts : Bool) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n =>
    (primeStarts = true → Nat.Prime n) ∧ allModuliNonnegative data n ∧
      allModuliSample data n = word).card

/-- The actual count of input floors in the gcd residue classes. The floors
are integers; the same nonnegativity test occurs in the original digit count. -/
def allModuliInputCount (data : AllModuliData) (word : AllModuliWord data)
    (N : ℕ) (primeStarts : Bool) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n =>
    (primeStarts = true → Nat.Prime n) ∧ allModuliNonnegative data n ∧
      ∀ j : Fin data.positionCount,
        (Int.floor (data.input.eval (n + data.position j : ℕ)) :
          ZMod (data.modulus.gcd (data.base - 1))) =
          reducedResidue data.modulus (data.base - 1) (word j)).card

/-- Paper: b:thm-all-moduli, `allmod:formula`. Constants precede the residue word; the main term is
the actual input-residue count, not a density assumption for those residues. -/
def AllModuliConclusion (data : AllModuliData) : Prop :=
  ∃ (eta C : ℝ) (N₀ : ℕ), 0 < eta ∧ 0 < C ∧ 2 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ word : AllModuliWord data,
      (|(allModuliDigitCount data word N false : ℝ) -
          ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount *
            (allModuliInputCount data word N false : ℝ)| ≤
        C * Real.rpow (N : ℝ) (1 - eta)) ∧
      (|(allModuliDigitCount data word N true : ℝ) -
          ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount *
            (allModuliInputCount data word N true : ℝ)| ≤
        C * Real.rpow (N : ℝ) (1 - eta) / Real.log (N : ℝ))

/-- The single-base global configuration for all output moduli. -/
def allModuliGlobalData (data : AllModuliData) : GlobalData where
  bases := {
    count := 1
    count_pos := le_refl _
    base := fun _ => data.base
    base_ge_two := fun _ => data.base_ge_two
    distinct := fun _ _ _ => Subsingleton.elim _ _ }
  positionCount := fun _ => data.positionCount
  positionCount_pos := fun _ => data.positionCount_pos
  twistDegree := 1
  twistDegree_pos := le_refl _

/-- The fixed arbitrary positions as global position data. -/
def allModuliPositions (data : AllModuliData) : GlobalPosition (allModuliGlobalData data) :=
  fun _ j => data.position j

/-- Rational representatives of the finite output-residue frequencies. -/
def allModuliGlobalFrequency (data : AllModuliData) (frequency : AllModuliWord data) :
    GlobalFrequency (allModuliGlobalData data) :=
  fun _ j => ((frequency j).val : ℝ) / (data.modulus : ℝ)

/-- Paper: b:cons-digit-congruence, allmod:formula.
After reduction to the gcd, a digit sum equals its underlying integer floor. -/
theorem allModuli_reduced_digit_eq_floor (data : AllModuliData) (n : ℕ)
    (hn : allModuliNonnegative data n) (j : Fin data.positionCount) :
    reducedResidue data.modulus (data.base - 1) (allModuliSample data n j) =
      (Int.floor (data.input.eval (n + data.position j : ℕ)) :
        ZMod (data.modulus.gcd (data.base - 1))) := by
  change reducedResidue data.modulus (data.base - 1)
    ((digitSum data.base (Int.floor (data.input.eval (n + data.position j : ℕ))).toNat : ℕ) :
      ZMod data.modulus) = _
  rw [map_natCast]
  have hcongruence := (digitSum_modEq data.base_ge_two
    (Int.floor (data.input.eval (n + data.position j : ℕ))).toNat).of_dvd
      (Nat.gcd_dvd_right data.modulus (data.base - 1))
  have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcongruence
  apply heq.trans
  have hnonnegative : 0 ≤ Int.floor (data.input.eval (n + data.position j : ℕ)) := hn j
  have hcast := congrArg (fun z : ℤ => (z : ZMod (data.modulus.gcd (data.base - 1))))
    (Int.toNat_of_nonneg hnonnegative)
  simpa only [Int.cast_natCast] using hcast

/-- Exact interpretation of the unreduced weighted Fourier count. -/
theorem allModuliWeightedTupleCount (data : AllModuliData) (word : AllModuliWord data)
    (N : ℕ) (primeStarts : Bool) :
    weightedTupleCount (fun _ : Fin data.positionCount => data.modulus) (Finset.Icc 1 N)
      (allModuliSample data) (allModuliWeight data (mainSamplingWeight primeStarts)) word =
      (allModuliDigitCount data word N primeStarts : ℂ) := by
  classical
  unfold weightedTupleCount allModuliDigitCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro n hn
  have hnzero : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  cases primeStarts <;>
    by_cases hnonnegative : allModuliNonnegative data n <;>
    by_cases hword : allModuliSample data n = word <;>
    by_cases hprime : Nat.Prime n <;>
    simp [allModuliWeight, mainSamplingWeight, ArithmeticWeight.value, hnzero,
      hnonnegative, hword, hprime] at *

/-- Paper: allmod:formula. The inactive projection uses the actual
input-floor residue count and exactly the same nonnegativity cutoff. -/
theorem allModuliWeightedReducedTupleCount (data : AllModuliData) (word : AllModuliWord data)
    (N : ℕ) (primeStarts : Bool) :
    weightedReducedTupleCount data.modulus (data.base - 1) (Finset.Icc 1 N)
      (allModuliSample data) (allModuliWeight data (mainSamplingWeight primeStarts)) word =
      (allModuliInputCount data word N primeStarts : ℂ) := by
  classical
  unfold weightedReducedTupleCount allModuliInputCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro n hn
  have hnzero : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  by_cases hnonnegative : allModuliNonnegative data n
  · have hcondition : (∀ j : Fin data.positionCount,
        reducedResidue data.modulus (data.base - 1) (allModuliSample data n j) =
          reducedResidue data.modulus (data.base - 1) (word j)) ↔
        (∀ j : Fin data.positionCount,
          (Int.floor (data.input.eval (n + data.position j : ℕ)) :
            ZMod (data.modulus.gcd (data.base - 1))) =
            reducedResidue data.modulus (data.base - 1) (word j)) := by
      simp only [allModuli_reduced_digit_eq_floor data n hnonnegative]
    simp only [hcondition]
    cases primeStarts <;>
      by_cases hword : ∀ j : Fin data.positionCount,
        (Int.floor (data.input.eval (n + data.position j : ℕ)) :
          ZMod (data.modulus.gcd (data.base - 1))) =
          reducedResidue data.modulus (data.base - 1) (word j) <;>
      by_cases hprime : Nat.Prime n <;>
      simp [allModuliWeight, mainSamplingWeight, ArithmeticWeight.value, hnzero,
        hnonnegative, hword, hprime] at *
  · simp [allModuliWeight, hnonnegative]

/-- Rational tuple characters are precisely the one-base digital phases. -/
theorem allModuliTupleCharacter (data : AllModuliData) (frequency : AllModuliWord data)
    (n : ℕ) :
    tupleCharacter (fun _ : Fin data.positionCount => data.modulus) frequency
      (allModuliSample data n) =
      e (∑ i : Fin (allModuliGlobalData data).bases.count,
        ∑ j : Fin ((allModuliGlobalData data).positionCount i),
          allModuliGlobalFrequency data frequency i j *
            (floorDigitSum ((allModuliGlobalData data).bases.base i) data.input.eval
              (n + allModuliPositions data i j) : ℝ)) := by
  change (∏ j : Fin data.positionCount, ZMod.stdAddChar
    (frequency j * (floorDigitSum data.base data.input.eval (n + data.position j) :
      ZMod data.modulus))) =
    e (∑ _i : Fin 1, ∑ j : Fin data.positionCount,
      ((frequency j).val : ℝ) / (data.modulus : ℝ) *
        (floorDigitSum data.base data.input.eval (n + data.position j) : ℝ))
  simp only [Fin.sum_univ_one, stdAddChar_mul_natCast_eq_e, e_sum]

/-- Paper: b:thm-all-moduli, b:digital-estimate.
The Fourier sums have precisely the zero extension used by the global theorem. -/
theorem allModuliExponentialSum_eq_global (data : AllModuliData) (frequency : AllModuliWord data)
    (weight : ArithmeticWeight) (N : ℕ) :
    tupleExponentialSum (fun _ : Fin data.positionCount => data.modulus) (Finset.Icc 1 N)
      (allModuliSample data) (allModuliWeight data weight) frequency =
      globalWeightedSum (allModuliGlobalData data) data.input.eval (allModuliPositions data)
        (allModuliGlobalFrequency data frequency) 0 (fullProgressionCut N) weight N := by
  classical
  unfold tupleExponentialSum globalWeightedSum
  rw [fullProgressionCut_indices]
  apply Finset.sum_congr rfl
  intro n _
  rw [allModuliTupleCharacter]
  unfold globalPhase
  change (if allModuliNonnegative data n then (weight.value n : ℂ) else 0) * _ = _
  have hiff : (∀ (i : Fin (allModuliGlobalData data).bases.count)
      (j : Fin ((allModuliGlobalData data).positionCount i)),
        nonnegativeArgument data.input.eval (n + allModuliPositions data i j)) ↔
      allModuliNonnegative data n := by
    change (∀ _i : Fin 1, ∀ j : Fin data.positionCount,
      nonnegativeArgument data.input.eval (n + data.position j)) ↔ _
    simp only [Fin.forall_fin_one, allModuliNonnegative]
  simp only [hiff, Polynomial.eval_zero, zero_add]
  split_ifs <;> simp

/-- Every active mode has positive defect, including when the output modulus
shares nontrivial factors with the digit congruence modulus. -/
theorem allModuliGlobalDefect_pos (data : AllModuliData) (frequency : AllModuliWord data)
    (active : ¬ InactiveTuple data.modulus (data.base - 1) frequency) :
    0 < globalDefect (allModuliGlobalData data) (allModuliGlobalFrequency data frequency) := by
  classical
  obtain ⟨j, hj⟩ := not_forall.mp active
  have hpositive : 0 < circleNorm (((data.base : ℝ) - 1) *
      (((frequency j).val : ℝ) / (data.modulus : ℝ))) := by
    by_contra hpos
    have hzero : circleNorm (((data.base : ℝ) - 1) *
        (((frequency j).val : ℝ) / (data.modulus : ℝ))) = 0 :=
      le_antisymm (le_of_not_gt hpos) (circleNorm_nonneg _)
    exact hj ((circleNorm_inactive_frequency_iff data.base_ge_two (frequency j)).mp hzero)
  exact hpositive.trans_le (globalDefect_ge_component (allModuliGlobalData data)
    (allModuliGlobalFrequency data frequency) (0 : Fin 1) j)

/-- The active modes have a positive common gap for each fixed modulus. -/
theorem allModuliGlobalDefect_gap (data : AllModuliData) :
    ∃ lower : ℝ, 0 < lower ∧ ∀ frequency : AllModuliWord data,
      ¬ InactiveTuple data.modulus (data.base - 1) frequency →
        lower ≤ globalDefect (allModuliGlobalData data) (allModuliGlobalFrequency data frequency) := by
  classical
  obtain ⟨lower, hpositive, hbound⟩ := exists_positive_lower_bound
    (Finset.univ.filter fun frequency : AllModuliWord data =>
      ¬ InactiveTuple data.modulus (data.base - 1) frequency)
    (fun frequency => globalDefect (allModuliGlobalData data) (allModuliGlobalFrequency data frequency))
    (fun frequency hfrequency => allModuliGlobalDefect_pos data frequency
      (Finset.mem_filter.mp hfrequency).2)
  exact ⟨lower, hpositive, fun frequency hfrequency =>
    hbound frequency (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfrequency⟩)⟩

/-- Every fixed finite set of distinct positions is admissible eventually. -/
theorem allModuliPositions_eventually_admissible (data : AllModuliData) (epsilon : ℝ)
    (epsilon_pos : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop,
      GlobalPosition.admissible (allModuliGlobalData data) (allModuliPositions data) N epsilon := by
  have htendsto : Tendsto (fun N : ℕ => Real.rpow (N : ℝ) epsilon) atTop atTop :=
    (tendsto_rpow_atTop epsilon_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [htendsto.eventually
    (eventually_ge_atTop ((Finset.univ.sup data.position : ℕ) : ℝ))] with N hN
  refine ⟨fun _ => data.position_injective, ?_⟩
  intro i j
  change (data.position j : ℝ) ≤ Real.rpow (N : ℝ) epsilon
  apply le_trans _ hN
  exact_mod_cast (Finset.le_sup (f := data.position) (Finset.mem_univ j))

/-- Paper: b:thm-all-moduli, allmod:formula.
Bounds for active global modes imply the exact gcd-residue-count error. -/
theorem allModuliCount_error_of_modes (data : AllModuliData) (N : ℕ) (primeStarts : Bool)
    (word : AllModuliWord data) (bound : ℝ) (bound_nonneg : 0 ≤ bound)
    (mode_bound : ∀ frequency : AllModuliWord data,
      ¬ InactiveTuple data.modulus (data.base - 1) frequency →
        ‖globalWeightedSum (allModuliGlobalData data) data.input.eval (allModuliPositions data)
          (allModuliGlobalFrequency data frequency) 0 (fullProgressionCut N)
          (mainSamplingWeight primeStarts) N‖ ≤ bound) :
    |(allModuliDigitCount data word N primeStarts : ℝ) -
      ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount *
        (allModuliInputCount data word N primeStarts : ℝ)| ≤ bound := by
  have hfourier := weightedTupleCount_reduced_error_le data.modulus (data.base - 1)
    (Finset.Icc 1 N) (allModuliSample data) (allModuliWeight data (mainSamplingWeight primeStarts))
    word bound bound_nonneg (by
      intro frequency hfrequency
      rw [allModuliExponentialSum_eq_global]
      exact mode_bound frequency hfrequency)
  rw [allModuliWeightedTupleCount, allModuliWeightedReducedTupleCount,
    Fintype.card_fin] at hfourier
  have hcast : ((allModuliDigitCount data word N primeStarts : ℕ) : ℂ) -
      ((data.modulus.gcd (data.base - 1) : ℂ) / (data.modulus : ℂ)) ^ data.positionCount *
        ((allModuliInputCount data word N primeStarts : ℕ) : ℂ) =
      (((allModuliDigitCount data word N primeStarts : ℝ) -
        ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount *
          (allModuliInputCount data word N primeStarts : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_natCast, allModuliGcd]
  rw [hcast] at hfourier
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hfourier

/-- A positive defect lower bound gives a common global envelope for every
arithmetic weight. No logarithmic factor is absorbed before fixing that gap. -/
theorem globalMode_bound_of_positive_defect (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (epsilon c C₀ C₁ lower : ℝ) (N : ℕ)
    (c_pos : 0 < c) (C₀_pos : 0 < C₀) (C₁_nonneg : 0 ≤ C₁) (lower_pos : 0 < lower)
    (N_ge_two : 2 ≤ N) (log_ge_one : 1 ≤ Real.log (N : ℝ))
    (positions_admissible : GlobalPosition.admissible data positions N epsilon)
    (gap : lower ≤ globalDefect data frequency)
    (estimate : GlobalEstimate data input epsilon c C₀ C₁ N) (weight : ArithmeticWeight) :
    ‖globalWeightedSum data input positions frequency 0 (fullProgressionCut N) weight N‖ ≤
      C₀ * (N : ℝ) * Real.rpow (Real.log (2 * (N : ℝ))) C₁ *
        Real.exp (-c * lower ^ 2 * Real.log (N : ℝ)) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogtwo : 1 ≤ Real.log (2 * (N : ℝ)) :=
    log_ge_one.trans (Real.log_le_log hNpos (by linarith))
  have hloss : globalLogLoss weight C₁ N ≤
      Real.rpow (Real.log (2 * (N : ℝ))) C₁ := by
    unfold globalLogLoss
    split_ifs
    · exact Real.one_le_rpow hlogtwo C₁_nonneg
    · exact le_rfl
  have hbound := estimate positions positions_admissible
    frequency 0 (by simp)
    (fullProgressionCut N) weight
  have hgap := gap
  have hdefect : 0 ≤ globalDefect data frequency :=
    lower_pos.le.trans hgap
  have hsquare : lower ^ 2 ≤
      (globalDefect data frequency) ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr hgap) (add_nonneg hdefect lower_pos.le)
    nlinarith
  have hexponential :
      Real.exp (-c * (globalDefect data frequency) ^ 2 *
        Real.log (N : ℝ)) ≤ Real.exp (-c * lower ^ 2 * Real.log (N : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsquare
      (mul_nonneg c_pos.le (by linarith : 0 ≤ Real.log (N : ℝ)))
    nlinarith
  calc
    _ ≤ C₀ * (N : ℝ) * globalLogLoss weight C₁ N *
        Real.exp (-c * (globalDefect data frequency) ^ 2 *
          Real.log (N : ℝ)) := hbound
    _ ≤ C₀ * (N : ℝ) * Real.rpow (Real.log (2 * (N : ℝ))) C₁ *
        Real.exp (-c * (globalDefect data frequency) ^ 2 *
          Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloss (by positivity))
        (Real.exp_pos _).le
    _ ≤ C₀ * (N : ℝ) * Real.rpow (Real.log (2 * (N : ℝ))) C₁ *
        Real.exp (-c * lower ^ 2 * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hexponential
        (mul_nonneg (mul_nonneg C₀_pos.le hNpos.le)
          (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (2 * (N : ℝ))) C₁))

/-- Paper: b:thm-all-moduli, `allmod:formula`. The complete arbitrary-modulus formula follows from
B, with its actual input-residue main term, all distinct fixed positions, and prime-start error. -/
theorem allModuliConclusion_of_global (data : AllModuliData)
    (global : GlobalConclusion (allModuliGlobalData data) data.input) :
    AllModuliConclusion data := by
  classical
  obtain ⟨epsilon, c, C₀, C₁, N₀, hepsilon, hc, hC₀, hC₁, hN₀, hglobal⟩ := global
  obtain ⟨lower, hlower, hgap⟩ := allModuliGlobalDefect_gap data
  have hgain : 0 < c * lower ^ 2 := mul_pos hc (sq_pos_of_pos hlower)
  obtain ⟨eta, C, heta, hC, henvelope⟩ := eventually_envelope_power_saving
    C₀ C₁ (c * lower ^ 2) 0 hC₀ hgain (le_refl _)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((hcast.eventually henvelope).and
      ((allModuliPositions_eventually_admissible data epsilon hepsilon).and (eventually_ge_atTop N₀)))
  refine ⟨eta, C, max N₁ 2, heta, hC, Nat.le_max_right _ _, ?_⟩
  intro N hN word
  obtain ⟨⟨hrealN, hlogN, henvelopeN⟩, hpositionsN, hglobalN⟩ := hN₁ N (by omega)
  have hNtwo : 2 ≤ N := by exact_mod_cast hrealN
  have hlogtwo : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  let bound : ℝ := C₀ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ C₁ *
    Real.exp (-(c * lower ^ 2) * Real.log (N : ℝ))
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  have hcount (primeStarts : Bool) :
      |(allModuliDigitCount data word N primeStarts : ℝ) -
        ((allModuliGcd data : ℝ) / (data.modulus : ℝ)) ^ data.positionCount *
          (allModuliInputCount data word N primeStarts : ℝ)| ≤
        C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) := by
    apply (allModuliCount_error_of_modes data N primeStarts word bound hbound ?_).trans
    · simpa only [add_zero] using henvelopeN
    · intro frequency hfrequency
      simpa only [bound, Real.rpow_eq_pow, neg_mul] using
        globalMode_bound_of_positive_defect (allModuliGlobalData data) data.input.eval
          (allModuliPositions data) (allModuliGlobalFrequency data frequency)
          epsilon c C₀ C₁ lower N hc hC₀ hC₁ hlower hNtwo hlogN hpositionsN
          (hgap frequency hfrequency) (hglobal N hglobalN) (mainSamplingWeight primeStarts)
  have hweak : C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) ≤
      C * (N : ℝ) ^ (1 - eta) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log (N : ℝ))).mpr
    exact le_mul_of_one_le_right (by positivity) hlogN
  exact ⟨(hcount false).trans hweak, hcount true⟩

/-- Paper: b:thm-all-moduli, allmod:formula. The hypothesis is the digital estimate, proved as
`PowerTransfer.allInputs_globalDigitalEstimate`; the gcd projection and the Fourier transfer are
proved in this file. -/
theorem allModuliTheorem (global : ProofInputs.GlobalDigitalEstimate) (data : AllModuliData) :
    AllModuliConclusion data :=
  allModuliConclusion_of_global data (global (allModuliGlobalData data) data.input)

end
end Targets
end GelfondSarnak
