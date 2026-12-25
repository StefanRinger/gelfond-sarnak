import GelfondSarnak.Automata.AutomaticComparisonSequence
import GelfondSarnak.Targets.MainFromGlobal

/-!
# Actual automatic word counts and their uniform finite-law main term

All starts are the original positive integers or original primes. The
positions remain consecutive integer shifts. Negative digital arguments
are omitted before taking natural values, exactly as in the comparison
sequence. The finite initial omission is bounded explicitly.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Targets
open scoped BigOperators

/-- The original scalar indicator of one output letter. -/
def letterIndicator {S A : Type*} (output : S → A) (letter : A) (state : S) : ℂ :=
  if output state = letter then 1 else 0

/-- A natural start is defined when all original floors are nonnegative. -/
def automaticWordDefined (input : AdmissibleInput) (length n : ℕ) : Prop :=
  ∀ j : Fin length, nonnegativeArgument input.eval (n + j.val)

/-- The original sampling weight with the required initial omission. -/
def automaticWordWeight (input : AdmissibleInput) (length : ℕ) (primeStarts : Bool) (n : ℕ) : ℂ :=
  if automaticWordDefined input length n then ((mainSamplingWeight primeStarts).value n : ℂ) else 0

/-- The uniform probability of a specified word of the given length. -/
def uniformWordDensity (A : Type*) [Fintype A] (length : ℕ) : ℝ :=
  ((Fintype.card A : ℝ) ^ length)⁻¹

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- The actual output word at the consecutive original input positions. -/
def automaticWordMatches (hq : 2 ≤ q) (input : AdmissibleInput) (output : S → A)
    {length : ℕ} (word : Fin length → A) (n : ℕ) : Prop :=
  ∀ j : Fin length, M.lsdOutput hq output
    (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat = word j

/-- The original integer or prime-start word count, omitting undefined starts. -/
def automaticWordCount (hq : 2 ≤ q) (input : AdmissibleInput) (output : S → A)
    {length : ℕ} (word : Fin length → A) (N : ℕ) (primeStarts : Bool) : ℕ :=
  ((Finset.Icc 1 N).filter fun n =>
    (primeStarts = true → Nat.Prime n) ∧ automaticWordDefined input length n ∧
      automaticWordMatches (M := M) hq input output word n).card

/-- The literal original comparison sequence for one prescribed output word. -/
def automaticWordComparisonSequence (hq : 2 ≤ q) (input : AdmissibleInput) (output : S → A)
    {length : ℕ} (word : Fin length → A) : ℕ → ℂ :=
  automaticComparisonSequence (S := fun _ : Fin length => S) (fun _ => F) hq
    input (fun j => j.val) (fun j => letterIndicator output (word j))

/-- Paper: b:automatic-normality. Letter indicators satisfy exactly
the unit output bound of the actual automatic comparison. -/
theorem norm_letterIndicator_le_one (output : S → A) (letter : A) (state : S) :
    ‖letterIndicator output letter state‖ ≤ 1 := by
  unfold letterIndicator
  split_ifs <;> norm_num

/-- Paper: b:automatic-normality. The state-alphabet indicator
expectation is the coordinate of the original output law. -/
theorem stateLaw_letterIndicator (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (word : List (Fin q)) (letter : A) :
    (F.paddedWordLaw hq zero (fun state : S => state) word).expectation
        (letterIndicator output letter) =
      ((F.paddedWordLaw hq zero output word).mass letter : ℂ) := by
  rw [OutputLaw.mass_eq_indicator_expectation,
    F.paddedWordLaw_expectation, F.paddedWordLaw_expectation]
  rfl

/-- Paper: b:automatic-normality. The product of the actual scalar
letter indicators is exactly the original word indicator. -/
theorem prod_lsd_letterIndicator (hq : 2 ≤ q) (input : AdmissibleInput)
    (output : S → A) {length : ℕ} (word : Fin length → A) (n : ℕ) :
    (∏ j : Fin length, M.lsdOutput hq (letterIndicator output (word j))
      (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat) =
      if automaticWordMatches (M := M) hq input output word n then 1 else 0 := by
  by_cases hword : automaticWordMatches (M := M) hq input output word n
  · rw [if_pos hword]
    have hterm (j : Fin length) : M.lsdOutput hq (letterIndicator output (word j))
        (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat = (1 : ℂ) := by
      exact if_pos (hword j)
    simp only [hterm, Finset.prod_const_one]
  · rw [if_neg hword]
    obtain ⟨j, hj⟩ := not_forall.mp hword
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact if_neg hj

/-- Paper: b:automatic-normality. For uniform actual padded
letter laws, the literal comparison is word indicator minus uniform
word density at every defined original start. -/
theorem twice_automaticWordComparisonSequence (hq : 2 ≤ q) (input : AdmissibleInput)
    (output : S → A) (huniform : ∀ (word : List (Fin q)) (letter : A),
      (F.paddedWordLaw hq ⟨0, by omega⟩ output word).mass letter = (Fintype.card A : ℝ)⁻¹)
    {length : ℕ} (word : Fin length → A) (n : ℕ)
    (hdefined : automaticWordDefined input length n) :
    2 * automaticWordComparisonSequence F hq input output word n =
      (if automaticWordMatches (M := M) hq input output word n then 1 else 0) -
        (uniformWordDensity A length : ℂ) := by
  have h := twice_automaticComparisonSequence
    (S := fun _ : Fin length => S) (fun _ => F) hq input (fun j => j.val)
    (fun j => letterIndicator output (word j)) n hdefined
  rw [prod_lsd_letterIndicator] at h
  have hterm (j : Fin length) :
      (F.paddedWordLaw hq ⟨0, by omega⟩ (fun state : S => state)
        (lsdDigits hq (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat)).expectation
          (letterIndicator output (word j)) = ((Fintype.card A : ℝ)⁻¹ : ℂ) := by
    rw [stateLaw_letterIndicator F, huniform, Complex.ofReal_inv]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  simpa only [automaticWordComparisonSequence, uniformWordDensity, inv_pow,
    Complex.ofReal_pow, Complex.ofReal_inv] using h

/-- Paper: b:automatic-normality. The actual weighted indicator
sum counts exactly the prescribed word at the original integer or prime
starts, with the original nonnegative-floor convention. -/
theorem automaticWordCount_eq_sum (hq : 2 ≤ q) (input : AdmissibleInput)
    (output : S → A) {length : ℕ} (word : Fin length → A) (N : ℕ) (primeStarts : Bool) :
    (automaticWordCount (M := M) hq input output word N primeStarts : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, automaticWordWeight input length primeStarts n *
        (if automaticWordMatches (M := M) hq input output word n then 1 else 0) := by
  unfold automaticWordCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro n hn
  have hnzero : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  cases primeStarts <;>
    by_cases hdefined : automaticWordDefined input length n <;>
    by_cases hword : automaticWordMatches (M := M) hq input output word n <;>
    by_cases hprime : Nat.Prime n <;>
    simp [automaticWordWeight, mainSamplingWeight, ArithmeticWeight.value,
      hdefined, hword, hprime, hnzero]

/-- Paper: b:automatic-normality. The exact sampling main term
loses only the fixed initial starts on which a digital argument is
negative, uniformly in the specified word and either sampling weight. -/
theorem automaticWordWeight_sum_error (input : AdmissibleInput) (length start : ℕ)
    (hstart : ∀ n : ℕ, start ≤ n → nonnegativeArgument input.eval n)
    (N : ℕ) (primeStarts : Bool) :
    ‖(∑ n ∈ Finset.Icc 1 N, automaticWordWeight input length primeStarts n) -
      (mainBaseline N primeStarts : ℂ)‖ ≤ (start : ℝ) := by
  rw [← mainSamplingWeight_sum]
  apply initial_interval_sum_bound start N
  · intro n hn
    unfold automaticWordWeight
    split_ifs
    · simp
    · simpa using mainSamplingWeight_norm_le_one primeStarts n
  · intro n hn
    have hdefined : automaticWordDefined input length n :=
      fun j => hstart (n + j.val) (by omega)
    simp only [automaticWordWeight, if_pos hdefined]

/-- Paper: b:automatic-normality. The actual uniform word density
lies between zero and one, including the empty word. -/
theorem uniformWordDensity_bounds (A : Type*) [Fintype A] [Nonempty A] (length : ℕ) :
    0 ≤ uniformWordDensity A length ∧ uniformWordDensity A length ≤ 1 := by
  have hcard : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  unfold uniformWordDensity
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hcard)⟩

/-- Paper: b:automatic-normality. The original word discrepancy
is exactly the actual comparison sum plus its bounded initial omission. -/
theorem automaticWordCount_discrepancy_eq (hq : 2 ≤ q) (input : AdmissibleInput)
    (output : S → A) (huniform : ∀ (word : List (Fin q)) (letter : A),
      (F.paddedWordLaw hq ⟨0, by omega⟩ output word).mass letter = (Fintype.card A : ℝ)⁻¹)
    {length : ℕ} (word : Fin length → A) (N : ℕ) (primeStarts : Bool) :
    (automaticWordCount (M := M) hq input output word N primeStarts : ℂ) -
        (mainBaseline N primeStarts : ℂ) * (uniformWordDensity A length : ℂ) =
      (∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight primeStarts).value n : ℂ) *
        (2 * automaticWordComparisonSequence F hq input output word n)) +
      ((∑ n ∈ Finset.Icc 1 N, automaticWordWeight input length primeStarts n) -
        (mainBaseline N primeStarts : ℂ)) * (uniformWordDensity A length : ℂ) := by
  have hterm (n : ℕ) : ((mainSamplingWeight primeStarts).value n : ℂ) *
      (2 * automaticWordComparisonSequence F hq input output word n) =
      automaticWordWeight input length primeStarts n *
        ((if automaticWordMatches (M := M) hq input output word n then 1 else 0) -
          (uniformWordDensity A length : ℂ)) := by
    by_cases hdefined : automaticWordDefined input length n
    · rw [twice_automaticWordComparisonSequence F hq input output huniform word n hdefined]
      simp only [automaticWordWeight, if_pos hdefined]
    · have hraw : ¬ ∀ j : Fin length,
          0 ≤ Int.floor (input.eval ((n + j.val : ℕ) : ℝ)) := hdefined
      rw [automaticWordComparisonSequence, automaticComparisonSequence, if_neg hraw,
        automaticWordWeight, if_neg hdefined]
      simp only [mul_zero, zero_mul]
  rw [automaticWordCount_eq_sum]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

end
end GelfondSarnak.Automata

