import Mathlib.Analysis.Complex.ExponentialBounds
import GelfondSarnak.MainTheorems.Main
import GelfondSarnak.Transfer.RationalAffineCorollary
import GelfondSarnak.Transfer.PolynomialNormalityCriterion
import GelfondSarnak.Power.PowerNormalityCriterion
import GelfondSarnak.AutomaticOrbits.MainUnconditional
import GelfondSarnak.AutomaticOrbits.EncodeTuple
import GelfondSarnak.AutomaticOrbits.OrbitIntConv
import GelfondSarnak.AutomaticOrbits.AperiodicHolds
import GelfondSarnak.AutomaticOrbits.WindowCellsExpansion
import GelfondSarnak.Arithmetic.DivisorMoments
import GelfondSarnak.Arithmetic.Bilinear
import GelfondSarnak.GRH.LinearMinorRationalSum
import GelfondSarnak.Local.BoundedAffineCellContraction

/-!
# Closing statements for the integer-base part of the paper

Most numbered statements of the integer-base part are single proved theorems.
This file supplies the remaining exact forms:

* `jointWords` and `rationalAffineWords` (`master:B`, `b:rational-affine`): the
  one-position affine clause is stated for a rational slope `α > 0` instead of
  a numerator and a denominator.
* `digitSumNormality` (`b:cor-digit-normality`): the normality criterion for
  every admissible input, both at integer and at prime starts, together with
  the power-error word counts in the coprime case.
* `automaticOrbitTuple`, `automaticRateTuple`, `aperiodicOrbitTuple`
  (`thm:automatic-orbit`, `cor:automatic-rate`, `b:aperiodic-orbit`): the
  orbit theorems on the orbit closure of the tuple `(a_1, …, a_t)` itself. The
  proved forms are stated for an injective scalar encoding of the tuple; the
  transport uses the shift-commuting homeomorphism
  `AutomaticOrbits.autTupleEncoding_holds`.
* `divisorMoments` (`a:glob-divisor-moments`) with its `d_2` clause,
  `l2Bilinear` (`a:l2-bilinear`) in the paper's normalization, and
  `rationalApproximationSum` (`a:classical-rational-sum`) with an absolute
  constant.
* `centredCellSubstitution` (`b:z1-cells`, centred retained entries).
-/

set_option autoImplicit false

noncomputable section

open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.PaperInteger

open Targets

/-! ## Joint digit words -/

/-- The rational affine input `x ↦ α x + β`, written through numerator and denominator. -/
theorem rationalAffinePolynomial_eval_eq (α : ℚ) (β : ℝ) :
    (fun x : ℝ => (Transfer.rationalAffinePolynomial α.num α.den β).eval x) =
      fun x : ℝ => (α : ℝ) * x + β := by
  funext x
  rw [Transfer.rationalAffinePolynomial_eval, Rat.cast_def]

/-- Paper: Corollary `b:rational-affine`. For `F(x) = α x + β` with a fixed rational
`α > 0` and real `β`, the one-position (`ℓ = 1`) joint digit-sum counts in distinct bases
`q_i` with moduli `m_i ≥ 2`, `gcd(m_i, q_i - 1) = 1`, at integer and at prime starts, have
main terms `N ∏ m_i⁻¹` and `π(N) ∏ m_i⁻¹` with power-saving errors. Starts with a negative
digital argument are omitted. No relation between the bases is required. -/
theorem rationalAffineWords (bases : DistinctBases)
    (modulus : Fin bases.count → ℕ) (hmod : ∀ i, 2 ≤ modulus i)
    (hcop : ∀ i, Nat.Coprime (modulus i) (bases.base i - 1))
    (α : ℚ) (hα : 0 < α) (β : ℝ) :
    ∃ (eta C : ℝ) (N₀ : ℕ),
      0 < eta ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (word : (i : Fin bases.count) → ZMod (modulus i)),
          |(((Finset.Icc 1 N).filter fun n =>
              nonnegativeArgument (fun x => (α : ℝ) * x + β) n ∧
              ∀ i, (floorDigitSum (bases.base i) (fun x => (α : ℝ) * x + β) n :
                ZMod (modulus i)) = word i).card : ℝ) -
            (N : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹| ≤
              C * Real.rpow (N : ℝ) (1 - eta) ∧
          |(((Finset.Icc 1 N).filter fun n =>
              Nat.Prime n ∧
              nonnegativeArgument (fun x => (α : ℝ) * x + β) n ∧
              ∀ i, (floorDigitSum (bases.base i) (fun x => (α : ℝ) * x + β) n :
                ZMod (modulus i)) = word i).card : ℝ) -
            (primeCount N : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹| ≤
              C * Real.rpow (N : ℝ) (1 - eta) / Real.log (N : ℝ) := by
  have h := Transfer.rationalAffine_digit_words bases modulus hmod hcop
    (A := α.num) (Rat.num_pos.mpr hα) (B := α.den) α.den_pos β
  rw [rationalAffinePolynomial_eval_eq] at h
  exact h

/-- Paper: Main Theorem `master:B` (`thm:integer-words`). For every admissible input
(a real polynomial of degree at least two with positive leading coefficient, or `λ x^c`
with `λ > 0` and nonintegral `c > 1`), distinct bases, moduli coprime to `q_i - 1` and every
word length `ℓ ≥ 1`, the joint word counts at integer and at prime starts have the uniform
main terms with power-saving errors (`Targets.MainConclusion`). The second component is the
rational affine clause with `ℓ = 1`. -/
theorem jointWords :
    (∀ data : MainData, MainConclusion data) ∧
    (∀ (bases : DistinctBases) (modulus : Fin bases.count → ℕ) (_ : ∀ i, 2 ≤ modulus i)
      (_ : ∀ i, Nat.Coprime (modulus i) (bases.base i - 1)) (α : ℚ) (_ : 0 < α) (β : ℝ),
      ∃ (eta C : ℝ) (N₀ : ℕ),
        0 < eta ∧ 0 < C ∧ 2 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          ∀ (word : (i : Fin bases.count) → ZMod (modulus i)),
            |(((Finset.Icc 1 N).filter fun n =>
                nonnegativeArgument (fun x => (α : ℝ) * x + β) n ∧
                ∀ i, (floorDigitSum (bases.base i) (fun x => (α : ℝ) * x + β) n :
                  ZMod (modulus i)) = word i).card : ℝ) -
              (N : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹| ≤
                C * Real.rpow (N : ℝ) (1 - eta) ∧
            |(((Finset.Icc 1 N).filter fun n =>
                Nat.Prime n ∧
                nonnegativeArgument (fun x => (α : ℝ) * x + β) n ∧
                ∀ i, (floorDigitSum (bases.base i) (fun x => (α : ℝ) * x + β) n :
                  ZMod (modulus i)) = word i).card : ℝ) -
              (primeCount N : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹| ≤
                C * Real.rpow (N : ℝ) (1 - eta) / Real.log (N : ℝ)) :=
  ⟨MainTheorems.mainTheorem, fun bases modulus hmod hcop α hα β =>
    rationalAffineWords bases modulus hmod hcop α hα β⟩

/-- Paper: Corollary `b:cor-digit-normality`. For every admissible input `F`, base `q ≥ 2`
and modulus `m ≥ 2`, the sequence `s_q(⌊F(n)⌋) mod m` is normal if and only if
`gcd(m, q - 1) = 1`; the same condition is equivalent to uniform word frequencies at prime
starts (letters read at `p, p + 1, …`). In the coprime case every fixed word length has the
power-error counts of `master:B` (one base, `Targets.MainConclusion`). -/
theorem digitSumNormality (input : AdmissibleInput) (q m : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m) :
    letI : NeZero m := ⟨by omega⟩
    (WordNormal (Transfer.digitResidueSequence input.eval q m) ↔ Nat.Coprime m (q - 1)) ∧
    (PrimeWordNormal (Transfer.digitResidueSequence input.eval q m) ↔
      Nat.Coprime m (q - 1)) ∧
    ∀ (hcop : Nat.Coprime m (q - 1)) (length : ℕ) (hlength : 1 ≤ length),
      MainConclusion ((singleMainData input q m hq hm hcop).withWordLength length hlength) := by
  refine ⟨?_, ?_, fun hcop length hlength => MainTheorems.mainTheorem _⟩
  · cases input with
    | polynomial P hP hlead =>
        exact Transfer.polynomial_digit_normality_iff P hP hlead q m hq hm
    | power scale c hscale hc hnonint =>
        exact PowerTransfer.power_digit_normality_iff hscale hc hnonint q m hq hm
  · cases input with
    | polynomial P hP hlead =>
        exact Transfer.polynomial_prime_digit_normality_iff P hP hlead q m hq hm
    | power scale c hscale hc hnonint =>
        exact PowerTransfer.power_prime_digit_normality_iff hscale hc hnonint q m hq hm

/-! ## Word counts of automatic sequences along admissible inputs -/

section Words

open Automata

/-- Paper: Theorem `b:aut-comparison`, the clause on word counts. Let `a` be the output of a
base-`q` automaton read from the least significant digit, with output invariant under high
zero padding, and `F` an admissible input. For every fixed word, the number of starts
`n ≤ N` (or primes `p ≤ N`) at which `a(⌊F(n + j)⌋) = word j` for all `j` differs from the
sum over the same starts of the products of the one-letter measures `ν_{⌊F(n + j)⌋}` by
`O(N^{1-η})` (respectively `O(N^{1-η}/log N)`). Starts with a negative digital argument are
omitted. -/
theorem automaticWordCounts {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {M : Automaton q S} (F : ResetFrame M) (hq : 2 ≤ q) (input : AdmissibleInput)
    (output : S → A) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    {length : ℕ} (word : Fin length → A) :
    ∃ (eta C : ℝ) (threshold : ℕ), 0 < eta ∧ 0 < C ∧ 2 ≤ threshold ∧
      ∀ N : ℕ, threshold ≤ N → ∀ primeStarts : Bool,
        ‖(automaticWordCount (M := M) hq input output word N primeStarts : ℂ) -
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n =>
              (primeStarts = true → Nat.Prime n) ∧ automaticWordDefined input length n),
            ∏ j : Fin length, ((F.paddedWordLaw hq ⟨0, by omega⟩ output
              (lsdDigits hq (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat)).mass
                (word j) : ℂ)‖ ≤
          C * Real.rpow (N : ℝ) (1 - eta) / (if primeStarts then Real.log (N : ℝ) else 1) := by
  have hzero' : ∀ (j : Fin length) (state : S),
      letterIndicator output (word j) (M.step ⟨0, by omega⟩ state) =
        letterIndicator output (word j) state := by
    intro j state
    unfold letterIndicator
    rw [hzero state]
  obtain ⟨saving, constant, threshold, hsaving, hconstant, hthreshold, hbound⟩ :=
    AutomataComparison.allInputs_automaticComparisonConclusion (S := fun _ : Fin length => S)
      (fun _ => F) hq input (fun j => j.val) Fin.val_injective
      (fun j => letterIndicator output (word j))
      (fun j state => norm_letterIndicator_le_one output (word j) state) hzero' 0
  refine ⟨saving, constant, threshold, hsaving, hconstant, hthreshold, fun N hN b => ?_⟩
  have h := hbound N hN 0 (by simp) (fullProgressionCut N) (mainSamplingWeight b)
  rw [fullProgressionCut_indices] at h
  have hlog : (if mainSamplingWeight b = .prime then Real.log (N : ℝ) else 1) =
      (if b then Real.log (N : ℝ) else 1) := by
    cases b <;> simp [mainSamplingWeight]
  rw [hlog] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  rw [automaticWordCount_eq_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp only [Polynomial.eval_zero, e_zero, mul_one]
  by_cases hdefined : automaticWordDefined input length n
  · have hraw : ∀ j : Fin length, 0 ≤ Int.floor (input.eval ((n + j.val : ℕ) : ℝ)) :=
      hdefined
    rw [twice_automaticComparisonSequence (S := fun _ : Fin length => S) (fun _ => F) hq
      input (fun j => j.val) (fun j => letterIndicator output (word j)) n hraw]
    rw [prod_lsd_letterIndicator]
    simp only [stateLaw_letterIndicator F]
    cases b <;> by_cases hprime : Nat.Prime n <;>
      simp [automaticWordWeight, mainSamplingWeight, ArithmeticWeight.value, hdefined,
        hprime, hn0]
  · have hraw : ¬ ∀ j : Fin length, 0 ≤ Int.floor (input.eval ((n + j.val : ℕ) : ℝ)) :=
      hdefined
    simp only [automaticComparisonSequence, ite_eq_right hraw, automaticWordWeight, hdefined,
      and_false, ite_false]
    simp

end Words

/-! ## Orbit theorems on the tuple orbit closure -/

section Tuples

open AutomaticOrbits PisotNumeration

/-- Every finite tuple of automatic sequences has a scalar encoding that is injective on its
finite joint alphabet. -/
theorem exists_injective_encoding {t : ℕ} (pres : Fin t → AutPres) :
    ∃ ι : (Fin t → ℂ) → ℂ, Set.InjOn ι (Set.range (tupleSeq pres)) := by
  have hfin := OrbitIntConv.tupleSeq_range_finite pres
  let s := hfin.toFinset
  let index := s.equivFin
  refine ⟨fun v => if h : v ∈ s then ((index ⟨v, h⟩ : ℕ) : ℂ) else 0, ?_⟩
  intro v hv w hw hvw
  have hv' : v ∈ s := hfin.mem_toFinset.mpr hv
  have hw' : w ∈ s := hfin.mem_toFinset.mpr hw
  simp only [dite_eq_left hv', dite_eq_left hw'] at hvw
  have hval : ((index ⟨v, hv'⟩ : Fin s.card) : ℕ) = (index ⟨w, hw'⟩ : Fin s.card) :=
    Nat.cast_injective hvw
  exact congrArg Subtype.val (index.injective (Fin.ext hval))

/-- Every point of the tuple orbit closure takes its values in the joint alphabet. -/
theorem tupleOrbClosure_apply_mem {t : ℕ} (τ : ℕ → Fin t → ℂ)
    (hfin : (Set.range τ).Finite) {x : ℕ → Fin t → ℂ} (hx : x ∈ tupleOrbClosure τ) (i : ℕ) :
    x i ∈ Set.range τ :=
  closure_minimal (t := {y : ℕ → Fin t → ℂ | y i ∈ Set.range τ})
    (by rintro _ ⟨b, rfl⟩; exact ⟨b + i, rfl⟩)
    (hfin.isClosed.preimage (continuous_apply i)) hx

/-- The tuple orbit closure is invariant under the shift. -/
theorem tupleOrbClosure_shift_mem {t : ℕ} (τ : ℕ → Fin t → ℂ)
    {x : ℕ → Fin t → ℂ} (hx : x ∈ tupleOrbClosure τ) (m : ℕ) :
    (fun i => x (m + i)) ∈ tupleOrbClosure τ := by
  refine map_mem_closure (f := fun (y : ℕ → Fin t → ℂ) (i : ℕ) => y (m + i))
    (continuous_pi fun i => continuous_apply (m + i)) hx ?_
  rintro _ ⟨b, rfl⟩
  refine ⟨b + m, ?_⟩
  funext i
  simp only [Nat.add_assoc]

/-- Transport of an observable from the tuple orbit closure to the orbit closure of an
injective scalar encoding: the encoded observable `F` is continuous if `f` is, takes only
values of `f` at corresponding points, and commutes with the shift. -/
theorem tuple_observable_transport {t : ℕ} (pres : Fin t → AutPres)
    (ι : (Fin t → ℂ) → ℂ) (hι : Set.InjOn ι (Set.range (tupleSeq pres)))
    (f : (ℕ → Fin t → ℂ) → ℂ) :
    ∃ F : (ℕ → ℂ) → ℂ,
      (ContinuousOn f (tupleOrbClosure (tupleSeq pres)) →
        ContinuousOn F (cfOrbClosure fun n => ι (tupleSeq pres n))) ∧
      (∀ y ∈ cfOrbClosure (fun n => ι (tupleSeq pres n)),
        ∃ x ∈ tupleOrbClosure (tupleSeq pres), y = (fun i => ι (x i)) ∧ F y = f x) ∧
      ∀ x ∈ tupleOrbClosure (tupleSeq pres),
        (fun i => ι (x i)) ∈ cfOrbClosure (fun n => ι (tupleSeq pres n)) ∧
        ∀ m : ℕ, F (cfOrbShift m fun i => ι (x i)) = f (fun i => x (m + i)) := by
  obtain ⟨e, he⟩ := autTupleEncoding_holds t pres ι hι
  let F : (ℕ → ℂ) → ℂ := fun y =>
    if h : y ∈ cfOrbClosure (fun n => ι (tupleSeq pres n)) then
      f ((e.symm ⟨y, h⟩ : tupleOrbClosure (tupleSeq pres)) : ℕ → Fin t → ℂ)
    else 0
  have hmem : ∀ x (hx : x ∈ tupleOrbClosure (tupleSeq pres)),
      (fun i => ι (x i)) ∈ cfOrbClosure (fun n => ι (tupleSeq pres n)) := fun x hx => by
    rw [← he ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).2
  have hvalue : ∀ x (hx : x ∈ tupleOrbClosure (tupleSeq pres)),
      F (fun i => ι (x i)) = f x := fun x hx => by
    have hpoint : (⟨fun i => ι (x i), hmem x hx⟩ :
        cfOrbClosure (fun n => ι (tupleSeq pres n))) = e ⟨x, hx⟩ :=
      Subtype.ext (he ⟨x, hx⟩).symm
    simp only [F, dite_eq_left (hmem x hx), hpoint, Homeomorph.symm_apply_apply]
  refine ⟨F, fun hf => ?_, fun y hy => ?_, fun x hx => ⟨hmem x hx, fun m => ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : (cfOrbClosure (fun n => ι (tupleSeq pres n))).domRestrict F =
        fun y => f ((e.symm y : tupleOrbClosure (tupleSeq pres)) : ℕ → Fin t → ℂ) := by
      funext y
      simp only [Set.domRestrict_apply, F, dite_eq_left y.2, Subtype.coe_eta]
    rw [hrestrict]
    exact (continuousOn_iff_continuous_domRestrict.mp hf).comp e.symm.continuous
  · refine ⟨((e.symm ⟨y, hy⟩ : tupleOrbClosure (tupleSeq pres)) : ℕ → Fin t → ℂ),
      (e.symm ⟨y, hy⟩).2, ?_, ?_⟩
    · have h := he (e.symm ⟨y, hy⟩)
      rw [Homeomorph.apply_symm_apply] at h
      exact h
    · simp only [F, dite_eq_left hy]
  · exact hvalue _ (tupleOrbClosure_shift_mem _ hx m)

/-- Paper: Theorem `thm:automatic-orbit`. Let `a = (a_1, …, a_t)` be a finite tuple of
automatic sequences in arbitrary integer bases (no coprimality or independence), `X_a` its
one-sided orbit closure with the shift `T`, and `P` a polynomial mapping the positive
integers to `ℕ₀`. For every continuous `f : X_a → ℂ` and `h ∈ {μ, λ}`,
`sup_{x ∈ X_a} sup_{I ⊆ [1, X]} |∑_{n ∈ I} h(n) f(T^{P(n)} x)| = o(X)`. -/
theorem automaticOrbitTuple {t : ℕ} (pres : Fin t → AutPres)
    (P : Polynomial ℚ) (hP : IntegerValued P) (hpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (w : ArithmeticWeight) (hw : w = .moebius ∨ w = .liouville)
    (f : (ℕ → Fin t → ℂ) → ℂ) (hf : ContinuousOn f (tupleOrbClosure (tupleSeq pres)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ tupleOrbClosure (tupleSeq pres),
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (w.value n : ℂ) *
            f (fun i => x ((intEval P n).toNat + i))‖ ≤ ε * X := by
  obtain ⟨ι, hι⟩ := exists_injective_encoding pres
  obtain ⟨F, hFc, -, hFx⟩ := tuple_observable_transport pres ι hι f
  obtain ⟨X₀, hX₀⟩ := automaticOrbit_holds _ ⟨t, pres, ι, rfl⟩ P hP hpos _ ⟨w, hw, rfl⟩
    F (hFc hf) ε hε
  refine ⟨X₀, fun X hX x hx m₁ m₂ h₁ h₂ => ?_⟩
  have h := hX₀ X hX _ (hFx x hx).1 m₁ m₂ h₁ h₂
  simpa only [(hFx x hx).2] using h

/-- Paper: Corollary `cor:automatic-rate`. For a finite tuple of automatic sequences and `P`
as in `thm:automatic-orbit` there are `κ, η, C > 0` such that for `X ≥ 2`, every observable
`f` on the tuple orbit closure with `|f| ≤ M` and oscillation at most `ω` on cylinders of
length `⌊X^κ⌋`, every point and every interval `[m₁, m₂] ⊆ [1, X]`, the Möbius and Liouville
sums are at most `C M X^{1-η} + X ω`. -/
theorem automaticRateTuple {t : ℕ} (pres : Fin t → AutPres)
    (P : Polynomial ℚ) (hP : IntegerValued P) (hpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) :
    ∃ κ η C : ℝ, 0 < κ ∧ 0 < η ∧ 0 < C ∧
      ∀ X : ℝ, 2 ≤ X → ∀ f : (ℕ → Fin t → ℂ) → ℂ, ∀ M ω : ℝ,
        (∀ x ∈ tupleOrbClosure (tupleSeq pres), ‖f x‖ ≤ M) →
        (∀ x ∈ tupleOrbClosure (tupleSeq pres), ∀ y ∈ tupleOrbClosure (tupleSeq pres),
          (∀ j : ℕ, j < ⌊X ^ κ⌋₊ → x j = y j) → ‖f x - f y‖ ≤ ω) →
        ∀ x ∈ tupleOrbClosure (tupleSeq pres), ∀ w : ArithmeticWeight,
          (w = .moebius ∨ w = .liouville) →
          ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, (w.value n : ℂ) *
                f (fun i => x ((intEval P n).toNat + i))‖ ≤
              C * M * X ^ (1 - η) + X * ω := by
  obtain ⟨ι, hι⟩ := exists_injective_encoding pres
  have hfin := OrbitIntConv.tupleSeq_range_finite pres
  obtain ⟨κ, η, C, hκ, hη, hC, hrate⟩ := automaticRate_holds _ ⟨t, pres, ι, rfl⟩ P hP hpos
  refine ⟨κ, η, C, hκ, hη, hC, fun X hX f M ω hM hω x hx w hw m₁ m₂ h₁ h₂ => ?_⟩
  obtain ⟨F, -, hFrep, hFx⟩ := tuple_observable_transport pres ι hι f
  have hFM : ∀ y ∈ cfOrbClosure (fun n => ι (tupleSeq pres n)), ‖F y‖ ≤ M := by
    intro y hy
    obtain ⟨x', hx', rfl, hF⟩ := hFrep y hy
    rw [hF]
    exact hM x' hx'
  have hFω : ∀ y ∈ cfOrbClosure (fun n => ι (tupleSeq pres n)),
      ∀ y' ∈ cfOrbClosure (fun n => ι (tupleSeq pres n)),
        (∀ j : ℕ, j < ⌊X ^ κ⌋₊ → y j = y' j) → ‖F y - F y'‖ ≤ ω := by
    intro y hy y' hy' hagree
    obtain ⟨x', hx', rfl, hF⟩ := hFrep y hy
    obtain ⟨x'', hx'', rfl, hF'⟩ := hFrep y' hy'
    rw [hF, hF']
    exact hω x' hx' x'' hx'' fun j hj => hι (tupleOrbClosure_apply_mem _ hfin hx' j)
      (tupleOrbClosure_apply_mem _ hfin hx'' j) (hagree j hj)
  have h := hrate X hX F M ω hFM hFω _ (hFx x hx).1 w hw m₁ m₂ h₁ h₂
  simpa only [(hFx x hx).2] using h

/-- Paper: Theorem `b:aperiodic-orbit`, part for automatic tuples. For a finite tuple of
automatic sequences in arbitrary integer bases, every aperiodic bounded multiplicative `u`
(multiplicative on coprime pairs, mean zero on every progression), every `P` mapping the
positive integers to `ℕ₀` and every continuous `f` on the tuple orbit closure,
`sup_{x, I ⊆ [1, X]} |∑_{n ∈ I} u(n) f(T^{P(n)} x)| = o(X)`. -/
theorem aperiodicOrbitTuple {t : ℕ} (pres : Fin t → AutPres)
    (P : Polynomial ℚ) (hP : IntegerValued P) (hpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (u : ℕ → ℂ) (hmul : Morphic.CoprimeMultiplicative u) (hap : Morphic.ProgressionAperiodic u)
    (f : (ℕ → Fin t → ℂ) → ℂ) (hf : ContinuousOn f (tupleOrbClosure (tupleSeq pres)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ tupleOrbClosure (tupleSeq pres),
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * f (fun i => x ((intEval P n).toNat + i))‖ ≤ ε * X := by
  obtain ⟨ι, hι⟩ := exists_injective_encoding pres
  obtain ⟨F, hFc, -, hFx⟩ := tuple_observable_transport pres ι hι f
  obtain ⟨X₀, hX₀⟩ := aperiodicOrbit_holds.1 _ ⟨t, pres, ι, rfl⟩ P hP hpos u hmul hap
    F (hFc hf) ε hε
  refine ⟨X₀, fun X hX x hx m₁ m₂ h₁ h₂ => ?_⟩
  have h := hX₀ X hX _ (hFx x hx).1 m₁ m₂ h₁ h₂
  simpa only [(hFx x hx).2] using h

/-- Paper: Theorem `b:aperiodic-orbit`, both alternatives: (a) finite tuples of automatic
sequences on their tuple orbit closure; (b) a single bounded strongly `q`-multiplicative
sequence (with the disc alphabet; its orbit closure in `ℂ^ℕ`). -/
theorem aperiodicOrbit :
    (∀ (t : ℕ) (pres : Fin t → AutPres) (P : Polynomial ℚ), IntegerValued P →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
      ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
      ∀ f : (ℕ → Fin t → ℂ) → ℂ, ContinuousOn f (tupleOrbClosure (tupleSeq pres)) →
      ∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ tupleOrbClosure (tupleSeq pres),
          ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, u n * f (fun i => x ((intEval P n).toNat + i))‖ ≤
              ε * X) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ g : ℕ → ℂ, Morphic.BoundedSeq g → StronglyQMultiplicative q g →
      CXStmtOrbQual g) :=
  ⟨fun _ pres P hP hpos u hmul hap f hf ε hε =>
    aperiodicOrbitTuple pres P hP hpos u hmul hap f hf ε hε, aperiodicOrbit_holds.2⟩

end Tuples

/-! ## Tools -/

section Tools

open Arithmetic

/-- `1 + log Z ≤ 2 log (2Z)` for `Z ≥ 1`. -/
theorem one_add_log_le_two_log_two_mul {Z : ℝ} (hZ : 1 ≤ Z) :
    1 + Real.log Z ≤ 2 * Real.log (2 * Z) := by
  have hlog : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have htwo := Real.log_two_gt_d9
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith

/-- Paper: Lemma `a:glob-divisor-moments`. For `r ≥ 1` and `Z ≥ 2`, with `d_r(n)` the number
of ordered factorizations of `n` into `r` positive factors,
`∑_{n ≤ Z} d_r(n)/n ≤ (1 + log Z)^r` and `∑_{n ≤ Z} d_r(n)^2 ≤ Z (1 + log Z)^{r^2 - 1}`;
in particular `∑_{n ≤ Z} d_2(n)^2 ≤ 8 Z log^3 (2Z)`. -/
theorem divisorMoments (r : ℕ) (hr : 1 ≤ r) (Z : ℝ) (hZ : 2 ≤ Z) :
    (∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (divisorCount r n : ℝ) / (n : ℝ)) ≤ (1 + Real.log Z) ^ r ∧
    (∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (divisorCount r n : ℝ) ^ 2) ≤
      Z * (1 + Real.log Z) ^ (r ^ 2 - 1) ∧
    (∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (divisorCount 2 n : ℝ) ^ 2) ≤ 8 * Z * Real.log (2 * Z) ^ 3 := by
  refine ⟨divisor_harmonic_moment r Z hZ, divisor_square_moment r hr Z hZ, ?_⟩
  have h := divisor_square_moment 2 (by norm_num) Z hZ
  have hexp : (2 : ℕ) ^ 2 - 1 = 3 := by norm_num
  rw [hexp] at h
  have hbase : 0 ≤ 1 + Real.log Z := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Z)
    linarith
  have hcube : (1 + Real.log Z) ^ 3 ≤ (2 * Real.log (2 * Z)) ^ 3 :=
    pow_le_pow_left₀ hbase (one_add_log_le_two_log_two_mul (by linarith)) 3
  calc _ ≤ Z * (1 + Real.log Z) ^ 3 := h
    _ ≤ Z * (2 * Real.log (2 * Z)) ^ 3 := mul_le_mul_of_nonneg_left hcube (by linarith)
    _ = 8 * Z * Real.log (2 * Z) ^ 3 := by ring

/-- Paper: Lemma `a:l2-bilinear`. Let `M, Y ≥ 1`, `E ≥ 0`, `C > 0`, rows the integers in
`[M, 2M)`, columns those in `[Y, 2Y)`, and `I` any set of integers (the product cutoff).
If the row-pair correlations over the actual common cutoffs
`J(m₁, m₂) = {n : m₁ n ∈ I, m₂ n ∈ I}` satisfy
`∑_{m₁, m₂} |∑_{n ∈ J(m₁, m₂)} f(m₁ n) conj f(m₂ n)| ≤ C M² Y E²`, then for `|a_m| ≤ 1` and
arbitrary `b_n`,
`|∑_{m, n, mn ∈ I} a_m b_n f(mn)| ≤ C^{1/2} M Y^{1/2} E (∑_n |b_n|²)^{1/2}`. -/
theorem l2Bilinear (f : ℕ → ℂ) (I : Set ℕ) (C M Y E : ℝ) (hC : 0 < C) (hM : 1 ≤ M)
    (hY : 1 ≤ Y) (hE : 0 ≤ E) (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hcorrelation :
      (∑ m₁ ∈ Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊, ∑ m₂ ∈ Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊,
        ‖∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter (fun n => m₁ * n ∈ I ∧ m₂ * n ∈ I),
          f (m₁ * n) * conj (f (m₂ * n))‖) ≤ C * M ^ 2 * Y * E ^ 2) :
    ‖∑ m ∈ Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊,
        ∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter (fun n => m * n ∈ I),
          a m * b n * f (m * n)‖ ≤
      Real.sqrt C * M * Real.sqrt Y * E *
        Real.sqrt (∑ n ∈ Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, ‖b n‖ ^ 2) := by
  have h := bilinear_l2_normalization (Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊) (Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊)
    (productCutoffKernel f I) a b C M Y E hC.le (by linarith) (by linarith) hE
    (fun m _ => ha m) (by simpa only [productCutoff_correlation] using hcorrelation)
  have hsum : (∑ m ∈ Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊,
      ∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter (fun n => m * n ∈ I), a m * b n * f (m * n)) =
      ∑ m ∈ Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊, ∑ n ∈ Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊,
        a m * b n * productCutoffKernel f I m n := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    unfold productCutoffKernel
    split_ifs <;> simp
  rw [hsum]
  exact h

/-- Paper: Lemma `a:classical-rational-sum`. There is an absolute constant `C` such that for
integers `a`, `r ≥ 2` with `gcd(a, r) = 1`, every real `α` with `|α - a/r| ≤ r^{-2}` and all
`Y, Z ≥ 1`, `∑_{0 ≤ v ≤ Z} V_Y(v α) ≤ C (Z/r + 1)(Y + r log(2r))`, where
`V_Y(x) = min(Y, ‖x‖^{-1})` with the value `Y` at integers (`GRH.linearMinorKernel`). -/
theorem rationalApproximationSum :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℤ) (r : ℕ), 2 ≤ r → Nat.Coprime a.natAbs r →
      ∀ α : ℝ, |α - (a : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2 →
      ∀ Y Z : ℝ, 1 ≤ Y → 1 ≤ Z →
        (∑ v ∈ Finset.Icc 0 ⌊Z⌋₊, GRH.linearMinorKernel Y (α * (v : ℝ))) ≤
          C * (Z / r + 1) * (Y + r * Real.log (2 * r)) := by
  refine ⟨48, by norm_num, ?_⟩
  intro a r hr hcop α hα Y Z hY hZ
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hden : ((a : ℚ) / (r : ℚ)).den = r := by
    have h := Rat.den_div_eq_of_coprime (a := a) (b := (r : ℤ))
      (by exact_mod_cast (by omega : 0 < r)) (by simpa only [Int.natAbs_natCast] using hcop)
    rw [Int.cast_natCast] at h
    exact_mod_cast h
  have hcast : (((a : ℚ) / (r : ℚ) : ℚ) : ℝ) = (a : ℝ) / (r : ℝ) := by push_cast; rfl
  have h := GRH.rational_linear_kernel_sum_le ((a : ℚ) / (r : ℚ)) (by rw [hden]; exact hr) α
    (by rw [hcast, hden]; exact hα) Y (by linarith) (Finset.Icc 0 ⌊Z⌋₊) ⌊Z⌋₊
    (fun n hn => (Finset.mem_Icc.mp hn).2)
  rw [hden] at h
  set k : ℕ := ⌊Z⌋₊ / (r / 2) with hk
  have hkZ : (k : ℝ) * ((r / 2 : ℕ) : ℝ) ≤ Z := by
    have hdiv : k * (r / 2) ≤ ⌊Z⌋₊ := Nat.div_mul_le_self _ _
    have hfloor : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le (by linarith)
    calc (k : ℝ) * ((r / 2 : ℕ) : ℝ) = ((k * (r / 2) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hdiv
      _ ≤ Z := hfloor
  have hr3 : (r : ℝ) ≤ 3 * ((r / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ 3 * (r / 2))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkr : (k : ℝ) ≤ 3 * Z / r := by
    rw [le_div_iff₀ hrpos]
    nlinarith
  have hfirst : ((k + 1 : ℕ) : ℝ) ≤ 3 * (Z / r + 1) := by
    push_cast
    have : 3 * Z / r = 3 * (Z / r) := by ring
    linarith
  have hlog : 1 + Real.log r ≤ 2 * Real.log (2 * r) :=
    one_add_log_le_two_log_two_mul (by exact_mod_cast (by omega : 1 ≤ r))
  have hsecond : 4 * Y + 8 * (r : ℝ) * (1 + Real.log r) ≤ 16 * (Y + r * Real.log (2 * r)) := by
    nlinarith
  have hsecond0 : 0 ≤ 4 * Y + 8 * (r : ℝ) * (1 + Real.log r) := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r) : (1 : ℝ) ≤ r)
    positivity
  calc _ ≤ ((k + 1 : ℕ) : ℝ) * (4 * Y + 8 * (r : ℝ) * (1 + Real.log r)) := h
    _ ≤ (3 * (Z / r + 1)) * (16 * (Y + r * Real.log (2 * r))) :=
        mul_le_mul hfirst hsecond hsecond0 (by positivity)
    _ = 48 * (Z / r + 1) * (Y + r * Real.log (2 * r)) := by ring

end Tools

/-! ## Cell substitution at the local stage -/

section Cells

open Automata AutomaticOrbits Local Parameters

/-- Paper: Lemma `b:z1-cells`, centred retained entries. Fix the local data of Theorem
`b:local-window` (`Targets.LocalFixed`) and a family of automata whose base at the reference
label is the base of the selected automaton. There are `ζ, C > 0` such that for all large
scales, every grid and every table of cell functions of modulus at most one on the full
windows, whose retained windows carry ordinary or centred window entries of that automaton
with a genuine image history and a centred entry at the reference label, and every local
datum satisfying the hypotheses of `b:local-window`, the cell form of the conclusion of
`b:local-window`, weighted by any data coefficients of modulus at most one, is at most
`C Q^{-ζ}`. -/
theorem centredCellSubstitution {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
    {S : Fin t → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    {M : ∀ a, Automaton (q a) (S a)} (F : ∀ a, ResetFrame (M a))
    {shape : LocalShape} (fixed : LocalFixed shape) (c : Fin t)
    (hbase : shape.base fixed.reference.2.1 = q c) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (table : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
          v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
        (∀ label ∈ fixed.retained,
          ∃ (incoming outgoing : Automaton.ImageState (S := S c)) (centered : Bool),
            (M c).HasImageHistory incoming ∧ (label = fixed.reference → centered = true) ∧
            ∀ value, table ⟨label, grid.retainedHeight⟩ value =
              (F c).windowEntryTable (hq c) centered 0 incoming outgoing
                (automaticWindowLength fixed (q c) N) value) →
        ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
        ∀ amplitude : Fin count → ℂ, (∀ i, ‖amplitude i‖ ≤ 1) →
          originalCellContractionQuantity fixed (localEpsilon fixed) N table data amplitude ≤
            constant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain) := by
  obtain ⟨saving, retainedConstant, hsaving, hretainedConstant, hretained⟩ :=
    cmp_exists_eventual_retained_test hq F fixed c hbase
  obtain ⟨gain, constant, hgain, hconstant, hcontraction⟩ :=
    exists_original_cell_contraction_bounded_all_degrees fixed saving retainedConstant hsaving
      hretainedConstant.le
  refine ⟨gain, constant, hgain, hconstant, ?_⟩
  filter_upwards [hretained, hcontraction] with N hN hN' grid table hbound hcells count data
    hdata amplitude hamplitude
  exact hN' grid table hbound (hN grid _ hcells) count data hdata amplitude hamplitude

end Cells

end GelfondSarnak.PaperInteger
