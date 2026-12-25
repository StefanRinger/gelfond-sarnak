import GelfondSarnak.AutomaticOrbits.DilationTwoBound
import GelfondSarnak.Local.ConclusionQuantifiers

/-!
# The case "two or more positive-degree terms" (`F1`)

Paper, `appendices/integer-fixed.tex`, proof of Proposition `b:fixed-dilation-correlation`,
paragraph "Two or more positive-degree terms": two groups `m₁ = p'`, `m₂ = p`,
models `P(m_i(n+z)) + b_a`, the retained label `(2,*)`, the ordinary local window theorem
`b:local-window` with one readout per window.

* Product part: `DilSepTranslationStatement` (the normalized correlation on every positive
  interval has a `CmpTranslation`), and `dilProductBlock_separated_of_translation`, which gives
  the block statement with `cmp_translation_power_bound`.
* Scalar part: a single active digit character is literally the signed window product of
  `b:local-window` (`b:def-window-product`, sign `(-1)^{i-1}` in group `i`), so the local theorem
  with digit weights (`Local.local_theorem`, `LocalConclusionAtEpsilon`) applies directly.
  `DilWeightTranslation` packages finitely many verified configurations with the weight `w` in
  every label; `dilWeight_translation_power_bound` is the bookkeeping, and
  `DilSepScalarTranslationStatement` is the preparation.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-! ## Product part -/

/-- Paper: `integer-fixed.tex`, "Two or more positive-degree terms": the preparation of the
product part. For primes `p > p' > p₀` there are fixed multi-base templates and translation
parameters such that for every large `X` the normalized correlation
`X⁻¹ Σ_{n∈[m₁,m₂]} 𝓑(pn) conj 𝓑(p'n) e(θn)` on every interval on which all input arguments are
nonnegative, divided by `4`, has a `CmpTranslation` (verified configurations with the tests
(i)–(iv), exact cell expansions, retained test). The factor `1/4` comes from the two terminal
difference rows `(A - V)/2` of the boundary-state expansion. -/
def DilSepTranslationStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
    ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
      (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (sel : Fin t),
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      DilSeparated P → ∀ B₀ : ℝ, 0 < B₀ →
    ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
      ∃ (templateCount : ℕ) (templates : Fin templateCount → CmpTemplate)
        (parameters : CmpParameters) (X₀ : ℝ),
        ∀ X : ℝ, X₀ ≤ X → 2 ≤ X →
          ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
          ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
          (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
          ∀ structured : Fin t → Bool, ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            (∀ n ∈ Finset.Icc m₁ m₂, DilPositive P b p p' n) →
            Nonempty (CmpTranslation templates parameters X
              ((4 : ℂ)⁻¹ * ((X : ℂ)⁻¹ *
                ∑ n ∈ Finset.Icc m₁ m₂, dilTerm hq F sel structured o P b p p' θ n)))

/-- The product block statement for `F1` from its preparation and `cmp_translation_power_bound`
("Lemma `b:z1-cells` applies with the selected centred entry, proving a power bound in this
case"). -/
theorem dilProductBlock_separated_of_translation (h : DilSepTranslationStatement) :
    DilProductBlockStatement DilSeparated := by
  intro t q hq hind S _ _ M F sel P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨p₀, hprep⟩ := h t q hq hind S M F sel P hPint hdeg hlc hc B₀ hB₀
  refine ⟨p₀, fun p p' hp hp' h1 h2 => ?_⟩
  obtain ⟨templateCount, templates, parameters, X₀, htr⟩ := hprep p p' hp hp' h1 h2
  obtain ⟨gain, constant, threshold, hgain, _, hthreshold, hbound⟩ :=
    cmp_translation_power_bound templates parameters
  refine ⟨gain, 4 * constant, max X₀ threshold, hgain, ?_⟩
  intro X hX hX2 b hb o ho hzero structured θ m₁ m₂ hm₁ hm₂ hpos
  obtain ⟨tr⟩ := htr X ((le_max_left _ _).trans hX) hX2 b hb o ho hzero structured θ m₁ m₂
    hm₁ hm₂ hpos
  exact dil_norm_of_quarter (by linarith)
    (hbound X ((le_max_right _ _).trans hX) _ tr)

/-! ## Scalar part: translations into the local theorem with digit weights -/

/-- A fixed local configuration type for the digit-weight local theorem, with its admissible
`ε`. -/
structure DilWeightTemplate where
  shape : LocalShape
  fixed : LocalFixed shape
  epsilon : ℝ

/-- A verified configuration of `b:local-window` at one scale (all four tests). -/
structure DilWeightConfiguration (template : DilWeightTemplate) (X scalePower : ℝ) where
  scale : ℝ
  scale_ge_two : 2 ≤ scale
  scale_lower : X ^ scalePower ≤ scale
  grid : LocalGrid template.fixed template.epsilon scale
  count : ℕ
  data : LocalData template.shape count
  tests : LocalHypotheses grid data

/-- Paper: `b:local-window` for "a single active scalar digit character": finitely many
verified configurations whose data means of the signed window products with the digit weight `w`
in every label approximate the source, up to the already estimated translation error. -/
structure DilWeightTranslation {templateCount : ℕ} (templates : Fin templateCount → DilWeightTemplate)
    (wt : ℕ → ℝ) (parameters : CmpParameters) (X : ℝ) (source : ℂ) where
  pieceCount : ℕ
  pieceCount_le : pieceCount ≤ parameters.configurationCap
  templateIndex : Fin pieceCount → Fin templateCount
  configuration : ∀ piece,
    DilWeightConfiguration (templates (templateIndex piece)) X parameters.scalePower
  translation_error :
    ‖source - ∑ piece, ∑ index, ((configuration piece).data.mass index : ℂ) *
        localInnerMean (templates (templateIndex piece)).fixed
          (templates (templateIndex piece)).epsilon (configuration piece).scale
          (fun _ _ => wt) ((configuration piece).data.datum index)‖ ≤
      parameters.constant * X ^ (-parameters.errorPower)

/-- The bookkeeping for digit-weight translations: a power saving from the local theorem at the
admissible `ε` of each template, for a weight that is active in the reference base of every
template. -/
theorem dilWeight_translation_power_bound {templateCount : ℕ}
    (templates : Fin templateCount → DilWeightTemplate)
    (hlocal : ∀ i, LocalConclusionAtEpsilon (templates i).fixed (templates i).epsilon)
    (wt : ℕ → ℝ) (hw0 : wt 0 = 0)
    (hact : ∀ i, 0 < carryDefect ((templates i).shape.base (templates i).fixed.reference.2.1) wt)
    (parameters : CmpParameters) :
    ∃ gain constant threshold : ℝ, 0 < gain ∧ 0 < constant ∧ 1 ≤ threshold ∧
      ∀ X : ℝ, threshold ≤ X → ∀ source : ℂ,
        DilWeightTranslation templates wt parameters X source →
          ‖source‖ ≤ constant * X ^ (-gain) := by
  choose cAt CAt N₀At hepsAt hcAt hCAt hN₀At hlocAt using hlocal
  have hradix (i : Fin templateCount) := dil_radix_lower (hepsAt i)
    ((templates i).shape.base_ge_two (templates i).fixed.reference.2.1)
  obtain ⟨localThreshold, hlocalThreshold⟩ :=
    eventually_atTop.mp ((eventually_all.mpr hradix).and
      ((eventually_all.mpr (fun i => eventually_ge_atTop ((N₀At i : ℕ) : ℝ))).and
        (eventually_ge_atTop (1 : ℝ))))
  have hthreshold := (tendsto_rpow_atTop parameters.scalePower_pos).eventually
    (eventually_ge_atTop localThreshold)
  obtain ⟨outerThreshold, houterThreshold⟩ := eventually_atTop.mp hthreshold
  let gainOf : Fin templateCount → ℝ := fun i => (templates i).epsilon / 2 *
    (cAt i * carryDefect ((templates i).shape.base (templates i).fixed.reference.2.1) wt)
  let gain := parameters.scalePower * finiteStageGain gainOf
  let localConstant := 1 + ∑ i, CAt i
  let constant := (parameters.configurationCap : ℝ) * localConstant + parameters.constant
  let threshold := max 1 outerThreshold
  have hgainOf : ∀ i, 0 < gainOf i := fun i =>
    mul_pos (div_pos (hepsAt i) (by norm_num)) (mul_pos (hcAt i) (hact i))
  have hgain : 0 < gain :=
    mul_pos parameters.scalePower_pos (finiteStageGain_pos gainOf hgainOf)
  have hlocalConstant : 0 < localConstant := by
    have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hCAt i).le)
    dsimp only [localConstant]
    linarith
  have hconstant : 0 < constant := by
    have hnonneg := mul_nonneg (Nat.cast_nonneg parameters.configurationCap) hlocalConstant.le
    dsimp only [constant]
    linarith [parameters.constant_ge_one]
  refine ⟨min gain parameters.errorPower, constant, threshold,
    lt_min hgain parameters.errorPower_pos, hconstant, le_max_left _ _, ?_⟩
  intro X hX source translation
  have hXone : 1 ≤ X := (le_max_left 1 outerThreshold).trans hX
  have hXpositive : 0 < X := zero_lt_one.trans_le hXone
  have hXouter : outerThreshold ≤ X := (le_max_right 1 outerThreshold).trans hX
  have hpieces : ∀ piece, ‖∑ index, ((translation.configuration piece).data.mass index : ℂ) *
        localInnerMean (templates (translation.templateIndex piece)).fixed
          (templates (translation.templateIndex piece)).epsilon
          (translation.configuration piece).scale
          (fun _ _ => wt) ((translation.configuration piece).data.datum index)‖ ≤
      localConstant * X ^ (-gain) := by
    intro piece
    let configuration := translation.configuration piece
    let index := translation.templateIndex piece
    have hscale : localThreshold ≤ configuration.scale :=
      (houterThreshold X hXouter).trans configuration.scale_lower
    obtain ⟨hrad, hN₀, _⟩ := hlocalThreshold configuration.scale hscale
    have hscalePos : 0 < configuration.scale := by linarith [configuration.scale_ge_two]
    have hest := (hlocAt index configuration.scale (hN₀ index)).2 configuration.grid
      (fun _ _ => wt) (fun _ _ => hw0) configuration.count configuration.data
      configuration.tests (fun _ => 1) (fun _ => by simp)
    have hsum_le : ‖∑ i, (configuration.data.mass i : ℂ) *
        localInnerMean (templates index).fixed (templates index).epsilon configuration.scale
          (fun _ _ => wt) (configuration.data.datum i)‖ ≤
        localContractionQuantity (templates index).fixed (templates index).epsilon
          configuration.scale (fun _ _ => wt) configuration.data (fun _ => 1) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      unfold localContractionQuantity
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (configuration.data.mass_nonneg i), one_mul]
    have hconstantIndex : CAt index ≤ localConstant := by
      have hsingle := Finset.single_le_sum
        (fun i (_ : i ∈ Finset.univ) => (hCAt i).le) (Finset.mem_univ index)
      dsimp only [localConstant]
      linarith
    have hgainIndex : gain ≤ parameters.scalePower * gainOf index :=
      mul_le_mul_of_nonneg_left (finiteStageGain_le gainOf index)
        parameters.scalePower_pos.le
    set Γ := carryDefect ((templates index).shape.base (templates index).fixed.reference.2.1) wt
    have hQ := hrad index
    have hQpow : Real.rpow (localRadix (templates index).fixed (templates index).epsilon
          configuration.scale : ℝ) (-cAt index * Γ) ≤
        X ^ (-(parameters.scalePower * gainOf index)) := by
      have hneg : -cAt index * Γ ≤ 0 := by
        have := mul_pos (hcAt index) (hact index); linarith
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hscalePos _) hQ hneg
      rw [← Real.rpow_mul hscalePos.le] at h1
      have h3 := powerSaving_of_inner_lower (c := gainOf index) (defect := 1) hXpositive
        configuration.scale_lower (hgainOf index).le zero_le_one
      refine (show _ = _ from rfl).le.trans (h1.trans ?_)
      convert h3 using 2 <;> simp only [gainOf, Γ] <;> ring
    have hpower : X ^ (-(parameters.scalePower * gainOf index)) ≤ X ^ (-gain) :=
      Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg hgainIndex)
    refine hsum_le.trans (hest.trans ?_)
    exact mul_le_mul hconstantIndex (hQpow.trans hpower)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlocalConstant.le
  have hsum : ‖∑ piece, ∑ index, ((translation.configuration piece).data.mass index : ℂ) *
        localInnerMean (templates (translation.templateIndex piece)).fixed
          (templates (translation.templateIndex piece)).epsilon
          (translation.configuration piece).scale
          (fun _ _ => wt) ((translation.configuration piece).data.datum index)‖ ≤
      (parameters.configurationCap : ℝ) * localConstant * X ^ (-gain) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _piece : Fin translation.pieceCount, localConstant * X ^ (-gain) :=
          Finset.sum_le_sum (fun piece _ => hpieces piece)
      _ = (translation.pieceCount : ℝ) * (localConstant * X ^ (-gain)) := by simp
      _ ≤ (parameters.configurationCap : ℝ) * (localConstant * X ^ (-gain)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast translation.pieceCount_le)
            (mul_nonneg hlocalConstant.le (Real.rpow_nonneg hXpositive.le _))
      _ = _ := by ring
  have hmin1 : X ^ (-gain) ≤ X ^ (-(min gain parameters.errorPower)) :=
    Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg (min_le_left _ _))
  have hmin2 : X ^ (-parameters.errorPower) ≤ X ^ (-(min gain parameters.errorPower)) :=
    Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg (min_le_right _ _))
  have htri := norm_add_le (source - ∑ piece, ∑ index,
      ((translation.configuration piece).data.mass index : ℂ) *
        localInnerMean (templates (translation.templateIndex piece)).fixed
          (templates (translation.templateIndex piece)).epsilon
          (translation.configuration piece).scale
          (fun _ _ => wt) ((translation.configuration piece).data.datum index))
    (∑ piece, ∑ index, ((translation.configuration piece).data.mass index : ℂ) *
        localInnerMean (templates (translation.templateIndex piece)).fixed
          (templates (translation.templateIndex piece)).epsilon
          (translation.configuration piece).scale
          (fun _ _ => wt) ((translation.configuration piece).data.datum index))
  rw [sub_add_cancel] at htri
  have herr := translation.translation_error
  have hc1 : parameters.constant * X ^ (-parameters.errorPower) ≤
      parameters.constant * X ^ (-(min gain parameters.errorPower)) :=
    mul_le_mul_of_nonneg_left hmin2 (zero_le_one.trans parameters.constant_ge_one)
  have hc2 : (parameters.configurationCap : ℝ) * localConstant * X ^ (-gain) ≤
      (parameters.configurationCap : ℝ) * localConstant *
        X ^ (-(min gain parameters.errorPower)) :=
    mul_le_mul_of_nonneg_left hmin1 (mul_nonneg (Nat.cast_nonneg _) hlocalConstant.le)
  calc ‖source‖ ≤ _ := htri
    _ ≤ parameters.constant * X ^ (-(min gain parameters.errorPower)) +
        (parameters.configurationCap : ℝ) * localConstant *
          X ^ (-(min gain parameters.errorPower)) := by linarith
    _ = constant * X ^ (-(min gain parameters.errorPower)) := by
        dsimp only [constant]; ring

/-- Paper: `integer-fixed.tex`, "Two or more positive-degree terms", for "a single active
scalar digit character in place of this product": the preparation of the scalar part. The
templates carry an admissible `ε` of the digit-weight local theorem
(`Local.exists_local_epsilon_le_cap`), with reference base `q`. The window product of
`b:local-window` conjugates the last group (sign `(-1)^{i-1}`), which carries the multiplier `p`
and the reference label `(2,*)`; hence the translated scalar is the conjugate of the
normalized correlation. -/
def DilSepScalarTranslationStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ wt : ℕ → ℝ, wt 0 = 0 → 0 < carryDefect q wt →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      DilSeparated P → ∀ B₀ : ℝ, 0 < B₀ →
    ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
      ∃ (templateCount : ℕ) (templates : Fin templateCount → DilWeightTemplate)
        (parameters : CmpParameters) (X₀ : ℝ),
        (∀ i, LocalConclusionAtEpsilon (templates i).fixed (templates i).epsilon ∧
          (templates i).shape.base (templates i).fixed.reference.2.1 = q) ∧
        ∀ X : ℝ, X₀ ≤ X → 2 ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ →
          ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            (∀ n ∈ Finset.Icc m₁ m₂, 0 ≤ intEval P (p * n) + b ∧
              0 ≤ intEval P (p' * n) + b) →
            Nonempty (DilWeightTranslation templates wt parameters X
              (conj ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, dilScalarTerm q wt P b p p' θ n)))

/-- The scalar block statement for `F1` from its preparation and the digit-weight local
theorem. -/
theorem dilScalarBlock_separated_of_translation (h : DilSepScalarTranslationStatement) :
    DilScalarBlockStatement DilSeparated := by
  intro q hq wt hw0 hact P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨p₀, hprep⟩ := h q hq wt hw0 hact P hPint hdeg hlc hc B₀ hB₀
  refine ⟨p₀, fun p p' hp hp' h1 h2 => ?_⟩
  obtain ⟨templateCount, templates, parameters, X₀, htemp, htr⟩ := hprep p p' hp hp' h1 h2
  obtain ⟨gain, constant, threshold, hgain, _, hthreshold, hbound⟩ :=
    dilWeight_translation_power_bound templates (fun i => (htemp i).1) wt hw0
      (fun i => by rw [(htemp i).2]; exact hact) parameters
  refine ⟨gain, constant, max X₀ threshold, hgain, ?_⟩
  intro X hX hX2 b hb θ m₁ m₂ hm₁ hm₂ hpos
  obtain ⟨tr⟩ := htr X ((le_max_left _ _).trans hX) hX2 b hb θ m₁ m₂ hm₁ hm₂ hpos
  have hconj := hbound X ((le_max_right _ _).trans hX) _ tr
  rw [Complex.norm_conj] at hconj
  exact dil_norm_of_normalized (by linarith) hconj

end GelfondSarnak.AutomaticOrbits
