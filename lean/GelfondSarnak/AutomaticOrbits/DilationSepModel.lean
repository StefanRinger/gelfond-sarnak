import GelfondSarnak.AutomaticOrbits.DilationSep
import GelfondSarnak.AutomaticOrbits.CompareModels

/-!
# Case `F1`, from local models of the inputs to translations

Paper, `appendices/integer-fixed.tex`, proof of `b:fixed-dilation-correlation`: "Translate
and average exactly as in §`b:comparison-reduction` with `m_i ∈ {p,p'}` fixed and normalization
`Y = X`. Use the original product of all padded windows as periodic extension in the input value
of each machine on a piece where all arguments are nonnegative. […] The boundary-state expansion
is the one in §`b:comparison-reduction`, using the centred entry at the selected height in the
factor with multiplier `p`. All entries in the other group can be ordinary even for `C` by using
its terminal difference row."

Paragraph "Two or more positive-degree terms": `g = 2`, `m₁ = p'`, `m₂ = p`, models
`P(m_i(n+z)) + b_a`, retained label `(2,*)` only.

* `DilSepShape`: the label structure of the `F1` models (two groups, one label per base, the
  bases of the shape enumerate the machines, reference `(2,*)`, retained set `{(2,*)}`).
* `dilSepInput`: the model inputs `P(m_g w) + b_a` at an integer point `w`.
* `cmpPeriodicValue_dilSep_eq`: on a piece where all arguments are nonnegative and inside the
  full window ranges, the periodically extended product of all label rows is
  `𝓑(pn) conj 𝓑(p'n) e(θn) / 4` (the two terminal difference rows carry the factor `1/2`).
* `DilSepModelStatement`: the arithmetic preparation (local models of the inputs, with the
  translation estimate and the range condition), independent of the automata.
* `dilSepTranslation_of_model`: the preparation gives `DilSepTranslationStatement`, with the
  automatic substitution (`cmpAutomaticSubstitution`) and retained test
  (`cmp_eventually_retained_terms`).
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-- Paper, `F1`: the label structure of the models. Group `1` (the last group) carries the
multiplier `p` and the reference label `(2,*)`, group `0` carries `p'`; every base of the shape
has one position, and the bases of the shape enumerate the machines. -/
structure DilSepShape (template : CmpTemplate) {t : ℕ} (q : Fin t → ℕ) (sel : Fin t) where
  mach : Fin template.shape.baseCount → Fin t
  mach_bijective : Function.Bijective mach
  base_eq : ∀ a, template.shape.base a = q (mach a)
  groups_eq : template.shape.groups = 2
  positionCount_eq : ∀ a, template.shape.positionCount a = 1
  reference_mach : mach template.fixed.reference.2.1 = sel
  retained_eq : template.fixed.retained = {template.fixed.reference}

/-- The multiplier of a label: `p` in the last group, `p'` in the first. -/
def dilSepMultiplier {shape : LocalShape} (p p' : ℕ) (label : LocalLabel shape) : ℕ :=
  if label.1.val = 1 then p else p'

/-- The model input `P(m_g w) + b_a` of a label at an integer point `w`. -/
def dilSepInput {template : CmpTemplate} {t : ℕ} {q : Fin t → ℕ} {sel : Fin t}
    (labels : DilSepShape template q sel) (P : Polynomial ℚ) (b : Fin t → ℤ) (p p' : ℕ)
    (label : LocalLabel template.shape) (w : ℤ) : ℝ :=
  (dilShiftPoly P (dilSepMultiplier p p' label) (b (labels.mach label.2.1))).eval (w : ℝ)

/-- The row kind of a label: the terminal difference row at the distinguished base, otherwise
the ordinary or the finite-state row. -/
def dilSepKind {template : CmpTemplate} {t : ℕ} {q : Fin t → ℕ} {sel : Fin t}
    (labels : DilSepShape template q sel) (structured : Fin t → Bool)
    (label : LocalLabel template.shape) : ComparisonRowKind :=
  if labels.mach label.2.1 = sel then .balanced
  else if structured (labels.mach label.2.1) then .structured else .original

/-- The conjugation parity of a label: the group of `p'` is conjugated. -/
def dilSepParity {shape : LocalShape} (label : LocalLabel shape) : ℕ :=
  if label.1.val = 1 then 0 else 1

/-- The periodic natural input of an integer inside the window range is the integer. -/
theorem cmpPeriodicNat_intCast {Q r : ℕ} {v : ℤ} (hv : 0 ≤ v) (hlt : v < (Q : ℤ) ^ r) :
    cmpPeriodicNat Q r (v : ℝ) = v.toNat := by
  unfold cmpPeriodicNat
  rw [Int.floor_intCast, Int.emod_eq_of_lt hv hlt]

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
  {S : Fin t → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
  {M : ∀ a, Automaton (q a) (S a)} (F : ∀ a, ResetFrame (M a))

/-- The rows of one dilation, multiplied over all machines, are half of `𝓑` at a nonnegative
argument. -/
theorem dil_rows_prod_eq_half (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (P : Polynomial ℚ) (b : Fin t → ℤ) (m : ℕ) (hpos : ∀ a, 0 ≤ intEval P m + b a) :
    (∏ c : Fin t, cmpRow hq F o c
        (if c = sel then .balanced else if structured c then .structured else .original)
        (intEval P m + b c).toNat) =
      fdProduct hq F sel structured o P b m / 2 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ sel), ite_eq_left rfl, cmpRow_balanced]
  unfold fdProduct
  rw [ite_eq_left hpos]
  have hrest : (∏ c ∈ Finset.univ.erase sel, cmpRow hq F o c
        (if c = sel then .balanced else if structured c then .structured else .original)
        (intEval P m + b c).toNat) =
      ∏ a ∈ Finset.univ.erase sel,
        (if structured a then autStructuredMean (F a) (hq a) (o a) (intEval P m + b a).toNat
          else (M a).lsdOutput (hq a) (o a) (intEval P m + b a).toNat) := by
    apply Finset.prod_congr rfl
    intro c hc
    rw [ite_eq_right (Finset.ne_of_mem_erase hc)]
    by_cases hs : structured c
    · rw [ite_eq_left hs, ite_eq_left hs, cmpRow_structured]
    · rw [ite_eq_right hs, ite_eq_right hs, cmpRow_original]
  rw [hrest]
  ring

/-- Paper: "Use the original product of all padded windows as periodic extension in the input
value of each machine on a piece where all arguments are nonnegative." On such a piece, inside the
full window ranges, the periodically extended product of all label rows with the twist is
`𝓑(pn) conj 𝓑(p'n) e(θn) / 4`. -/
theorem cmpPeriodicValue_dilSep_eq {template : CmpTemplate} {sel : Fin t}
    (labels : DilSepShape template q sel) (N : ℝ) (structured : Fin t → Bool)
    (o : ∀ a, S a → ℂ) {P : Polynomial ℚ} (hP : IntegerValued P) (b : Fin t → ℤ) (p p' : ℕ)
    (θ : ℝ) (n : ℕ) (hpos : DilPositive P b p p' n)
    (hrange : ∀ label, dilSepInput labels P b p p' label n <
      (localBaseRadix template.fixed (localEpsilon template.fixed) N label.2.1 : ℝ) ^
        localUpperHeight template.fixed (localEpsilon template.fixed) N label.2.1) :
    cmpPeriodicValue hq F template.fixed N labels.mach o (dilSepKind labels structured)
        dilSepParity (dilSepInput labels P b p p') (fun w => θ * w) (n : ℤ) =
      dilTerm hq F sel structured o P b p p' θ n / 4 := by
  let kindOf : Fin t → ComparisonRowKind := fun c =>
    if c = sel then .balanced else if structured c then .structured else .original
  let f : ℕ → Fin t → ℂ := fun g c =>
    conjugatePow (if g = 1 then 0 else 1)
      (cmpRow hq F o c (kindOf c) (intEval P ((if g = 1 then p else p') * n) + b c).toNat)
  -- the periodic inputs are the actual nonnegative integer inputs
  have hlabel : ∀ label : LocalLabel template.shape,
      conjugatePow (dilSepParity label)
        (cmpRow hq F o (labels.mach label.2.1) (dilSepKind labels structured label)
          (cmpPeriodicNat (localBaseRadix template.fixed (localEpsilon template.fixed) N label.2.1)
            (localUpperHeight template.fixed (localEpsilon template.fixed) N label.2.1)
            (dilSepInput labels P b p p' label (n : ℤ)))) =
        f label.1.val (labels.mach label.2.1) := by
    intro label
    have hval : dilSepInput labels P b p p' label (n : ℤ) =
        ((intEval P (dilSepMultiplier p p' label * n) + b (labels.mach label.2.1) : ℤ) : ℝ) := by
      unfold dilSepInput
      rw [Int.cast_natCast]
      exact dilShiftPoly_eval hP _ _ n
    have hnonneg : 0 ≤ intEval P (dilSepMultiplier p p' label * n) + b (labels.mach label.2.1) := by
      unfold dilSepMultiplier
      split_ifs
      · exact (hpos _).1
      · exact (hpos _).2
    have hlt : intEval P (dilSepMultiplier p p' label * n) + b (labels.mach label.2.1) <
        ((localBaseRadix template.fixed (localEpsilon template.fixed) N label.2.1 : ℕ) : ℤ) ^
          localUpperHeight template.fixed (localEpsilon template.fixed) N label.2.1 := by
      have h := hrange label
      rw [hval] at h
      exact_mod_cast h
    rw [hval, cmpPeriodicNat_intCast hnonneg hlt]
    simp only [f, kindOf, dilSepParity, dilSepKind, dilSepMultiplier]
  have hsplit : (∏ label : LocalLabel template.shape, f label.1.val (labels.mach label.2.1)) =
      (∏ c, f 0 c) * ∏ c, f 1 c := by
    rw [Fintype.prod_prod_type]
    have hinner : ∀ g : Fin template.shape.groups,
        (∏ σ : (Σ a : Fin template.shape.baseCount, Fin (template.shape.positionCount a)),
          f g.val (labels.mach σ.1)) = ∏ c, f g.val c := by
      intro g
      rw [Fintype.prod_sigma]
      have hone : ∀ a : Fin template.shape.baseCount,
          (∏ _j : Fin (template.shape.positionCount a), f g.val (labels.mach a)) =
            f g.val (labels.mach a) := by
        intro a
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, labels.positionCount_eq a,
          pow_one]
      simp_rw [hone]
      exact labels.mach_bijective.prod_comp (fun c => f g.val c)
    simp_rw [hinner]
    rw [Fin.prod_univ_eq_prod_range (fun g => ∏ c, f g c), labels.groups_eq,
      Finset.prod_range_succ, Finset.prod_range_one]
  have hp : (∏ c, f 1 c) = fdProduct hq F sel structured o P b (p * n) / 2 := by
    have := dil_rows_prod_eq_half hq F sel structured o P b (p * n) (fun a => (hpos a).1)
    simpa only [f, kindOf, ite_true, conjugatePow] using this
  have hp' : (∏ c, f 0 c) = conj (fdProduct hq F sel structured o P b (p' * n) / 2) := by
    have := dil_rows_prod_eq_half hq F sel structured o P b (p' * n) (fun a => (hpos a).2)
    rw [← this, map_prod]
    apply Finset.prod_congr rfl
    intro c _
    simp only [f, kindOf, show (0 : ℕ) ≠ 1 by norm_num, ite_false, conjugatePow]
  unfold cmpPeriodicValue dilTerm
  rw [Finset.prod_congr rfl (fun label _ => hlabel label)]
  rw [hsplit, hp, hp', cmp_eR_eq_e, map_div₀]
  beta_reduce
  rw [Int.cast_natCast]
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  rw [h2]
  ring

/-- The retained-window test persists for a larger constant. -/
theorem dil_windowRetainedTest_mono {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    {grid : LocalGrid fixed (localEpsilon fixed) N} {cell : LocalLabel shape → ℕ → ℕ → ℂ}
    {zeta constant constant' : ℝ} (h : WindowRetainedTest grid cell zeta constant)
    (hle : constant ≤ constant') : WindowRetainedTest grid cell zeta constant' := by
  intro Ω _ _ _ measure _ hmass event offset hoff hmarg
  exact (h Ω measure hmass event offset hoff hmarg).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end GelfondSarnak.AutomaticOrbits

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-- Paper: `integer-fixed.tex`, "Two or more positive-degree terms", the arithmetic preparation
of `F1`. For primes `p > p' > p₀` there are one fixed template with the label structure of `F1`
and fixed exponents such that for every large `X`, all shifts, all phases and every interval on
which all arguments are nonnegative, there is a local model of the inputs `P(m_g w) + b_a` with
the twist `θ w`: a verified configuration (the four tests), the integer points, the model
equations, and the translation estimate `‖X⁻¹ Σ_{n∈I} G(n) − Σ mass · mean G(point)‖ ≤ C X^{-η}`
for every `G` bounded by one ("Translate and average exactly as in §`b:comparison-reduction` […]
The cost divided by `X` is `O(L(Z+d_0T)/X)`"); moreover the full window ranges dominate all
inputs on the interval ("the full ranges `Q_a^{m'_a}` dominate all inputs"). The automata do not
enter. -/
def DilSepModelStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ), (∀ a, 2 ≤ q a) → MulIndependentBases q → ∀ sel : Fin t,
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      DilSeparated P → ∀ B₀ : ℝ, 0 < B₀ →
    ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
      ∃ (template : CmpTemplate) (labels : DilSepShape template q sel)
        (scalePower errorPower errorConstant X₀ : ℝ), 0 < scalePower ∧ 0 < errorPower ∧
        ∀ X : ℝ, X₀ ≤ X → 2 ≤ X → ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
          ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            (∀ n ∈ Finset.Icc m₁ m₂, DilPositive P b p p' n) →
            ∃ model : CmpModel template X scalePower (dilSepInput labels P b p p')
                (fun w => θ * w) (fun G => (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, G n)
                (errorConstant * X ^ (-errorPower)),
              ∀ label, ∀ n ∈ Finset.Icc m₁ m₂,
                dilSepInput labels P b p p' label n <
                  (localBaseRadix template.fixed (localEpsilon template.fixed)
                    model.configuration.scale label.2.1 : ℝ) ^
                    localUpperHeight template.fixed (localEpsilon template.fixed)
                      model.configuration.scale label.2.1

/-- Paper: the boundary-state expansion of §`b:comparison-reduction` "using the centred entry
at the selected height in the factor with multiplier `p`", with Lemma `b:z1-cells` for the
retained test: the arithmetic preparation of `F1` gives its translations. -/
theorem dilSepTranslation_of_model (h : DilSepModelStatement) : DilSepTranslationStatement := by
  intro t q hq hind S _ _ M F sel P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨p₀, hprep⟩ := h t q hq hind sel P hPint hdeg hlc hc B₀ hB₀
  refine ⟨p₀, fun p p' hp hp' h1 h2 => ?_⟩
  obtain ⟨template, labels, scalePower, errorPower, errorConstant, X₀, hsp, hep, hmodel⟩ :=
    hprep p p' hp hp' h1 h2
  obtain ⟨saving, rconst, hsaving, hrconst, hret⟩ :=
    cmp_eventually_retained_terms hq F template.fixed labels.mach labels.base_eq
      labels.retained_eq
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hret.and
    ((eventually_original_lower_le_upper template.fixed).and
      (eventually_local_height_cap template.fixed)))
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hsp).eventually (eventually_ge_atTop N₁))
  let cap := localHeightCap template.fixed
  let termCap : ℕ := ((Finset.univ.sup fun c : Fin t =>
    Fintype.card (Automaton.ImageState (S := S c))) ^ cap) ^
      (Fintype.card (LocalLabel template.shape) + 1)
  let constant : ℝ := max 1 (max errorConstant (max rconst (termCap : ℝ)))
  let parameters : CmpParameters :=
    { scalePower := scalePower
      scalePower_pos := hsp
      errorPower := errorPower
      errorPower_pos := hep
      retainedPower := saving
      retainedPower_pos := hsaving
      constant := constant
      constant_ge_one := le_max_left _ _
      configurationCap := 1
      termCap := termCap }
  refine ⟨1, fun _ => template, parameters, max X₀ X₁, ?_⟩
  intro X hX hX2 b hb o ho hzero structured θ m₁ m₂ hm₁ hm₂ hpos
  obtain ⟨model, hrange⟩ :=
    hmodel X ((le_max_left _ _).trans hX) hX2 b hb θ m₁ m₂ hm₁ hm₂ hpos
  have hN : N₁ ≤ model.configuration.scale :=
    (hX₁ X ((le_max_right _ _).trans hX)).trans model.configuration.scale_lower
  obtain ⟨hretN, hlowup, hcapN⟩ := hN₁ model.configuration.scale hN
  have hrh1 := model.configuration.grid.retainedHeight_pos
  have hrh2 : model.configuration.grid.retainedHeight ≤
      localUpperHeight template.fixed (localEpsilon template.fixed) model.configuration.scale
        template.fixed.reference.2.1 :=
    model.configuration.grid.retainedHeight_le.trans
      (hlowup model.configuration.grid template.fixed.reference.2.1)
  have hupcap := (hcapN model.configuration.grid template.fixed.reference.2.1).2
  have hsel : localUpperHeight template.fixed (localEpsilon template.fixed)
      model.configuration.scale template.fixed.reference.2.1 =
      (model.configuration.grid.retainedHeight - 1) +
        ((localUpperHeight template.fixed (localEpsilon template.fixed)
          model.configuration.scale template.fixed.reference.2.1 -
            model.configuration.grid.retainedHeight) + 1) := by omega
  have hcard := card_cmpTerm_le (M := M) template.fixed model.configuration.scale labels.mach
    (model.configuration.grid.retainedHeight - 1)
    (localUpperHeight template.fixed (localEpsilon template.fixed)
      model.configuration.scale template.fixed.reference.2.1 -
        model.configuration.grid.retainedHeight) cap (by omega)
    (fun a => (hcapN model.configuration.grid a).2)
  have hkind : dilSepKind labels structured template.fixed.reference = .balanced := by
    unfold dilSepKind
    rw [ite_eq_left labels.reference_mach]
  have hconstTerm : (termCap : ℝ) ≤ constant :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hconstR : rconst ≤ constant :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hconstE : errorConstant ≤ constant := (le_max_left _ _).trans (le_max_right _ _)
  have hretained : ∀ term : CmpTerm (M := M) template.fixed model.configuration.scale
      labels.mach (model.configuration.grid.retainedHeight - 1)
      (localUpperHeight template.fixed (localEpsilon template.fixed)
        model.configuration.scale template.fixed.reference.2.1 -
          model.configuration.grid.retainedHeight),
      WindowRetainedTest model.configuration.grid
        (cmpTermTable hq F template.fixed model.configuration.scale labels.mach term)
        saving constant := fun term =>
    dil_windowRetainedTest_mono (hretN model.configuration.grid _ _ (by omega) term) hconstR
  have hsrc : (4 : ℂ)⁻¹ * ((X : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc m₁ m₂, dilTerm hq F sel structured o P b p p' θ n) =
      (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂,
        cmpPeriodicValue hq F template.fixed model.configuration.scale labels.mach o
          (dilSepKind labels structured) dilSepParity (dilSepInput labels P b p p')
          (fun w => θ * w) (n : ℤ) := by
    rw [Finset.sum_congr rfl (fun n hn => cmpPeriodicValue_dilSep_eq hq F labels
      model.configuration.scale structured o hPint b p p' θ n (hpos n hn)
      (fun label => hrange label n hn))]
    rw [← Finset.sum_div]
    ring
  have herr := cmpSubstitutionMean_cmpAutomaticSubstitution hq F model labels.mach
    labels.base_eq o ho hzero (dilSepKind labels structured) hkind dilSepParity
    (model.configuration.grid.retainedHeight - 1)
    (localUpperHeight template.fixed (localEpsilon template.fixed)
      model.configuration.scale template.fixed.reference.2.1 -
        model.configuration.grid.retainedHeight) hsel termCap hcard constant hconstTerm
    saving constant hretained
  refine ⟨{ pieceCount := 1
            pieceCount_le := le_rfl
            templateIndex := fun _ => 0
            configuration := fun _ => model.configuration
            substitution := fun _ => cmpAutomaticSubstitution hq F model labels.mach
              labels.base_eq o ho hzero (dilSepKind labels structured) hkind dilSepParity
              (model.configuration.grid.retainedHeight - 1)
              (localUpperHeight template.fixed (localEpsilon template.fixed)
                model.configuration.scale template.fixed.reference.2.1 -
                  model.configuration.grid.retainedHeight) hsel termCap hcard constant
              hconstTerm saving constant hretained
            translation_error := ?_ }⟩
  rw [Fin.sum_univ_one, hsrc]
  refine herr.trans ?_
  exact mul_le_mul_of_nonneg_right hconstE (Real.rpow_nonneg (by linarith) _)

end GelfondSarnak.AutomaticOrbits
