import GelfondSarnak.AutomaticOrbits.DilationSepModel
import GelfondSarnak.Local.LocalWindowTheorem
import GelfondSarnak.Transfer.FloorWindowProduct

/-!
# Case `F1` for a single active scalar digit character

Paper, `appendices/integer-fixed.tex`: "We also allow a single active scalar digit character in
place of this product. […] For a scalar use its character windows and their conjugates."

The local models of the inputs do not depend on the outputs, so the preparation of the product
case with one base (`DilSepModelStatement` at `t = 1`) gives the scalar models. On such a model
the signed window product of `b:local-window` with the digit weight `w` in every label is, at
every sample point, the product of the two digit characters (`digitWindow_product`), and the
digit-weight local theorem holds at the tree epsilon (`Local.local_at_original_epsilon`). The
last group (multiplier `p`) carries the sign `-1`, so the translated scalar is the conjugate of
the normalized correlation.

* `dilSepScalarTranslation_of_model`: `DilSepModelStatement` gives
  `DilSepScalarTranslationStatement`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-- A single base is multiplicatively independent. -/
theorem dil_mulIndependent_one (q : ℕ) : MulIndependentBases (fun _ : Fin 1 => q) :=
  fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The radix exponent of a base radix is positive once the radix is at least two. -/
theorem dil_baseRadix_exponent_pos {shape : LocalShape} (fixed : LocalFixed shape) {epsilon N : ℝ}
    (a : Fin shape.baseCount) (hQ : 2 ≤ localBaseRadix fixed epsilon N a) :
    1 ≤ (Int.floor (Real.log (localRadix fixed epsilon N : ℝ) /
      Real.log (shape.base a : ℝ))).toNat := by
  by_contra h
  have hzero : (Int.floor (Real.log (localRadix fixed epsilon N : ℝ) /
      Real.log (shape.base a : ℝ))).toNat = 0 := by omega
  change 2 ≤ shape.base a ^ (Int.floor (Real.log (localRadix fixed epsilon N : ℝ) /
      Real.log (shape.base a : ℝ))).toNat at hQ
  rw [hzero, pow_zero] at hQ
  omega

/-- The scalar sample function of an `F1` model: the twist and the signed window product with the
digit weight `w` in every label, at the model inputs of an integer point. -/
def dilSepScalarSample {template : CmpTemplate} {q : ℕ} (labels : DilSepShape template
    (fun _ : Fin 1 => q) 0) (N : ℝ) (wt : ℕ → ℝ) (P : Polynomial ℚ) (b : ℤ) (p p' : ℕ)
    (θ : ℝ) (w : ℤ) : ℂ :=
  e (-θ * w) * ∏ label : LocalLabel template.shape,
    ∏ height ∈ Finset.Icc 1 (localUpperHeight template.fixed (localEpsilon template.fixed) N
      label.2.1),
      digitWindow (template.shape.base label.2.1)
        (localBaseRadix template.fixed (localEpsilon template.fixed) N label.2.1)
        (fun digit => (-1 : ℝ) ^ label.1.val * wt digit)
        (dilSepInput labels P (fun _ => b) p p' label w /
          (localBaseRadix template.fixed (localEpsilon template.fixed) N label.2.1 : ℝ) ^ height)

theorem norm_dilSepScalarSample_le {template : CmpTemplate} {q : ℕ}
    (labels : DilSepShape template (fun _ : Fin 1 => q) 0) (N : ℝ) (wt : ℕ → ℝ)
    (P : Polynomial ℚ) (b : ℤ) (p p' : ℕ) (θ : ℝ) (w : ℤ) :
    ‖dilSepScalarSample labels N wt P b p p' θ w‖ ≤ 1 := by
  unfold dilSepScalarSample
  rw [norm_mul, norm_e, one_mul, norm_prod]
  refine le_of_eq ?_
  apply Finset.prod_eq_one
  intro label _
  rw [norm_prod]
  exact Finset.prod_eq_one (fun height _ => norm_digitWindow _ _ _ _)

/-- On a piece where both arguments are nonnegative and inside the full window ranges, the scalar
sample is the conjugate of `χ(P(pn)+b) conj χ(P(p'n)+b) e(θn)`. -/
theorem dilSepScalarSample_eq {template : CmpTemplate} {q : ℕ}
    (labels : DilSepShape template (fun _ : Fin 1 => q) 0) (N : ℝ)
    (hQ : ∀ a, 2 ≤ localBaseRadix template.fixed (localEpsilon template.fixed) N a)
    (wt : ℕ → ℝ) (hw0 : wt 0 = 0) {P : Polynomial ℚ} (hP : IntegerValued P) (b : ℤ)
    (p p' : ℕ) (θ : ℝ) (n : ℕ)
    (hpos : 0 ≤ intEval P (p * n) + b ∧ 0 ≤ intEval P (p' * n) + b)
    (hrange : ∀ label, dilSepInput labels P (fun _ => b) p p' label n <
      (localBaseRadix template.fixed (localEpsilon template.fixed) N label.2.1 : ℝ) ^
        localUpperHeight template.fixed (localEpsilon template.fixed) N label.2.1) :
    dilSepScalarSample labels N wt P b p p' θ (n : ℤ) =
      conj (dilScalarTerm q wt P b p p' θ n) := by
  have hbase : ∀ a, template.shape.base a = q := fun a => labels.base_eq a
  let f : ℕ → ℂ := fun g =>
    conjugatePow g (digitCharacter q wt
      (intEval P ((if g = 1 then p else p') * n) + b).toNat)
  have hlabel : ∀ label : LocalLabel template.shape,
      (∏ height ∈ Finset.Icc 1 (localUpperHeight template.fixed (localEpsilon template.fixed) N
        label.2.1),
        digitWindow (template.shape.base label.2.1)
          (localBaseRadix template.fixed (localEpsilon template.fixed) N label.2.1)
          (fun digit => (-1 : ℝ) ^ label.1.val * wt digit)
          (dilSepInput labels P (fun _ => b) p p' label (n : ℤ) /
            (localBaseRadix template.fixed (localEpsilon template.fixed) N label.2.1 : ℝ) ^
              height)) = f label.1.val := by
    intro label
    have hval : dilSepInput labels P (fun _ => b) p p' label (n : ℤ) =
        ((intEval P (dilSepMultiplier p p' label * n) + b : ℤ) : ℝ) := by
      unfold dilSepInput
      rw [Int.cast_natCast]
      exact dilShiftPoly_eval hP _ _ n
    have hnonneg : 0 ≤ intEval P (dilSepMultiplier p p' label * n) + b := by
      unfold dilSepMultiplier
      split_ifs
      · exact hpos.1
      · exact hpos.2
    have hlt : intEval P (dilSepMultiplier p p' label * n) + b <
        ((localBaseRadix template.fixed (localEpsilon template.fixed) N label.2.1 : ℕ) : ℤ) ^
          localUpperHeight template.fixed (localEpsilon template.fixed) N label.2.1 := by
      have h := hrange label
      rw [hval] at h
      exact_mod_cast h
    have hb := dil_baseRadix_exponent_pos template.fixed label.2.1 (hQ label.2.1)
    have hsigned := signed_digitWindow_product_Icc_of_floor_bounds
      (template.shape.base_ge_two label.2.1) hb wt hw0 label.1.val
      (localUpperHeight template.fixed (localEpsilon template.fixed) N label.2.1)
      (dilSepInput labels P (fun _ => b) p p' label (n : ℤ))
      (by rw [hval, Int.floor_intCast]; exact hnonneg)
      (by rw [hval, Int.floor_intCast]; exact hlt)
    refine Eq.trans hsigned ?_
    rw [hval, Int.floor_intCast, hbase label.2.1]
    simp only [f, dilSepMultiplier]
  have hsplit : (∏ label : LocalLabel template.shape, f label.1.val) = f 0 * f 1 := by
    rw [Fintype.prod_prod_type]
    have hinner : ∀ g : Fin template.shape.groups,
        (∏ _σ : (Σ a : Fin template.shape.baseCount, Fin (template.shape.positionCount a)),
          f g.val) = f g.val := by
      intro g
      rw [Finset.prod_const, Finset.card_univ]
      have hcard : Fintype.card (Σ a : Fin template.shape.baseCount,
          Fin (template.shape.positionCount a)) = 1 := by
        rw [Fintype.card_sigma]
        simp_rw [Fintype.card_fin, labels.positionCount_eq]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        have := Fintype.card_of_bijective labels.mach_bijective
        rw [Fintype.card_fin, Fintype.card_fin] at this
        exact this
      rw [hcard, pow_one]
    simp_rw [hinner]
    rw [Fin.prod_univ_eq_prod_range f, labels.groups_eq, Finset.prod_range_succ,
      Finset.prod_range_one]
  unfold dilSepScalarSample dilScalarTerm digitCharZ
  rw [Finset.prod_congr rfl (fun label _ => hlabel label), hsplit]
  rw [ite_eq_left hpos.1, ite_eq_left hpos.2, cmp_eR_eq_e, map_mul, map_mul,
    Complex.conj_conj]
  simp only [f, conjugatePow, show (0 : ℕ) ≠ 1 by norm_num, ite_true, ite_false,
    Int.cast_natCast]
  rw [← e_neg]
  ring_nf

/-- Paper: "We also allow a single active scalar digit character in place of this product":
the preparation of `F1` at one base gives the scalar translations, with the digit-weight local
theorem at the tree epsilon. -/
theorem dilSepScalarTranslation_of_model (h : DilSepModelStatement) :
    DilSepScalarTranslationStatement := by
  intro q hq wt hw0 hact P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨p₀, hprep⟩ := h 1 (fun _ => q) (fun _ => hq) (dil_mulIndependent_one q) 0 P hPint
    hdeg hlc hc B₀ hB₀
  refine ⟨p₀, fun p p' hp hp' h1 h2 => ?_⟩
  obtain ⟨template, labels, scalePower, errorPower, errorConstant, X₀, hsp, hep, hmodel⟩ :=
    hprep p p' hp hp' h1 h2
  let wtemplate : DilWeightTemplate :=
    { shape := template.shape, fixed := template.fixed, epsilon := localEpsilon template.fixed }
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventual_local_radix_bounds template.fixed)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hsp).eventually (eventually_ge_atTop N₁))
  let constant : ℝ := max 1 errorConstant
  let parameters : CmpParameters :=
    { scalePower := scalePower
      scalePower_pos := hsp
      errorPower := errorPower
      errorPower_pos := hep
      retainedPower := 1
      retainedPower_pos := zero_lt_one
      constant := constant
      constant_ge_one := le_max_left _ _
      configurationCap := 1
      termCap := 0 }
  refine ⟨1, fun _ => wtemplate, parameters, max X₀ X₁,
    fun _ => ⟨local_at_original_epsilon template.fixed, labels.base_eq _⟩, ?_⟩
  intro X hX hX2 b hb θ m₁ m₂ hm₁ hm₂ hpos
  obtain ⟨model, hrange⟩ := hmodel X ((le_max_left _ _).trans hX) hX2 (fun _ => b)
    (fun _ => hb) (-θ) m₁ m₂ hm₁ hm₂ (fun n hn _ => hpos n hn)
  have hN : N₁ ≤ model.configuration.scale :=
    (hX₁ X ((le_max_right _ _).trans hX)).trans model.configuration.scale_lower
  have hQ : ∀ a, 2 ≤ localBaseRadix template.fixed (localEpsilon template.fixed)
      model.configuration.scale a := fun a => by
    have := ((hN₁ model.configuration.scale hN).2 a).2.2
    omega
  let configuration : DilWeightConfiguration wtemplate X parameters.scalePower :=
    { scale := model.configuration.scale
      scale_ge_two := model.configuration.scale_ge_two
      scale_lower := model.configuration.scale_lower
      grid := model.configuration.grid
      count := model.configuration.count
      data := model.configuration.data
      tests := model.configuration.tests }
  let G : ℤ → ℂ := dilSepScalarSample labels model.configuration.scale wt P b p p' θ
  have hmean : (∑ index, (model.configuration.data.mass index : ℂ) *
      localInnerMean template.fixed (localEpsilon template.fixed) model.configuration.scale
        (fun _ _ => wt) (model.configuration.data.datum index)) =
      ∑ index, (model.configuration.data.mass index : ℂ) *
        ((∑ x : Fin (localOuterLength model.configuration.scale),
          ∑ t : Fin (localInnerLength template.fixed (localEpsilon template.fixed)
            model.configuration.scale), G (model.point index x t)) /
          ((localOuterLength model.configuration.scale : ℂ) *
            (localInnerLength template.fixed (localEpsilon template.fixed)
              model.configuration.scale : ℂ))) := by
    apply Finset.sum_congr rfl
    intro index _
    congr 1
    unfold localInnerMean
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro t _
    simp only [G, dilSepScalarSample, localWindowProduct]
    rw [model.twist_eq index x t]
    congr 1
    apply Finset.prod_congr rfl
    intro label _
    apply Finset.prod_congr rfl
    intro height _
    rw [model.model_eq index x t label]
  have hsrc : conj ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, dilScalarTerm q wt P b p p' θ n) =
      (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, G (n : ℤ) := by
    rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    exact (dilSepScalarSample_eq labels model.configuration.scale hQ wt hw0 hPint b p p' θ n
      (hpos n hn) (fun label => hrange label n hn)).symm
  refine ⟨{ pieceCount := 1
            pieceCount_le := le_rfl
            templateIndex := fun _ => 0
            configuration := fun _ => configuration
            translation_error := ?_ }⟩
  rw [Fin.sum_univ_one]
  change ‖conj ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, dilScalarTerm q wt P b p p' θ n) -
      ∑ index, (model.configuration.data.mass index : ℂ) *
        localInnerMean template.fixed (localEpsilon template.fixed) model.configuration.scale
          (fun _ _ => wt) (model.configuration.data.datum index)‖ ≤
    constant * X ^ (-errorPower)
  rw [hmean, hsrc]
  refine (model.translation G (fun w => norm_dilSepScalarSample_le labels _ wt P b p p' θ w)).trans
    ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

end GelfondSarnak.AutomaticOrbits
