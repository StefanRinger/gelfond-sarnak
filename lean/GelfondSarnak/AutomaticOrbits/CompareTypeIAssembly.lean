import GelfondSarnak.AutomaticOrbits.CompareCells
import GelfondSarnak.Transfer.PolynomialSignIntervals

/-!
# Type I: from cell models to the comparison translation

Paper, §`b:comparison-reduction`, Type I. Fix `1 ≤ m ≤ U²` and the normalization `Y = X/m`.
The inner variable runs over an interval `J` from the product cutoff; it is cut at the roots of
`P(m n) + b_a`, retaining nonnegative inputs ("This costs at most `O(1 + s g t)` intervals,
including possible singleton endpoints"). On every remaining interval the arithmetic preparation
supplies a truncated local model (`CmpTypeIModelFamily`); its periodically extended product is
the original product there, and the exact expansion of `b:z1-cells` gives one substitution per
interval. Their sum is a `CmpTranslation` of the Type-I sum.

The family is an input here; it is proved in degree at least two from Theorem B's preparation
(`ComparePolyTypeI`) and in degree one from the affine models.
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata Targets Local Parameters Polynomial PisotNumeration Transfer Arithmetic

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
  {S : Fin t → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
  {M : ∀ a, Automaton (q a) (S a)} (F : ∀ a, ResetFrame (M a))

/-- Paper: §`b:comparison-reduction`, Type I. On every original subinterval of `[X/m, 2X/m]`
the comparison inputs `P(m n) + b_a` and the twist `Q(m n)` have a local model at scale bound
`X^{scalePower}`, with source the normalized interval sum and error `errorConstant X^{-errorPower}`,
whose inputs are truncated on the interval. Uniform in `X ≥ X₀`, `m ≤ X^{2c}`,
`|b_a| ≤ X^{B₀}` and `deg Q ≤ k`. -/
def CmpTypeIModelFamily (template : CmpTemplate) (mach : Fin template.shape.baseCount → Fin t)
    (P : Polynomial ℚ) (B₀ : ℝ) (k : ℕ) (c scalePower errorConstant errorPower X₀ : ℝ) : Prop :=
  ∀ X : ℝ, X₀ ≤ X → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (X ^ c) ^ 2 →
  ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
  ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
  ∀ (A : ℤ) (L : ℕ),
    (∀ n ∈ Finset.range L, X / (m : ℝ) ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧
      ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * (X / (m : ℝ))) →
  ∃ model : CmpModel template X scalePower (cmpLabelInput mach P (fun _ => m) b)
      (fun n => Q.eval ((m : ℝ) * (n : ℝ)))
      (fun G => ((X / (m : ℝ) : ℝ) : ℂ)⁻¹ * intervalSum A L G)
      (errorConstant * X ^ (-errorPower)),
    CmpTruncated template.fixed model.configuration.scale
      (cmpLabelInput mach P (fun _ => m) b) A L

/-- The sign polynomials `P(m x) + b_a` of the Type-I cut. -/
def cmpTypeISignPolynomial (P : Polynomial ℚ) (m : ℕ) (b : Fin t → ℤ) (a : Fin t) :
    Polynomial ℝ :=
  (P.map (Rat.castHom ℝ)).comp (C (m : ℝ) * X) + C ((b a : ℤ) : ℝ)

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
theorem cmpTypeISignPolynomial_eval_natCast {P : Polynomial ℚ} (hP : IntegerValued P) (m : ℕ)
    (b : Fin t → ℤ) (a : Fin t) (n : ℕ) :
    (cmpTypeISignPolynomial P m b a).eval (n : ℝ) = ((intEval P (m * n) + b a : ℤ) : ℝ) := by
  unfold cmpTypeISignPolynomial
  rw [eval_add, eval_comp, eval_mul, eval_C, eval_X, eval_C,
    show (m : ℝ) * (n : ℝ) = ((m * n : ℕ) : ℝ) by push_cast; ring, cmp_eval_map_natCast hP]
  push_cast
  ring

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
theorem cmpTypeISignPolynomial_natDegree_le (P : Polynomial ℚ) (m : ℕ) (b : Fin t → ℤ)
    (a : Fin t) : (cmpTypeISignPolynomial P m b a).natDegree ≤ P.natDegree := by
  unfold cmpTypeISignPolynomial
  rw [natDegree_add_C]
  calc _ ≤ (P.map (Rat.castHom ℝ)).natDegree * (C (m : ℝ) * X).natDegree := natDegree_comp_le
    _ ≤ P.natDegree * 1 := Nat.mul_le_mul natDegree_map_le
        ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    _ = P.natDegree := mul_one _

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
/-- The multiplier preimage of an interval is an interval inside `[X/m, 2X/m]`. -/
theorem cmp_typeI_original_interval {X : ℝ} (interval : SummationInterval X) (m : ℕ)
    (hm : 1 ≤ m) :
    Set.OrdConnected
        (((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => m * n ∈ interval.indices) : Finset ℕ) :
          Set ℕ) ∧
      ∀ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => m * n ∈ interval.indices),
        X / (m : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (X / (m : ℝ)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · constructor
    intro first hfirst last hlast middle hmiddle
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc] at hfirst hlast ⊢
    refine ⟨⟨hfirst.1.1.trans hmiddle.1, hmiddle.2.trans hlast.1.2⟩, ?_⟩
    have hmem := interval.orderConnected.out hfirst.2 hlast.2
    exact hmem ⟨Nat.mul_le_mul_left m hmiddle.1, Nat.mul_le_mul_left m hmiddle.2⟩
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨_, hmem⟩
    have hlow := interval.lower _ hmem
    have hup := interval.upper _ hmem
    push_cast at hlow hup
    constructor
    · rw [div_le_iff₀ hmpos]; linarith
    · rw [mul_div_assoc', le_div_iff₀ hmpos]; linarith

/-- Paper: §`b:comparison-reduction`, Type I, closing step. A Type-I model family, the scale
facts and the parameter caps give a `CmpTranslation` of every normalized Type-I sum of the
telescoped term with selected base `sel`. -/
theorem cmp_typeI_translation_of_family {templateCount : ℕ}
    (templates : Fin templateCount → CmpTemplate) (index : Fin templateCount)
    (parameters : CmpParameters)
    (mach : Fin (templates index).shape.baseCount → Fin t)
    (hbase : ∀ a, (templates index).shape.base a = q (mach a))
    (hlabel : Function.Bijective
      (fun label : LocalLabel (templates index).shape => mach label.2.1))
    (sel : Fin t) (hsel : mach (templates index).fixed.reference.2.1 = sel)
    (structured : Fin t → Bool)
    (P : Polynomial ℚ) (hPint : IntegerValued P) (B₀ : ℝ) (k : ℕ)
    {c scalePower errorConstant errorPower X₀ : ℝ}
    (hfamily : CmpTypeIModelFamily (templates index) mach P B₀ k c scalePower errorConstant
      errorPower X₀)
    (hscalePos : 0 < scalePower) (hscalePower : parameters.scalePower ≤ scalePower)
    (herrorPower : parameters.errorPower ≤ errorPower) (herrorConstant : 0 ≤ errorConstant)
    (hcap : 2 * (t * P.natDegree) + 1 ≤ parameters.configurationCap)
    (hconstantError : ((2 * (t * P.natDegree) + 1 : ℕ) : ℝ) * errorConstant ≤
      parameters.constant)
    {saving constant : ℝ} (hconstant0 : 0 ≤ constant)
    (hfacts : ∀ᶠ N : ℝ in Filter.atTop, CmpScaleFacts hq F (templates index).fixed mach saving
      constant (localHeightCap (templates index).fixed) N)
    (hterm : ((Finset.univ.sup fun c : Fin t =>
        Fintype.card (Automaton.ImageState (S := S c))) ^
          localHeightCap (templates index).fixed) ^
          (Fintype.card (LocalLabel (templates index).shape) + 1) ≤ parameters.termCap)
    (htermConstant : (parameters.termCap : ℝ) ≤ parameters.constant)
    (hsaving : parameters.retainedPower ≤ saving) (hconstant : constant ≤ parameters.constant) :
    ∃ X₁ : ℝ, 1 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X →
    ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
    ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
      (∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s) →
    ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
    ∀ (interval : SummationInterval X) (m : ℕ), 1 ≤ m → (m : ℝ) ≤ (X ^ c) ^ 2 →
      Nonempty (CmpTranslation templates parameters X
        (((m : ℂ) / (X : ℂ)) * typeISum (cmpSelSeq hq F sel structured o P b Q) interval m)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hfacts
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (max X₀ 1)).and
      ((tendsto_rpow_atTop hscalePos).eventually (Filter.eventually_ge_atTop N₀)))
  refine ⟨max X₁ 1, le_max_right _ _, ?_⟩
  intro X hX b hb o ho hzero Q hQ interval m hm hmc
  obtain ⟨hXX₀, hXN₀⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hXX₀
  have hXX0 : X₀ ≤ X := le_trans (le_max_left _ _) hXX₀
  have hXpos : 0 < X := by linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  let Y : ℝ := X / (m : ℝ)
  let polynomial : Fin t → Polynomial ℝ := cmpTypeISignPolynomial P m b
  let original : Finset ℕ := (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => m * n ∈ interval.indices)
  obtain ⟨horiginal, hbound⟩ := cmp_typeI_original_interval interval m hm
  let kind : LocalLabel (templates index).shape → ComparisonRowKind :=
    fun label => cmpKind sel structured (mach label.2.1)
  have hkind : kind (templates index).fixed.reference = .balanced := by
    simp only [kind, hsel, cmpKind_sel]
  let value : ℤ → ℂ := fun n =>
    (∏ a, cmpRow hq F o a (cmpKind sel structured a) (intEval P (m * n.toNat) + b a).toNat) *
      e (Q.eval ((m : ℝ) * (n : ℝ)))
  -- The sign cut of the Type-I sum.
  have hsum : typeISum (cmpSelSeq hq F sel structured o P b Q) interval m =
      ∑ idx : PolynomialSignIndex polynomial,
        intervalSum (polynomialSignIntervalStart polynomial original idx : ℤ)
          (polynomialSignIntervalLength polynomial original idx) value := by
    unfold typeISum
    rw [← Finset.sum_filter]
    have hcut := sum_zeroExtended_polynomial_eq_int_intervals polynomial original horiginal value
    refine Eq.trans ?_ hcut
    apply Finset.sum_congr rfl
    intro n _
    rw [cmpSelSeq_eq]
    have hfloor (a : Fin t) : Int.floor ((polynomial a).eval (n : ℝ)) = intEval P (m * n) + b a := by
      rw [show polynomial a = cmpTypeISignPolynomial P m b a from rfl,
        cmpTypeISignPolynomial_eval_natCast hPint, Int.floor_intCast]
    by_cases hpos : ∀ a, 0 ≤ intEval P (m * n) + b a
    · rw [if_pos hpos, if_pos (fun a => (hfloor a).symm ▸ hpos a)]
      simp only [value, Int.toNat_natCast, Int.cast_natCast, Nat.cast_mul]
    · rw [if_neg hpos, if_neg (fun h => hpos (fun a => (hfloor a) ▸ h a))]
  -- One substitution per cell.
  have hpiece : ∀ idx : PolynomialSignIndex polynomial,
      ∃ model : CmpModel (templates index) X parameters.scalePower
          (cmpLabelInput mach P (fun _ => m) b) (fun n => Q.eval ((m : ℝ) * (n : ℝ)))
          (fun G => ((Y : ℝ) : ℂ)⁻¹ *
            intervalSum (polynomialSignIntervalStart polynomial original idx : ℤ)
              (polynomialSignIntervalLength polynomial original idx) G)
          (errorConstant * X ^ (-parameters.errorPower)),
      ∃ substitution : CmpSubstitution model.configuration parameters.termCap
          parameters.constant parameters.retainedPower parameters.constant,
        ‖((Y : ℝ) : ℂ)⁻¹ *
            intervalSum (polynomialSignIntervalStart polynomial original idx : ℤ)
              (polynomialSignIntervalLength polynomial original idx) value -
          cmpSubstitutionMean substitution‖ ≤ errorConstant * X ^ (-parameters.errorPower) := by
    intro idx
    let A : ℕ := polynomialSignIntervalStart polynomial original idx
    let L : ℕ := polynomialSignIntervalLength polynomial original idx
    have hcell (n : ℕ) (hn : n ∈ Finset.range L) :=
      polynomialSignInterval_bounds polynomial original horiginal hbound idx hn
    obtain ⟨model₀, htrunc⟩ := hfamily X hXX0 m hm hmc b hb Q hQ (A : ℤ) L (by
      intro n hn
      have h := hcell n hn
      push_cast at h ⊢
      exact ⟨h.1, h.2.1⟩)
    have hscale0 : X ^ scalePower ≤ model₀.configuration.scale :=
      model₀.configuration.scale_lower
    have hscaleP : X ^ parameters.scalePower ≤ model₀.configuration.scale :=
      (Real.rpow_le_rpow_of_exponent_le hX1 hscalePower).trans hscale0
    have herror : errorConstant * X ^ (-errorPower) ≤
        errorConstant * X ^ (-parameters.errorPower) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg herrorPower)) herrorConstant
    let model := model₀.relax hscaleP herror
    refine ⟨model, ?_⟩
    have hfactsN := hN₀ model₀.configuration.scale (hXN₀.trans hscale0)
    obtain ⟨substitution, hsubst⟩ := cmp_exists_substitution_of_model hq F model mach hbase o ho
      hzero kind hkind (fun _ => 0) hconstant0 hfactsN parameters.termCap hterm
      parameters.constant htermConstant parameters.retainedPower parameters.constant hsaving
      hconstant
    refine ⟨substitution, ?_⟩
    convert hsubst using 3
    unfold intervalSum
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
    intro n hn
    have hfloor (label : LocalLabel (templates index).shape) :
        Int.floor (cmpLabelInput mach P (fun _ => m) b label ((A : ℤ) + (n : ℤ))) =
          intEval P (m * (A + n)) + b (mach label.2.1) := by
      rw [show (A : ℤ) + (n : ℤ) = ((A + n : ℕ) : ℤ) by push_cast; ring]
      exact cmpLabelInput_floor mach hPint (fun _ => m) b label (A + n)
    have hrange (label : LocalLabel (templates index).shape) :
        0 ≤ Int.floor (cmpLabelInput mach P (fun _ => m) b label ((A : ℤ) + (n : ℤ))) ∧
        Int.floor (cmpLabelInput mach P (fun _ => m) b label ((A : ℤ) + (n : ℤ))) <
          (localBaseRadix (templates index).fixed (localEpsilon (templates index).fixed)
            model.configuration.scale label.2.1 : ℤ) ^
          localUpperHeight (templates index).fixed (localEpsilon (templates index).fixed)
            model.configuration.scale label.2.1 := by
      refine ⟨?_, htrunc n hn label⟩
      rw [hfloor]
      have hnonneg := (hcell n hn).2.2 (mach label.2.1)
      rw [show polynomial (mach label.2.1) = cmpTypeISignPolynomial P m b (mach label.2.1)
        from rfl, cmpTypeISignPolynomial_eval_natCast hPint] at hnonneg
      exact_mod_cast hnonneg
    rw [cmpPeriodicValue_eq_of_range hq F _ _ mach o kind (fun _ => 0) _ _ _ hrange]
    simp only [hfloor]
    have hprod := hlabel.prod_comp (fun a => cmpRow hq F o a (cmpKind sel structured a)
      (intEval P (m * (A + n)) + b a).toNat)
    simp only [value, conjugatePow, kind] at hprod ⊢
    rw [hprod, show ((A : ℤ) + (n : ℤ)).toNat = A + n by omega, mul_comm]
  choose model substitution hsubst using hpiece
  have hcard : Fintype.card (PolynomialSignIndex polynomial) ≤ 2 * (t * P.natDegree) + 1 := by
    have h := polynomialSignIndex_card_le polynomial
    have hdeg : ∑ a, (polynomial a).natDegree ≤ t * P.natDegree := by
      calc ∑ a, (polynomial a).natDegree ≤ ∑ _a : Fin t, P.natDegree :=
            Finset.sum_le_sum fun a _ => cmpTypeISignPolynomial_natDegree_le P m b a
        _ = t * P.natDegree := by simp
    omega
  have hcard' : 2 * (polynomialRootCut polynomial).card + 1 ≤ 2 * (t * P.natDegree) + 1 := by
    simpa only [Fintype.card_fin] using hcard
  refine ⟨{ pieceCount := 2 * (polynomialRootCut polynomial).card + 1
            pieceCount_le := hcard'.trans hcap
            templateIndex := fun _ => index
            configuration := fun idx => (model idx).configuration
            substitution := fun idx => substitution idx
            translation_error := ?_ }⟩
  have hsource : ((m : ℂ) / (X : ℂ)) * typeISum (cmpSelSeq hq F sel structured o P b Q) interval m =
      ∑ idx : PolynomialSignIndex polynomial, ((Y : ℝ) : ℂ)⁻¹ *
        intervalSum (polynomialSignIntervalStart polynomial original idx : ℤ)
          (polynomialSignIntervalLength polynomial original idx) value := by
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro idx _
    congr 1
    simp only [Y, Complex.ofReal_div, Complex.ofReal_natCast, inv_div]
  rw [hsource, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ idx : PolynomialSignIndex polynomial, errorConstant * X ^ (-parameters.errorPower) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => hsubst idx)
    _ = ((2 * (polynomialRootCut polynomial).card + 1 : ℕ) : ℝ) *
          (errorConstant * X ^ (-parameters.errorPower)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((2 * (t * P.natDegree) + 1 : ℕ) : ℝ) *
          (errorConstant * X ^ (-parameters.errorPower)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard')
          (mul_nonneg herrorConstant (Real.rpow_nonneg hXpos.le _))
    _ ≤ parameters.constant * X ^ (-parameters.errorPower) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hconstantError (Real.rpow_nonneg hXpos.le _)

end GelfondSarnak.AutomaticOrbits
