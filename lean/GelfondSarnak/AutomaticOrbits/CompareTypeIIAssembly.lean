import GelfondSarnak.AutomaticOrbits.CompareTypeIAssembly

/-!
# Type II: from cell models to the comparison translation

Paper, §`b:comparison-reduction`, Type II. Let `M, Y > U/2`, `X/4 < MY < 2X`, and
`m₁, m₂ ∈ [M, 2M)`. Off `O(M² X^{-δ})` pairs (independent of the interval `J`), the inner
variable of the correlation of the product-cutoff kernels is cut at the roots of `P(m_i n) + b_a`,
retaining nonnegative inputs. On every remaining interval a truncated local model with two groups
(`CmpTypeIIModelFamily`; the second group is conjugated and the twist is differenced between the
groups) gives one exact substitution; their sum is a `CmpTranslation` of the normalized
correlation.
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

/-- Paper: §`b:comparison-reduction`, Type II. For the factor-four ranges of `M_b` and `Y` there
is a set of at most `D M_b² X^{-ρ}` pairs off which, on every original subinterval of `[Y, 2Y]`,
the comparison inputs `P(m_g n) + b_a` of both groups and the differenced twist
`Q(m₁ n) − Q(m₂ n)` have a truncated local model. Uniform in `X ≥ X₀`, `|b_a| ≤ X^{B₀}` and
`deg Q ≤ k`. -/
def CmpTypeIIModelFamily (template : CmpTemplate) (grp : Fin template.shape.groups → Fin 2)
    (mach : Fin template.shape.baseCount → Fin t) (P : Polynomial ℚ) (B₀ : ℝ) (k : ℕ)
    (c scalePower errorConstant errorPower D ρ X₀ : ℝ) : Prop :=
  ∀ X : ℝ, X₀ ≤ X → ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
  ∀ (Mb Y : ℕ), 1 ≤ Mb → 1 ≤ Y → X ^ c / 2 < (Mb : ℝ) → X ^ c / 2 < (Y : ℝ) →
    X / 4 < (Mb : ℝ) * (Y : ℝ) → (Mb : ℝ) * (Y : ℝ) < 2 * X →
  ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ D * (Mb : ℝ) ^ 2 * X ^ (-ρ) ∧
    ∀ m₁ ∈ Finset.Ico Mb (2 * Mb), ∀ m₂ ∈ Finset.Ico Mb (2 * Mb), (m₁, m₂) ∉ bad →
    ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
    ∀ (A : ℤ) (L : ℕ),
      (∀ n ∈ Finset.range L, (Y : ℝ) ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧
        ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * (Y : ℝ)) →
    ∃ model : CmpModel template X scalePower
        (cmpLabelInput mach P (fun g => twoGroupMultiplier m₁ m₂ (grp g)) b)
        (fun n => Q.eval ((m₁ : ℝ) * (n : ℝ)) - Q.eval ((m₂ : ℝ) * (n : ℝ)))
        (fun G => (((Y : ℝ) : ℝ) : ℂ)⁻¹ * intervalSum A L G)
        (errorConstant * X ^ (-errorPower)),
      CmpTruncated template.fixed model.configuration.scale
        (cmpLabelInput mach P (fun g => twoGroupMultiplier m₁ m₂ (grp g)) b) A L

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
theorem cmp_twoGroupMultiplier_zero (m₁ m₂ : ℕ) : twoGroupMultiplier m₁ m₂ 0 = m₁ := rfl

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
theorem cmp_twoGroupMultiplier_one (m₁ m₂ : ℕ) : twoGroupMultiplier m₁ m₂ 1 = m₂ := rfl

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
theorem cmp_e_sub_eq (x y : ℝ) : e (x - y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
/-- The two-sided product-cutoff columns form an interval inside `[Y, 2Y]`. -/
theorem cmp_typeII_original_interval {X : ℝ} (interval : SummationInterval X) (Y m₁ m₂ : ℕ) :
    Set.OrdConnected
        (((Finset.Ico Y (2 * Y)).filter (fun n => m₁ * n ∈ (interval.indices : Set ℕ) ∧
          m₂ * n ∈ (interval.indices : Set ℕ)) : Finset ℕ) : Set ℕ) ∧
      ∀ n ∈ (Finset.Ico Y (2 * Y)).filter (fun n => m₁ * n ∈ (interval.indices : Set ℕ) ∧
          m₂ * n ∈ (interval.indices : Set ℕ)),
        (Y : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (Y : ℝ) := by
  constructor
  · constructor
    intro first hfirst last hlast middle hmiddle
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Ico, Finset.mem_coe] at hfirst hlast ⊢
    refine ⟨⟨hfirst.1.1.trans hmiddle.1, lt_of_le_of_lt hmiddle.2 hlast.1.2⟩, ?_, ?_⟩
    · exact interval.orderConnected.out hfirst.2.1 hlast.2.1
        ⟨Nat.mul_le_mul_left m₁ hmiddle.1, Nat.mul_le_mul_left m₁ hmiddle.2⟩
    · exact interval.orderConnected.out hfirst.2.2 hlast.2.2
        ⟨Nat.mul_le_mul_left m₂ hmiddle.1, Nat.mul_le_mul_left m₂ hmiddle.2⟩
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIco, _⟩
    rcases Finset.mem_Ico.mp hIco with ⟨h1, h2⟩
    constructor
    · exact_mod_cast h1
    · have : n ≤ 2 * Y := h2.le
      exact_mod_cast this

/-- Paper: §`b:comparison-reduction`, Type II, closing step. -/
theorem cmp_typeII_translation_of_family {templateCount : ℕ}
    (templates : Fin templateCount → CmpTemplate) (index : Fin templateCount)
    (parameters : CmpParameters)
    (grp : Fin (templates index).shape.groups → Fin 2)
    (mach : Fin (templates index).shape.baseCount → Fin t)
    (hbase : ∀ a, (templates index).shape.base a = q (mach a))
    (hlabel : Function.Bijective
      (fun label : LocalLabel (templates index).shape => (grp label.1, mach label.2.1)))
    (sel : Fin t) (hsel : mach (templates index).fixed.reference.2.1 = sel)
    (structured : Fin t → Bool)
    (P : Polynomial ℚ) (hPint : IntegerValued P) (B₀ : ℝ) (k : ℕ)
    {c scalePower errorConstant errorPower D ρ X₀ : ℝ}
    (hfamily : CmpTypeIIModelFamily (templates index) grp mach P B₀ k c scalePower
      errorConstant errorPower D ρ X₀)
    (hscalePos : 0 < scalePower) (hscalePower : parameters.scalePower ≤ scalePower)
    (herrorPower : parameters.errorPower ≤ errorPower) (herrorConstant : 0 ≤ errorConstant)
    (hcap : 2 * (2 * t * P.natDegree) + 1 ≤ parameters.configurationCap)
    (hconstantError : ((2 * (2 * t * P.natDegree) + 1 : ℕ) : ℝ) * errorConstant ≤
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
    ∀ (interval : SummationInterval X) (Mb Y : ℕ), 1 ≤ Mb → 1 ≤ Y →
      X ^ c / 2 < (Mb : ℝ) → X ^ c / 2 < (Y : ℝ) →
      X / 4 < (Mb : ℝ) * (Y : ℝ) → (Mb : ℝ) * (Y : ℝ) < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ D * (Mb : ℝ) ^ 2 * X ^ (-ρ) ∧
        ∀ m₁ ∈ Finset.Ico Mb (2 * Mb), ∀ m₂ ∈ Finset.Ico Mb (2 * Mb), (m₁, m₂) ∉ bad →
          Nonempty (CmpTranslation templates parameters X
            ((Y : ℂ)⁻¹ * rowCorrelation (Finset.Ico Y (2 * Y))
              (productCutoffKernel (cmpSelSeq hq F sel structured o P b Q)
                (interval.indices : Set ℕ)) m₁ m₂)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hfacts
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (max X₀ 1)).and
      ((tendsto_rpow_atTop hscalePos).eventually (Filter.eventually_ge_atTop N₀)))
  refine ⟨max X₁ 1, le_max_right _ _, ?_⟩
  intro X hX b hb o ho hzero Q hQ interval Mb Y hMb hY hMbc hYc hlow hup
  obtain ⟨hXX₀, hXN₀⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hXX₀
  have hXX0 : X₀ ≤ X := le_trans (le_max_left _ _) hXX₀
  have hXpos : 0 < X := by linarith
  obtain ⟨bad, hbad, hgood⟩ := hfamily X hXX0 b hb Mb Y hMb hY hMbc hYc hlow hup
  refine ⟨bad, hbad, ?_⟩
  intro m₁ hm₁ m₂ hm₂ hpair
  let polynomial : Fin 2 × Fin t → Polynomial ℝ :=
    fun ga => cmpTypeISignPolynomial P (twoGroupMultiplier m₁ m₂ ga.1) b ga.2
  let original : Finset ℕ := (Finset.Ico Y (2 * Y)).filter
    (fun n => m₁ * n ∈ (interval.indices : Set ℕ) ∧ m₂ * n ∈ (interval.indices : Set ℕ))
  obtain ⟨horiginal, hbound⟩ := cmp_typeII_original_interval interval Y m₁ m₂
  let kind : LocalLabel (templates index).shape → ComparisonRowKind :=
    fun label => cmpKind sel structured (mach label.2.1)
  have hkind : kind (templates index).fixed.reference = .balanced := by
    simp only [kind, hsel, cmpKind_sel]
  let parity : LocalLabel (templates index).shape → ℕ := fun label => (grp label.1).val
  let row : ℕ → ℤ → ℂ := fun m n =>
    ∏ a, cmpRow hq F o a (cmpKind sel structured a) (intEval P (m * n.toNat) + b a).toNat
  let value : ℤ → ℂ := fun n =>
    (row m₁ n * e (Q.eval ((m₁ : ℝ) * (n : ℝ)))) *
      conj (row m₂ n * e (Q.eval ((m₂ : ℝ) * (n : ℝ))))
  have hfloorPoly (ga : Fin 2 × Fin t) (n : ℕ) :
      Int.floor ((polynomial ga).eval (n : ℝ)) =
        intEval P (twoGroupMultiplier m₁ m₂ ga.1 * n) + b ga.2 := by
    rw [show polynomial ga = cmpTypeISignPolynomial P (twoGroupMultiplier m₁ m₂ ga.1) b ga.2
      from rfl, cmpTypeISignPolynomial_eval_natCast hPint, Int.floor_intCast]
  -- The sign cut of the correlation.
  have hsum : rowCorrelation (Finset.Ico Y (2 * Y))
      (productCutoffKernel (cmpSelSeq hq F sel structured o P b Q)
        (interval.indices : Set ℕ)) m₁ m₂ =
      ∑ idx : PolynomialSignIndex polynomial,
        intervalSum (polynomialSignIntervalStart polynomial original idx : ℤ)
          (polynomialSignIntervalLength polynomial original idx) value := by
    rw [productCutoff_correlation]
    have hcut := sum_zeroExtended_polynomial_eq_int_intervals polynomial original horiginal value
    refine Eq.trans ?_ hcut
    refine Finset.sum_congr (Finset.ext fun n => by simp [original]) ?_
    intro n _
    rw [cmpSelSeq_eq, cmpSelSeq_eq]
    by_cases h1 : ∀ a, 0 ≤ intEval P (m₁ * n) + b a
    · by_cases h2 : ∀ a, 0 ≤ intEval P (m₂ * n) + b a
      · have hall : ∀ ga : Fin 2 × Fin t, 0 ≤ Int.floor ((polynomial ga).eval (n : ℝ)) := by
          intro ga
          rw [hfloorPoly]
          rcases ga with ⟨g, a⟩
          fin_cases g
          · exact h1 a
          · exact h2 a
        rw [if_pos h1, if_pos h2, if_pos hall]
        simp only [value, row, Int.toNat_natCast, Int.cast_natCast, Nat.cast_mul]
      · have hnot : ¬ ∀ ga : Fin 2 × Fin t, 0 ≤ Int.floor ((polynomial ga).eval (n : ℝ)) := by
          intro h
          apply h2
          intro a
          have := h (1, a)
          rwa [hfloorPoly] at this
        rw [if_neg h2, if_neg hnot, map_zero, mul_zero]
    · have hnot : ¬ ∀ ga : Fin 2 × Fin t, 0 ≤ Int.floor ((polynomial ga).eval (n : ℝ)) := by
        intro h
        apply h1
        intro a
        have := h (0, a)
        rwa [hfloorPoly] at this
      rw [if_neg h1, if_neg hnot, zero_mul]
  -- One substitution per cell.
  have hpiece : ∀ idx : PolynomialSignIndex polynomial,
      ∃ model : CmpModel (templates index) X parameters.scalePower
          (cmpLabelInput mach P (fun g => twoGroupMultiplier m₁ m₂ (grp g)) b)
          (fun n => Q.eval ((m₁ : ℝ) * (n : ℝ)) - Q.eval ((m₂ : ℝ) * (n : ℝ)))
          (fun G => (((Y : ℝ) : ℝ) : ℂ)⁻¹ *
            intervalSum (polynomialSignIntervalStart polynomial original idx : ℤ)
              (polynomialSignIntervalLength polynomial original idx) G)
          (errorConstant * X ^ (-parameters.errorPower)),
      ∃ substitution : CmpSubstitution model.configuration parameters.termCap
          parameters.constant parameters.retainedPower parameters.constant,
        ‖(((Y : ℝ) : ℝ) : ℂ)⁻¹ *
            intervalSum (polynomialSignIntervalStart polynomial original idx : ℤ)
              (polynomialSignIntervalLength polynomial original idx) value -
          cmpSubstitutionMean substitution‖ ≤ errorConstant * X ^ (-parameters.errorPower) := by
    intro idx
    let A : ℕ := polynomialSignIntervalStart polynomial original idx
    let L : ℕ := polynomialSignIntervalLength polynomial original idx
    have hcell (n : ℕ) (hn : n ∈ Finset.range L) :=
      polynomialSignInterval_bounds polynomial original horiginal hbound idx hn
    obtain ⟨model₀, htrunc⟩ := hgood m₁ hm₁ m₂ hm₂ hpair Q hQ (A : ℤ) L (by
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
      hzero kind hkind parity hconstant0 hfactsN parameters.termCap hterm
      parameters.constant htermConstant parameters.retainedPower parameters.constant hsaving
      hconstant
    refine ⟨substitution, ?_⟩
    convert hsubst using 3
    unfold intervalSum
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
    intro n hn
    have hfloor (label : LocalLabel (templates index).shape) :
        Int.floor (cmpLabelInput mach P (fun g => twoGroupMultiplier m₁ m₂ (grp g)) b label
          ((A : ℤ) + (n : ℤ))) =
          intEval P (twoGroupMultiplier m₁ m₂ (grp label.1) * (A + n)) + b (mach label.2.1) := by
      rw [show (A : ℤ) + (n : ℤ) = ((A + n : ℕ) : ℤ) by push_cast; ring]
      exact cmpLabelInput_floor mach hPint (fun g => twoGroupMultiplier m₁ m₂ (grp g)) b label
        (A + n)
    have hrange (label : LocalLabel (templates index).shape) :
        0 ≤ Int.floor (cmpLabelInput mach P (fun g => twoGroupMultiplier m₁ m₂ (grp g)) b label
          ((A : ℤ) + (n : ℤ))) ∧
        Int.floor (cmpLabelInput mach P (fun g => twoGroupMultiplier m₁ m₂ (grp g)) b label
          ((A : ℤ) + (n : ℤ))) <
          (localBaseRadix (templates index).fixed (localEpsilon (templates index).fixed)
            model.configuration.scale label.2.1 : ℤ) ^
          localUpperHeight (templates index).fixed (localEpsilon (templates index).fixed)
            model.configuration.scale label.2.1 := by
      refine ⟨?_, htrunc n hn label⟩
      rw [hfloor]
      have hnonneg := (hcell n hn).2.2 (grp label.1, mach label.2.1)
      have hfl := hfloorPoly (grp label.1, mach label.2.1) (A + n)
      have h0 := Int.floor_nonneg.mpr hnonneg
      rw [hfl] at h0
      exact h0
    rw [cmpPeriodicValue_eq_of_range hq F _ _ mach o kind parity _ _ _ hrange]
    simp only [hfloor]
    have hprod := hlabel.prod_comp (fun ga : Fin 2 × Fin t => conjugatePow ga.1.val
      (cmpRow hq F o ga.2 (cmpKind sel structured ga.2)
        (intEval P (twoGroupMultiplier m₁ m₂ ga.1 * (A + n)) + b ga.2).toNat))
    simp only [kind, parity] at hprod ⊢
    rw [hprod, Fintype.prod_prod_type, Fin.prod_univ_two]
    have htoNat : ((polynomialSignIntervalStart polynomial original idx : ℤ) + (n : ℤ)).toNat =
        polynomialSignIntervalStart polynomial original idx + n := by omega
    simp only [value, row, htoNat, cmp_twoGroupMultiplier_zero, cmp_twoGroupMultiplier_one,
      conjugatePow, cmp_e_sub_eq, map_mul, map_prod]
    push_cast
    ring
  choose model substitution hsubst using hpiece
  have hcard : Fintype.card (PolynomialSignIndex polynomial) ≤
      2 * (2 * t * P.natDegree) + 1 := by
    have h := polynomialSignIndex_card_le polynomial
    have hdeg : ∑ ga, (polynomial ga).natDegree ≤ 2 * t * P.natDegree := by
      calc ∑ ga, (polynomial ga).natDegree ≤ ∑ _ga : Fin 2 × Fin t, P.natDegree :=
            Finset.sum_le_sum fun ga _ => cmpTypeISignPolynomial_natDegree_le P _ b ga.2
        _ = 2 * t * P.natDegree := by simp [Fintype.card_prod]
    omega
  have hcard' : 2 * (polynomialRootCut polynomial).card + 1 ≤
      2 * (2 * t * P.natDegree) + 1 := by
    simpa only [Fintype.card_fin] using hcard
  refine ⟨{ pieceCount := 2 * (polynomialRootCut polynomial).card + 1
            pieceCount_le := hcard'.trans hcap
            templateIndex := fun _ => index
            configuration := fun idx => (model idx).configuration
            substitution := fun idx => substitution idx
            translation_error := ?_ }⟩
  have hsource : (Y : ℂ)⁻¹ * rowCorrelation (Finset.Ico Y (2 * Y))
      (productCutoffKernel (cmpSelSeq hq F sel structured o P b Q)
        (interval.indices : Set ℕ)) m₁ m₂ =
      ∑ idx : PolynomialSignIndex polynomial, (((Y : ℝ) : ℝ) : ℂ)⁻¹ *
        intervalSum (polynomialSignIntervalStart polynomial original idx : ℤ)
          (polynomialSignIntervalLength polynomial original idx) value := by
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro idx _
    rw [Complex.ofReal_natCast]
  rw [hsource, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ idx : PolynomialSignIndex polynomial, errorConstant * X ^ (-parameters.errorPower) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => hsubst idx)
    _ = ((2 * (polynomialRootCut polynomial).card + 1 : ℕ) : ℝ) *
          (errorConstant * X ^ (-parameters.errorPower)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((2 * (2 * t * P.natDegree) + 1 : ℕ) : ℝ) *
          (errorConstant * X ^ (-parameters.errorPower)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard')
          (mul_nonneg herrorConstant (Real.rpow_nonneg hXpos.le _))
    _ ≤ parameters.constant * X ^ (-parameters.errorPower) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hconstantError (Real.rpow_nonneg hXpos.le _)

end GelfondSarnak.AutomaticOrbits
