import GelfondSarnak.AutomaticOrbits.ComparePolyPreparation
import GelfondSarnak.AutomaticOrbits.CompareAffineTypeII

/-!
# The reduction to local data in every degree

Paper, §`b:comparison-reduction` with §`b:rational-models` and §`b:affine-models`.

* `cmpSelPreparation_of_families`: two model families (one and two groups, one position per
  base, the selected base as reference base, retained set `{reference}`) give the preparation
  conclusion; this is the assembly of `cmpSelPreparation_poly` for an arbitrary shape degree;
* `cmpSelPreparation_affine`: the degree-one case, from the affine model families;
* `cmpSelPreparation_holds : CmpSelPreparationStatement`, without hypotheses.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Arithmetic Transfer Local

/-- Paper: §`b:comparison-reduction`, "Closing the comparison". The two templates of one and
two groups with their model families, the scale facts of the boundary-state expansion and the
assemblies `cmp_typeI_translation_of_family`, `cmp_typeII_translation_of_family` give the
preparation conclusion. -/
theorem cmpSelPreparation_of_families {t : ℕ} (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a)
    (hind : MulIndependentBases q)
    (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (P : Polynomial ℚ)
    (hPint : IntegerValued P) (B₀ : ℝ) (k : ℕ) (sel : Fin t) (structured : Fin t → Bool)
    (d : ℕ) (hd : 1 ≤ d)
    (fixedI : LocalFixed (globalLocalShape (cmpGlobalData q hq hind sel k) d 1 hd (Or.inl rfl)))
    (fixedII : LocalFixed (globalLocalShape (cmpGlobalData q hq hind sel k) d 2 hd (Or.inr rfl)))
    {c spI eCI ePI XI spII eCII ePII D ρ XII : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4)
    (hspI : 0 < spI) (heCI : 0 ≤ eCI) (hePI : 0 < ePI)
    (hspII : 0 < spII) (heCII : 0 ≤ eCII) (hePII : 0 < ePII) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hretI : fixedI.retained = {fixedI.reference}) (hrefI : fixedI.reference.2.1 = sel)
    (hretII : fixedII.retained = {fixedII.reference}) (hrefII : fixedII.reference.2.1 = sel)
    (hfamI : CmpTypeIModelFamily ⟨_, fixedI⟩ (fun a => a) P B₀ k c spI eCI ePI XI)
    (hfamII : CmpTypeIIModelFamily ⟨_, fixedII⟩ (fun g => g) (fun a => a) P B₀ k c spII eCII
      ePII D ρ XII) :
    CmpSelPreparationConclusion q hq S M F P B₀ k sel structured := by
  let tI : CmpTemplate := ⟨_, fixedI⟩
  let tII : CmpTemplate := ⟨_, fixedII⟩
  let templates : Fin 2 → CmpTemplate := ![tI, tII]
  obtain ⟨savI, conI, hsavI, hconI, hfactsI⟩ :=
    cmp_eventually_scaleFacts hq F fixedI (fun a => a) (fun _ => rfl) hretI
  obtain ⟨savII, conII, hsavII, hconII, hfactsII⟩ :=
    cmp_eventually_scaleFacts hq F fixedII (fun a => a) (fun _ => rfl) hretII
  let R : ℕ := Finset.univ.sup fun c : Fin t => Fintype.card (Automaton.ImageState (S := S c))
  let termI : ℕ := (R ^ localHeightCap fixedI) ^ (Fintype.card (LocalLabel tI.shape) + 1)
  let termII : ℕ := (R ^ localHeightCap fixedII) ^ (Fintype.card (LocalLabel tII.shape) + 1)
  let cap : ℕ := 2 * (2 * t * P.natDegree) + 1
  let constant : ℝ := 1 + ((termI + termII : ℕ) : ℝ) + (cap : ℝ) * (eCI + eCII) + conI + conII
  have hcapI : ((2 * (t * P.natDegree) + 1 : ℕ) : ℝ) ≤ (cap : ℝ) := by
    have : 2 * (t * P.natDegree) + 1 ≤ cap := by
      simp only [cap]
      nlinarith [Nat.zero_le (t * P.natDegree)]
    exact_mod_cast this
  have hcap0 : (0 : ℝ) ≤ cap := Nat.cast_nonneg _
  have hterm0 : (0 : ℝ) ≤ ((termI + termII : ℕ) : ℝ) := Nat.cast_nonneg _
  have hconstant1 : 1 ≤ constant := by
    simp only [constant]
    nlinarith [mul_nonneg hcap0 (add_nonneg heCI heCII)]
  let parameters : CmpParameters :=
    { scalePower := min spI spII
      scalePower_pos := lt_min hspI hspII
      errorPower := min ePI ePII
      errorPower_pos := lt_min hePI hePII
      retainedPower := min savI savII
      retainedPower_pos := lt_min hsavI hsavII
      constant := constant
      constant_ge_one := hconstant1
      configurationCap := cap
      termCap := max termI termII }
  have htermConstant : ((max termI termII : ℕ) : ℝ) ≤ constant := by
    have h1 : ((max termI termII : ℕ) : ℝ) ≤ ((termI + termII : ℕ) : ℝ) := by
      exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    simp only [constant]
    nlinarith [mul_nonneg hcap0 (add_nonneg heCI heCII)]
  have hconstantI : ((2 * (t * P.natDegree) + 1 : ℕ) : ℝ) * eCI ≤ constant := by
    have h1 := mul_le_mul_of_nonneg_right hcapI heCI
    simp only [constant]
    nlinarith [mul_nonneg hcap0 heCII]
  have hconstantII : ((2 * (2 * t * P.natDegree) + 1 : ℕ) : ℝ) * eCII ≤ constant := by
    simp only [constant]
    nlinarith [mul_nonneg hcap0 heCI]
  have hconI' : conI ≤ constant := by
    simp only [constant]
    nlinarith [mul_nonneg hcap0 (add_nonneg heCI heCII)]
  have hconII' : conII ≤ constant := by
    simp only [constant]
    nlinarith [mul_nonneg hcap0 (add_nonneg heCI heCII)]
  obtain ⟨X₁, _, hI⟩ := cmp_typeI_translation_of_family hq F templates 0 parameters
    (fun a => a) (fun _ => rfl) (cmp_label_base_bijective rfl (fun _ => rfl)) sel hrefI
    structured P hPint B₀ k hfamI hspI (min_le_left _ _) (min_le_left _ _) heCI
    (by simp only [parameters, cap]; nlinarith [Nat.zero_le (t * P.natDegree)])
    hconstantI hconI.le hfactsI (le_max_left _ _) htermConstant (min_le_left _ _) hconI'
  obtain ⟨X₂, _, hII⟩ := cmp_typeII_translation_of_family hq F templates 1 parameters
    (fun g => g) (fun a => a) (fun _ => rfl) (cmp_label_group_base_bijective (fun _ => rfl))
    sel hrefII structured P hPint B₀ k hfamII hspII (min_le_right _ _) (min_le_right _ _) heCII
    le_rfl hconstantII hconII.le hfactsII (le_max_right _ _) htermConstant (min_le_right _ _)
    hconII'
  refine ⟨2, templates, parameters, c, ρ, D, max X₁ X₂, hc, hc4, hρ, hD, ?_⟩
  intro X hX b hb o ho hzero Q hQ
  exact ⟨fun interval m hm hmc =>
      hI X (le_trans (le_max_left _ _) hX) b hb o ho hzero Q hQ interval m hm hmc,
    fun interval Mb Y hMb hY hMbc hYc hlow hup =>
      hII X (le_trans (le_max_right _ _) hX) b hb o ho hzero Q hQ interval Mb Y hMb hY hMbc
        hYc hlow hup⟩

/-- Paper: §`b:comparison-reduction` with §`b:affine-models`: the preparation in degree one. -/
theorem cmpSelPreparation_affine : CmpSelPreparationAffineStatement := by
  intro t q hq hind S _ _ M F P hPint hdeg hlc B₀ hB₀ k sel structured
  obtain ⟨fixedI, spI, eCI, ePI, XI, hspI, heCI, hePI, hretI, hrefI, hfamI⟩ :=
    cmp_affine_typeI_family hq hind sel P hdeg hlc B₀ hB₀ k
  obtain ⟨fixedII, spII, eCII, ePII, D, ρ, XII, hspII, heCII, hePII, hD, hρ, hretII, hrefII,
    hfamII⟩ := cmp_affine_typeII_family hq hind sel P hdeg hlc B₀ hB₀ k
  exact cmpSelPreparation_of_families q hq hind S M F P hPint B₀ k sel structured 1 le_rfl
    fixedI fixedII (by norm_num [cmpAffineC]) (by norm_num [cmpAffineC]) hspI heCI hePI hspII
    heCII hePII hD hρ hretI hrefI hretII hrefII hfamI hfamII

/-- Paper: §`b:comparison-reduction`, §`b:rational-models`, §`b:affine-models`: the reduction of
`b:z1-comparison` to local data holds in every degree. -/
theorem cmpSelPreparation_holds : CmpSelPreparationStatement :=
  cmpSelPreparation_of_degrees cmpSelPreparation_poly cmpSelPreparation_affine

end GelfondSarnak.AutomaticOrbits
