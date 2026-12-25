import GelfondSarnak.AutomaticOrbits.ComparePreparation
import GelfondSarnak.AutomaticOrbits.ComparePolyFamily

/-!
# The reduction to local data, split by degree; degree at least two

Paper, §`b:comparison-reduction`: "For `s ≥ 2` use `L = 1` and the positive weighted
translation `(b:sp-trans)`; its data and tests are specified in §`b:rational-models`. For `s = 1`
use the unweighted translation of §`b:affine-models`."

`CmpSelPreparationConclusion` is the body of `CmpSelPreparationStatement` for fixed data;
`cmpSelPreparation_of_degrees` splits the statement into degree one and degree at least two, and
`cmpSelPreparation_poly` proves the case of degree at least two: two templates (one and two
groups), the Type-I and Type-II model families of Theorem B's preparation, and the assemblies of
`CompareTypeIAssembly` and `CompareTypeIIAssembly`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Arithmetic Transfer Local

/-- The body of `CmpSelPreparationStatement` for fixed bases, automata, polynomial, shift exponent,
twist degree, selected base and structured set. -/
def CmpSelPreparationConclusion {t : ℕ} (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a)
    (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (P : Polynomial ℚ) (B₀ : ℝ)
    (k : ℕ) (sel : Fin t) (structured : Fin t → Bool) : Prop :=
  ∃ (templateCount : ℕ) (templates : Fin templateCount → CmpTemplate)
    (parameters : CmpParameters) (c ρ D X₀ : ℝ), 0 < c ∧ c ≤ 1 / 4 ∧ 0 < ρ ∧ 0 ≤ D ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
    ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
      (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
    ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
      (∀ (interval : SummationInterval X) (m : ℕ), 1 ≤ m → (m : ℝ) ≤ (X ^ c) ^ 2 →
        Nonempty (CmpTranslation templates parameters X
          (((m : ℂ) / (X : ℂ)) *
            typeISum (cmpSelSeq hq F sel structured o P b Q) interval m))) ∧
      ∀ (interval : SummationInterval X) (Mb Y : ℕ), 1 ≤ Mb → 1 ≤ Y →
        X ^ c / 2 < (Mb : ℝ) → X ^ c / 2 < (Y : ℝ) →
        X / 4 < (Mb : ℝ) * (Y : ℝ) → (Mb : ℝ) * (Y : ℝ) < 2 * X →
        ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ D * (Mb : ℝ) ^ 2 * X ^ (-ρ) ∧
          ∀ m₁ ∈ Finset.Ico Mb (2 * Mb), ∀ m₂ ∈ Finset.Ico Mb (2 * Mb), (m₁, m₂) ∉ bad →
            Nonempty (CmpTranslation templates parameters X
              ((Y : ℂ)⁻¹ * rowCorrelation (Finset.Ico Y (2 * Y))
                (productCutoffKernel (cmpSelSeq hq F sel structured o P b Q)
                  (interval.indices : Set ℕ)) m₁ m₂))

/-- The degree-one case of the preparation (§`b:affine-models`). -/
def CmpSelPreparationAffineStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
  ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)),
  ∀ P : Polynomial ℚ, IntegerValued P → P.natDegree = 1 → 0 < P.leadingCoeff →
  ∀ B₀ : ℝ, 0 < B₀ → ∀ k : ℕ, ∀ (sel : Fin t) (structured : Fin t → Bool),
    CmpSelPreparationConclusion q hq S M F P B₀ k sel structured

/-- The case of degree at least two of the preparation (§`b:rational-models`). -/
def CmpSelPreparationPolyStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
  ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)),
  ∀ P : Polynomial ℚ, IntegerValued P → 2 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ B₀ : ℝ, 0 < B₀ → ∀ k : ℕ, ∀ (sel : Fin t) (structured : Fin t → Bool),
    CmpSelPreparationConclusion q hq S M F P B₀ k sel structured

/-- The preparation splits by degree. -/
theorem cmpSelPreparation_of_degrees (hpoly : CmpSelPreparationPolyStatement)
    (haffine : CmpSelPreparationAffineStatement) : CmpSelPreparationStatement := by
  intro t q hq hind S _ _ M F P hPint hdeg hlc B₀ hB₀ k sel structured
  rcases Nat.lt_or_ge P.natDegree 2 with h | h
  · exact haffine t q hq hind S M F P hPint (by omega) hlc B₀ hB₀ k sel structured
  · exact hpoly t q hq hind S M F P hPint h hlc B₀ hB₀ k sel structured

/-- Paper: §`b:comparison-reduction` with §`b:rational-models`: the preparation in degree at
least two. -/
theorem cmpSelPreparation_poly : CmpSelPreparationPolyStatement := by
  intro t q hq hind S _ _ M F P hPint hdeg hlc B₀ hB₀ k sel structured
  obtain ⟨fixedI, c, spI, eCI, ePI, XI, hc, hc4, hspI, heCI, hePI, hretI, hrefI, hfamI⟩ :=
    cmp_poly_typeI_family hq hind sel P hdeg hlc B₀ hB₀ k
  obtain ⟨fixedII, spII, eCII, ePII, D, ρ, XII, hspII, heCII, hePII, hD, hρ, hretII, hrefII,
    hfamII⟩ := cmp_poly_typeII_family hq hind sel P hdeg hlc B₀ hB₀ k c hc hc4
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

end GelfondSarnak.AutomaticOrbits
