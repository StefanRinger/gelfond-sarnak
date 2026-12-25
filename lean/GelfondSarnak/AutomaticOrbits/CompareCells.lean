import GelfondSarnak.AutomaticOrbits.CompareModelOps
import GelfondSarnak.AutomaticOrbits.CompareClosing
import GelfondSarnak.Local.WindowCounts

/-!
# From local models to substitutions for the comparison sequence

Paper, §`b:comparison-reduction`. This file collects the steps between a local model of the
arithmetic preparation and the exact cell substitution of `b:z1-cells`, common to both types and
both degree ranges:

* the telescoped comparison summand `(1/2) · fdProduct · e(Q)` as the zero-extended product of
  tracked comparison rows (`cmpSelSeq_eq`), with the label inputs `P(m_g n) + b_a`
  (`cmpLabelInput`);
* on an interval where every input is nonnegative and below the full window range the
  periodically extended product is the original product (`cmpPeriodicValue_eq_of_range`);
* the eventual scale facts (heights, term count, retained test) and the substitution of a model
  with its mean bound (`cmp_exists_substitution_of_model`).
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata Targets Local Parameters Polynomial PisotNumeration

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
  {S : Fin t → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
  {M : ∀ a, Automaton (q a) (S a)} (F : ∀ a, ResetFrame (M a))

/-! ## The comparison summand -/

/-- The row kind of base `a` in the telescoped term with selected base `sel`: the balanced row at
`sel`, the structured or the ordinary row elsewhere. -/
def cmpKind (sel : Fin t) (structured : Fin t → Bool) (a : Fin t) : ComparisonRowKind :=
  if a = sel then .balanced else if structured a then .structured else .original

theorem cmpKind_sel (sel : Fin t) (structured : Fin t → Bool) :
    cmpKind sel structured sel = .balanced := by
  simp [cmpKind]

/-- Paper: the balanced row is `(A − V)/2`; the telescoped term with its factor `1/2` is the
zero-extended product of tracked comparison rows. -/
theorem cmp_half_fdProduct (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (P : Polynomial ℚ) (b : Fin t → ℤ) (n : ℕ) :
    (1 / 2 : ℂ) * fdProduct hq F sel structured o P b n =
      if ∀ a, 0 ≤ intEval P n + b a then
        ∏ a, cmpRow hq F o a (cmpKind sel structured a) (intEval P n + b a).toNat
      else 0 := by
  unfold fdProduct
  split_ifs with h
  · rw [← Finset.mul_prod_erase Finset.univ
      (fun a => cmpRow hq F o a (cmpKind sel structured a) (intEval P n + b a).toNat)
      (Finset.mem_univ sel)]
    have hrest : ∀ a ∈ Finset.univ.erase sel,
        cmpRow hq F o a (cmpKind sel structured a) (intEval P n + b a).toNat =
          (if structured a then autStructuredMean (F a) (hq a) (o a) (intEval P n + b a).toNat
            else (M a).lsdOutput (hq a) (o a) (intEval P n + b a).toNat) := by
      intro a ha
      have hne : a ≠ sel := Finset.ne_of_mem_erase ha
      unfold cmpKind
      rw [if_neg hne]
      split_ifs
      · exact cmpRow_structured hq F o a _
      · exact cmpRow_original hq F o a _
    rw [Finset.prod_congr rfl hrest, cmpKind_sel, cmpRow_balanced]
    ring
  · simp

/-- The comparison summand as a zero-extended twisted product of comparison rows. -/
theorem cmpSelSeq_eq (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (P : Polynomial ℚ) (b : Fin t → ℤ) (Q : Polynomial ℝ) (n : ℕ) :
    cmpSelSeq hq F sel structured o P b Q n =
      if ∀ a, 0 ≤ intEval P n + b a then
        (∏ a, cmpRow hq F o a (cmpKind sel structured a) (intEval P n + b a).toNat) *
          e (Q.eval (n : ℝ))
      else 0 := by
  unfold cmpSelSeq
  rw [cmp_half_fdProduct]
  split_ifs <;> simp

/-! ## Label inputs -/

/-- Paper: the local model input `P(m_g n) + b_a` of the label `(g, a, 0)`. -/
def cmpLabelInput {shape : LocalShape} (mach : Fin shape.baseCount → Fin t) (P : Polynomial ℚ)
    (multiplier : Fin shape.groups → ℕ) (b : Fin t → ℤ) (label : LocalLabel shape) (n : ℤ) : ℝ :=
  (P.map (Rat.castHom ℝ)).eval ((multiplier label.1 : ℝ) * (n : ℝ)) + (b (mach label.2.1) : ℝ)

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
theorem cmp_eval_map_natCast {P : Polynomial ℚ} (hP : IntegerValued P) (k : ℕ) :
    (P.map (Rat.castHom ℝ)).eval (k : ℝ) = ((intEval P k : ℤ) : ℝ) := by
  obtain ⟨z, hz⟩ := hP k
  rw [Polynomial.eval_natCast_map, hz, intEval, hz, Int.floor_intCast, map_intCast]

theorem cmpLabelInput_natCast {shape : LocalShape} (mach : Fin shape.baseCount → Fin t)
    {P : Polynomial ℚ} (hP : IntegerValued P) (multiplier : Fin shape.groups → ℕ)
    (b : Fin t → ℤ) (label : LocalLabel shape) (n : ℕ) :
    cmpLabelInput mach P multiplier b label (n : ℤ) =
      ((intEval P (multiplier label.1 * n) + b (mach label.2.1) : ℤ) : ℝ) := by
  unfold cmpLabelInput
  have hcast : (multiplier label.1 : ℝ) * ((n : ℤ) : ℝ) = ((multiplier label.1 * n : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast, cmp_eval_map_natCast hP]
  push_cast
  ring

theorem cmpLabelInput_floor {shape : LocalShape} (mach : Fin shape.baseCount → Fin t)
    {P : Polynomial ℚ} (hP : IntegerValued P) (multiplier : Fin shape.groups → ℕ)
    (b : Fin t → ℤ) (label : LocalLabel shape) (n : ℕ) :
    Int.floor (cmpLabelInput mach P multiplier b label (n : ℤ)) =
      intEval P (multiplier label.1 * n) + b (mach label.2.1) := by
  rw [cmpLabelInput_natCast mach hP, Int.floor_intCast]

/-! ## The periodic extension on the nonnegative truncated range -/

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
theorem cmpPeriodicNat_eq_toNat (Q r : ℕ) (y : ℝ) (h0 : 0 ≤ Int.floor y)
    (h1 : Int.floor y < (Q : ℤ) ^ r) : cmpPeriodicNat Q r y = (Int.floor y).toNat := by
  unfold cmpPeriodicNat
  rw [Int.emod_eq_of_lt h0 h1]

/-- Paper: "the full range contains all original nonnegative inputs": where every label input is
nonnegative and below its full window range, the periodically extended product is the original
product. -/
theorem cmpPeriodicValue_eq_of_range {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (mach : Fin shape.baseCount → Fin t) (o : ∀ a, S a → ℂ)
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    (input : LocalLabel shape → ℤ → ℝ) (phase : ℤ → ℝ) (n : ℤ)
    (hrange : ∀ label, 0 ≤ Int.floor (input label n) ∧
      Int.floor (input label n) < (localBaseRadix fixed (localEpsilon fixed) N label.2.1 : ℤ) ^
        localUpperHeight fixed (localEpsilon fixed) N label.2.1) :
    cmpPeriodicValue hq F fixed N mach o kind parity input phase n =
      e (phase n) * ∏ label, conjugatePow (parity label)
        (cmpRow hq F o (mach label.2.1) (kind label) (Int.floor (input label n)).toNat) := by
  unfold cmpPeriodicValue
  congr 1
  apply Finset.prod_congr rfl
  intro label _
  rw [cmpPeriodicNat_eq_toNat _ _ _ (hrange label).1 (hrange label).2]

/-! ## Scale facts and the substitution of a model -/

/-- The facts used at the scale `N` of a configuration: every lower height is below the upper
height, every upper height is at most `cap`, and every expanded term passes the retained test. -/
def CmpScaleFacts {shape : LocalShape} (fixed : LocalFixed shape)
    (mach : Fin shape.baseCount → Fin t) (saving constant : ℝ) (cap : ℕ) (N : ℝ) : Prop :=
  ∀ grid : LocalGrid fixed (localEpsilon fixed) N,
    (∀ a, grid.lowerHeight a < localUpperHeight fixed (localEpsilon fixed) N a) ∧
    (∀ a, localUpperHeight fixed (localEpsilon fixed) N a ≤ cap) ∧
    ∀ lowerCount higherCount : ℕ, grid.retainedHeight = lowerCount + 1 →
      ∀ term : CmpTerm (M := M) fixed N mach lowerCount higherCount,
        WindowRetainedTest grid (cmpTermTable hq F fixed N mach term) saving constant

/-- The scale facts hold eventually, with one saving and one constant chosen from the fixed
local configuration and the automata. -/
theorem cmp_eventually_scaleFacts {shape : LocalShape} (fixed : LocalFixed shape)
    (mach : Fin shape.baseCount → Fin t) (hbase : ∀ a, shape.base a = q (mach a))
    (hretained : fixed.retained = {fixed.reference}) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in Filter.atTop,
        CmpScaleFacts hq F fixed mach saving constant (localHeightCap fixed) N := by
  obtain ⟨saving, constant, hsaving, hconstant, hret⟩ :=
    cmp_eventually_retained_terms hq F fixed mach hbase hretained
  refine ⟨saving, constant, hsaving, hconstant, ?_⟩
  filter_upwards [hret, eventually_local_height_cap fixed,
    eventually_original_lower_lt_upper fixed] with N hret hcap hlt
  intro grid
  exact ⟨hlt grid, fun a => (hcap grid a).2, hret grid⟩

omit [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] in
/-- The retained test is monotone in its saving and constant. -/
theorem cmp_windowRetainedTest_mono {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    {grid : LocalGrid fixed (localEpsilon fixed) N} {cell : LocalLabel shape → ℕ → ℕ → ℂ}
    {zeta constant zeta' constant' : ℝ} (h : WindowRetainedTest grid cell zeta constant)
    (hconstant0 : 0 ≤ constant) (hzeta : zeta' ≤ zeta) (hconstant : constant ≤ constant') :
    WindowRetainedTest grid cell zeta' constant' := by
  intro Ω _ _ _ measure _ hmass event offset hoffset hmarg
  refine (h Ω measure hmass event offset hoffset hmarg).trans ?_
  have hQ : (1 : ℝ) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) := by
    exact_mod_cast localRadix_positive fixed (localEpsilon fixed) N
  have hpow : Real.rpow (localRadix fixed (localEpsilon fixed) N : ℝ) (-zeta) ≤
      Real.rpow (localRadix fixed (localEpsilon fixed) N : ℝ) (-zeta') :=
    Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hnn : 0 ≤ Real.rpow (localRadix fixed (localEpsilon fixed) N : ℝ) (-zeta') :=
    Real.rpow_nonneg (by linarith) _
  calc constant * Real.rpow (localRadix fixed (localEpsilon fixed) N : ℝ) (-zeta)
      ≤ constant * Real.rpow (localRadix fixed (localEpsilon fixed) N : ℝ) (-zeta') :=
        mul_le_mul_of_nonneg_left hpow hconstant0
    _ ≤ constant' * Real.rpow (localRadix fixed (localEpsilon fixed) N : ℝ) (-zeta') :=
        mul_le_mul_of_nonneg_right hconstant hnn

/-- Paper: Lemma `b:z1-cells`, input side. A local model at a scale with the scale facts has an
exact automatic substitution, with term count and coefficient mass at most the given caps and
the retained test at the given saving and constant, whose mean is the model's source of the
periodically extended product up to the model error. -/
theorem cmp_exists_substitution_of_model {template : CmpTemplate} {X scalePower : ℝ}
    {input : LocalLabel template.shape → ℤ → ℝ} {phase : ℤ → ℝ} {source : (ℤ → ℂ) → ℂ}
    {error : ℝ} (model : CmpModel template X scalePower input phase source error)
    (mach : Fin template.shape.baseCount → Fin t)
    (hbase : ∀ a, template.shape.base a = q (mach a)) (o : ∀ a, S a → ℂ)
    (ho : ∀ a s, ‖o a s‖ ≤ 1) (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (kind : LocalLabel template.shape → ComparisonRowKind)
    (hkind : kind template.fixed.reference = .balanced)
    (parity : LocalLabel template.shape → ℕ)
    {saving' constant' : ℝ} {cap : ℕ} (hconstant0 : 0 ≤ constant')
    (hfacts : CmpScaleFacts hq F template.fixed mach saving' constant' cap
      model.configuration.scale)
    (termCap : ℕ)
    (htermCap : ((Finset.univ.sup fun c : Fin t =>
        Fintype.card (Automaton.ImageState (S := S c))) ^ cap) ^
          (Fintype.card (LocalLabel template.shape) + 1) ≤ termCap)
    (coefficientBound : ℝ) (hcoefficient : (termCap : ℝ) ≤ coefficientBound)
    (saving constant : ℝ) (hsaving : saving ≤ saving') (hconstant : constant' ≤ constant) :
    ∃ substitution : CmpSubstitution model.configuration termCap coefficientBound saving constant,
      ‖source (cmpPeriodicValue hq F template.fixed model.configuration.scale mach o kind parity
          input phase) - cmpSubstitutionMean substitution‖ ≤ error := by
  obtain ⟨hlt, hcap, hret⟩ := hfacts model.configuration.grid
  have h1 := model.configuration.grid.retainedHeight_pos
  have h2 := model.configuration.grid.retainedHeight_le
  have h3 := hlt template.fixed.reference.2.1
  have h4 := hcap template.fixed.reference.2.1
  have hsel : localUpperHeight template.fixed (localEpsilon template.fixed)
      model.configuration.scale template.fixed.reference.2.1 =
      (model.configuration.grid.retainedHeight - 1) +
        ((localUpperHeight template.fixed (localEpsilon template.fixed)
          model.configuration.scale template.fixed.reference.2.1 -
            model.configuration.grid.retainedHeight) + 1) := by omega
  have hretH : model.configuration.grid.retainedHeight =
      (model.configuration.grid.retainedHeight - 1) + 1 := by omega
  have hcard := card_cmpTerm_le (M := M) template.fixed model.configuration.scale mach
    (model.configuration.grid.retainedHeight - 1)
    (localUpperHeight template.fixed (localEpsilon template.fixed)
          model.configuration.scale template.fixed.reference.2.1 -
            model.configuration.grid.retainedHeight) cap (by omega) hcap
  exact ⟨cmpAutomaticSubstitution hq F model mach hbase o ho hzero kind hkind parity _ _ hsel
      termCap (hcard.trans htermCap) coefficientBound hcoefficient saving constant
      (fun term => cmp_windowRetainedTest_mono (hret _ _ hretH term) hconstant0 hsaving
        hconstant),
    cmpSubstitutionMean_cmpAutomaticSubstitution hq F model mach hbase o ho hzero kind hkind
      parity _ _ hsel termCap (hcard.trans htermCap) coefficientBound hcoefficient saving
      constant _⟩

end GelfondSarnak.AutomaticOrbits
