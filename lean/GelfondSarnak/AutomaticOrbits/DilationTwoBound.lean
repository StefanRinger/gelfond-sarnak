import GelfondSarnak.AutomaticOrbits.DilationTwoStatements
import GelfondSarnak.AutomaticOrbits.DilationClosing

/-!
# Power saving for two-readout translations, and the cases `F2`, `F3`

Paper, `appendices/integer-fixed.tex`, proof of Proposition `b:fixed-dilation-correlation`,
paragraphs "A pure power plus a constant" and "Changes to local elimination for two readouts".

* `dilTwo_translation_power_bound`: for a fixed finite list of two-readout templates at which the
  changed local theorem holds (`DilTwoLocalConclusionAt`) and fixed multipliers `c > d ≥ 1`,
  coprime to each other and to all bases, every source with a `DilTwoTranslation` has a power
  saving (the bookkeeping of `b:thm-window-transfer`, as `cmp_translation_power_bound`).
* `DilPowerTranslationStatement`, `DilScalarPowerTranslationStatement`: the preparation of the
  two cases "pure power plus a constant" (`s ≥ 2`) and `s = 1`, with `c = p^s`, `d = p'^s`: the
  models are fixed first (templates with the local conclusion), then the prime threshold, then
  the translation parameters.
* `dilProductBlock_power_of_translation`, `dilScalarBlock_power_of_translation`: the block
  statements of `DilationClosing` for `DilPurePower` and `DilAffine` from these preparations.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-! ## The radix is a power of the scale -/

/-- For `ε > 0` and `q ≥ 2`, eventually `N^{ε/2} ≤ q^{⌊ε log N / log q⌋}`. -/
theorem dil_radix_lower {epsilon : ℝ} (hepsilon : 0 < epsilon) {q : ℕ} (hq : 2 ≤ q) :
    ∀ᶠ N : ℝ in atTop, N ^ (epsilon / 2) ≤
      ((q ^ (Int.floor (epsilon * (Real.log N / Real.log (q : ℝ)))).toNat : ℕ) : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hev : ∀ᶠ N : ℝ in atTop, (q : ℝ) ^ (2 / epsilon) ≤ N := eventually_ge_atTop _
  filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with N hN hN1
  have hNpos : 0 < N := by linarith
  set L : ℝ := epsilon * (Real.log N / Real.log (q : ℝ)) with hL
  have hfloor : L - 1 ≤ ((Int.floor L).toNat : ℝ) := by
    rcases le_or_gt 0 (Int.floor L) with h | h
    · have : ((Int.floor L).toNat : ℤ) = Int.floor L := Int.toNat_of_nonneg h
      have hc : ((Int.floor L).toNat : ℝ) = ((Int.floor L : ℤ) : ℝ) := by exact_mod_cast this
      rw [hc]
      linarith [Int.lt_floor_add_one L]
    · have hL0 : L < 0 := by
        by_contra hL0
        push Not at hL0
        have := Int.floor_nonneg.mpr hL0
        omega
      have : (0 : ℝ) ≤ ((Int.floor L).toNat : ℝ) := Nat.cast_nonneg _
      linarith
  have hpowL : (q : ℝ) ^ L = N ^ epsilon := by
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hNpos, hL]
    congr 1
    field_simp
  have hq0 : (0 : ℝ) < q := by linarith
  have hstep : (q : ℝ) ^ (L - 1) ≤ ((q ^ (Int.floor L).toNat : ℕ) : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le hfloor
  have hsplit : (q : ℝ) ^ (L - 1) = N ^ epsilon / q := by
    rw [Real.rpow_sub hq0, Real.rpow_one, hpowL]
  have hqN : (q : ℝ) ≤ N ^ (epsilon / 2) := by
    have h1 : ((q : ℝ) ^ (2 / epsilon)) ^ (epsilon / 2) ≤ N ^ (epsilon / 2) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hq0.le _) hN (by positivity)
    rw [← Real.rpow_mul hq0.le] at h1
    have : 2 / epsilon * (epsilon / 2) = 1 := by field_simp
    rw [this, Real.rpow_one] at h1
    exact h1
  have hhalf : N ^ epsilon = N ^ (epsilon / 2) * N ^ (epsilon / 2) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hNh : 0 < N ^ (epsilon / 2) := Real.rpow_pos_of_pos hNpos _
  calc N ^ (epsilon / 2) = N ^ (epsilon / 2) * N ^ (epsilon / 2) / N ^ (epsilon / 2) := by
        field_simp
    _ ≤ N ^ (epsilon / 2) * N ^ (epsilon / 2) / q := by
        apply div_le_div_of_nonneg_left (by positivity) hq0 hqN
    _ = N ^ epsilon / q := by rw [hhalf]
    _ = (q : ℝ) ^ (L - 1) := hsplit.symm
    _ ≤ _ := hstep

/-! ## Two-readout substitution means -/

/-- The expansion commutes with the weighted double mean. -/
theorem dilTwoSubstitutionMean_eq_innerMeans {template : DilTwoTemplate} {X scalePower : ℝ}
    {configuration : DilTwoConfiguration template X scalePower} {c d termCap : ℕ}
    {coefficientBound zeta retainedConstant : ℝ}
    (substitution : DilTwoSubstitution configuration c d termCap coefficientBound zeta
      retainedConstant) :
    dilTwoSubstitutionMean substitution =
      ∑ term, ∑ index, (configuration.data.mass index : ℂ) *
        substitution.coefficient term index *
        dilTwoInnerMean template.fixed template.epsilon configuration.scale c d
          (substitution.tableC term) (substitution.tableD term)
          (configuration.data.datum index) (configuration.shiftC index)
          (configuration.shiftD index) := by
  unfold dilTwoSubstitutionMean dilTwoInnerMean
  simp_rw [substitution.exact_expansion]
  exact finite_weighted_double_mean_expansion
    (fun index => (configuration.data.mass index : ℂ)) substitution.coefficient _ _

/-- Bounds for the two-readout contraction quantities of all terms (with every amplitude of
modulus at most one) bound the substitution mean. -/
theorem dilTwoSubstitutionMean_norm_le {template : DilTwoTemplate} {X scalePower : ℝ}
    {configuration : DilTwoConfiguration template X scalePower} {c d termCap : ℕ}
    {coefficientBound zeta retainedConstant bound : ℝ}
    (substitution : DilTwoSubstitution configuration c d termCap coefficientBound zeta
      retainedConstant)
    (hcoefficient : 0 < coefficientBound) (hbound : 0 ≤ bound)
    (hcell : ∀ term (amplitude : Fin configuration.count → ℂ),
      (∀ index, ‖amplitude index‖ ≤ 1) →
      dilTwoContractionQuantity template.fixed template.epsilon configuration.scale c d
        (substitution.tableC term) (substitution.tableD term) configuration.data
        configuration.shiftC configuration.shiftD amplitude ≤ bound) :
    ‖dilTwoSubstitutionMean substitution‖ ≤ (termCap : ℝ) * coefficientBound * bound := by
  rw [dilTwoSubstitutionMean_eq_innerMeans]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ term : Fin substitution.termCount,
      ‖∑ index, (configuration.data.mass index : ℂ) * substitution.coefficient term index *
        dilTwoInnerMean template.fixed template.epsilon configuration.scale c d
          (substitution.tableC term) (substitution.tableD term)
          (configuration.data.datum index) (configuration.shiftC index)
          (configuration.shiftD index)‖ ≤ coefficientBound * bound := by
    intro term
    let amplitude : Fin configuration.count → ℂ := fun index =>
      substitution.coefficient term index / (coefficientBound : ℂ)
    have hamp : ∀ index, ‖amplitude index‖ ≤ 1 := by
      intro index
      have hle : ‖substitution.coefficient term index‖ ≤ coefficientBound :=
        (Finset.single_le_sum (fun other _ => norm_nonneg (substitution.coefficient other index))
          (Finset.mem_univ term)).trans (substitution.coefficient_mass index)
      simp only [amplitude, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hcoefficient]
      rw [div_le_one hcoefficient]
      exact hle
    have hq := hcell term amplitude hamp
    refine (norm_sum_le _ _).trans ?_
    have hrewrite : ∀ index,
        ‖(configuration.data.mass index : ℂ) * substitution.coefficient term index *
          dilTwoInnerMean template.fixed template.epsilon configuration.scale c d
            (substitution.tableC term) (substitution.tableD term)
            (configuration.data.datum index) (configuration.shiftC index)
            (configuration.shiftD index)‖ =
        coefficientBound * (configuration.data.mass index *
          ‖amplitude index * dilTwoInnerMean template.fixed template.epsilon
            configuration.scale c d (substitution.tableC term) (substitution.tableD term)
            (configuration.data.datum index) (configuration.shiftC index)
            (configuration.shiftD index)‖) := by
      intro index
      have hm := configuration.data.mass_nonneg index
      simp only [amplitude, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hm, abs_of_pos hcoefficient]
      field_simp
    simp_rw [hrewrite]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hq hcoefficient.le
  calc _ ≤ ∑ _term : Fin substitution.termCount, coefficientBound * bound :=
        Finset.sum_le_sum (fun term _ => hterm term)
    _ = (substitution.termCount : ℝ) * (coefficientBound * bound) := by simp
    _ ≤ (termCap : ℝ) * (coefficientBound * bound) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast substitution.termCount_le)
          (mul_nonneg hcoefficient.le hbound)
    _ = _ := by ring

/-- Paper: `integer-fixed.tex`, "Changes to local elimination for two readouts", with the
bookkeeping of `b:thm-window-transfer`. For a fixed finite list of two-readout templates at which
the changed local theorem holds and fixed multipliers `c > d ≥ 1`, coprime to each other and to
all bases, every source admitting a two-readout translation has a power saving. The constants
and the threshold precede the scale, the data, the tables and the coefficients. -/
theorem dilTwo_translation_power_bound {templateCount : ℕ}
    (templates : Fin templateCount → DilTwoTemplate)
    (hlocal : ∀ i, DilTwoLocalConclusionAt (templates i).fixed (templates i).epsilon
      (templates i).cubeCap (templates i).copyCap)
    (c d : ℕ) (hd : 1 ≤ d) (hdc : d < c) (hcop : Nat.Coprime c d)
    (hbase : ∀ i a, Nat.Coprime c ((templates i).shape.base a) ∧
      Nat.Coprime d ((templates i).shape.base a))
    (parameters : CmpParameters) :
    ∃ gain constant threshold : ℝ, 0 < gain ∧ 0 < constant ∧ 1 ≤ threshold ∧
      ∀ X : ℝ, threshold ≤ X → ∀ source : ℂ,
        DilTwoTranslation templates c d parameters X source →
          ‖source‖ ≤ constant * X ^ (-gain) := by
  have hchoice (i : Fin templateCount) := hlocal i c d hd hdc hcop (hbase i)
    parameters.retainedPower parameters.constant parameters.retainedPower_pos
    (zero_le_one.trans parameters.constant_ge_one)
  choose gainAt constantAt hgainAt hconstantAt hlocalAt using hchoice
  have hradix (i : Fin templateCount) := dil_radix_lower (templates i).epsilon_pos
    ((templates i).shape.base_ge_two (templates i).fixed.reference.2.1)
  obtain ⟨localThreshold, hlocalThreshold⟩ :=
    eventually_atTop.mp ((eventually_all.mpr hlocalAt).and
      ((eventually_all.mpr hradix).and (eventually_ge_atTop (1 : ℝ))))
  have hthreshold := (tendsto_rpow_atTop parameters.scalePower_pos).eventually
    (eventually_ge_atTop localThreshold)
  obtain ⟨outerThreshold, houterThreshold⟩ := eventually_atTop.mp hthreshold
  let gainOf : Fin templateCount → ℝ := fun i => (templates i).epsilon / 2 * gainAt i
  let gain := parameters.scalePower * finiteStageGain gainOf
  let localConstant := 1 + ∑ i, constantAt i
  let pieceConstant := (parameters.termCap : ℝ) * parameters.constant * localConstant
  let constant := (parameters.configurationCap : ℝ) * pieceConstant + parameters.constant
  let threshold := max 1 outerThreshold
  have hgainOf : ∀ i, 0 < gainOf i := fun i =>
    mul_pos (div_pos (templates i).epsilon_pos (by norm_num)) (hgainAt i)
  have hgain : 0 < gain :=
    mul_pos parameters.scalePower_pos (finiteStageGain_pos gainOf hgainOf)
  have hlocalConstant : 0 < localConstant := by
    have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hconstantAt i).le)
    dsimp only [localConstant]
    linarith
  have hpieceConstant : 0 ≤ pieceConstant :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans parameters.constant_ge_one)) hlocalConstant.le
  have hconstant : 0 < constant := by
    have hnonneg := mul_nonneg (Nat.cast_nonneg parameters.configurationCap) hpieceConstant
    dsimp only [constant]
    linarith [parameters.constant_ge_one]
  refine ⟨min gain parameters.errorPower, constant, threshold,
    lt_min hgain parameters.errorPower_pos, hconstant, le_max_left _ _, ?_⟩
  intro X hX source translation
  have hXone : 1 ≤ X := (le_max_left 1 outerThreshold).trans hX
  have hXpositive : 0 < X := zero_lt_one.trans_le hXone
  have hXouter : outerThreshold ≤ X := (le_max_right 1 outerThreshold).trans hX
  have hpieces : ∀ piece, ‖dilTwoSubstitutionMean (translation.substitution piece)‖ ≤
      pieceConstant * X ^ (-gain) := by
    intro piece
    let configuration := translation.configuration piece
    let substitution := translation.substitution piece
    let index := translation.templateIndex piece
    have hscale : localThreshold ≤ configuration.scale :=
      (houterThreshold X hXouter).trans configuration.scale_lower
    obtain ⟨hloc, hrad, hscale1⟩ := hlocalThreshold configuration.scale hscale
    have hscalePos : 0 < configuration.scale := by linarith [configuration.scale_ge_two]
    have hconstantIndex : constantAt index ≤ localConstant := by
      have hsingle := Finset.single_le_sum
        (fun i (_ : i ∈ Finset.univ) => (hconstantAt i).le) (Finset.mem_univ index)
      dsimp only [localConstant]
      linarith
    have hgainIndex : gain ≤ parameters.scalePower * gainOf index :=
      mul_le_mul_of_nonneg_left (finiteStageGain_le gainOf index)
        parameters.scalePower_pos.le
    -- the radix power saving converts to a scale power saving and then to `X`
    have hQ : configuration.scale ^ ((templates index).epsilon / 2) ≤
        (localRadix (templates index).fixed (templates index).epsilon configuration.scale : ℝ) :=
      hrad index
    have hQpow : (localRadix (templates index).fixed (templates index).epsilon
          configuration.scale : ℝ) ^ (-gainAt index) ≤
        X ^ (-(parameters.scalePower * gainOf index)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hscalePos _) hQ
        (show -gainAt index ≤ 0 by linarith [hgainAt index])
      rw [← Real.rpow_mul hscalePos.le] at h1
      have h2 : configuration.scale ^ ((templates index).epsilon / 2 * -gainAt index) ≤
          X ^ (-(parameters.scalePower * gainOf index)) := by
        have h3 := powerSaving_of_inner_lower (c := gainOf index) (defect := 1) hXpositive
          configuration.scale_lower (hgainOf index).le zero_le_one
        convert h3 using 2 <;> simp only [gainOf] <;> ring
      exact h1.trans h2
    have hpower : X ^ (-(parameters.scalePower * gainOf index)) ≤ X ^ (-gain) :=
      Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg hgainIndex)
    have hcell (term : Fin substitution.termCount) (amplitude : Fin configuration.count → ℂ)
        (hamp : ∀ i, ‖amplitude i‖ ≤ 1) :
        dilTwoContractionQuantity (templates index).fixed (templates index).epsilon
          configuration.scale c d (substitution.tableC term) (substitution.tableD term)
          configuration.data configuration.shiftC configuration.shiftD amplitude ≤
          localConstant * X ^ (-gain) := by
      have hl := hloc index configuration.grid (substitution.tableC term)
        (substitution.tableD term)
        (fun j _ v hv => substitution.table_bounded term j v hv) (substitution.retained term)
        configuration.count configuration.data configuration.tests
        configuration.shiftC configuration.shiftD amplitude hamp
      refine hl.trans (mul_le_mul hconstantIndex (hQpow.trans hpower)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlocalConstant.le)
    have hmean := dilTwoSubstitutionMean_norm_le substitution
      (zero_lt_one.trans_le parameters.constant_ge_one)
      (mul_nonneg hlocalConstant.le (Real.rpow_nonneg hXpositive.le _)) hcell
    convert hmean using 1
    dsimp only [pieceConstant]
    ring
  have hsum : ‖∑ piece, dilTwoSubstitutionMean (translation.substitution piece)‖ ≤
      (parameters.configurationCap : ℝ) * pieceConstant * X ^ (-gain) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _piece : Fin translation.pieceCount, pieceConstant * X ^ (-gain) :=
          Finset.sum_le_sum (fun piece _ => hpieces piece)
      _ = (translation.pieceCount : ℝ) * (pieceConstant * X ^ (-gain)) := by simp
      _ ≤ (parameters.configurationCap : ℝ) * (pieceConstant * X ^ (-gain)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast translation.pieceCount_le)
            (mul_nonneg hpieceConstant (Real.rpow_nonneg hXpositive.le _))
      _ = _ := by ring
  have hmin1 : X ^ (-gain) ≤ X ^ (-(min gain parameters.errorPower)) :=
    Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg (min_le_left _ _))
  have hmin2 : X ^ (-parameters.errorPower) ≤ X ^ (-(min gain parameters.errorPower)) :=
    Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg (min_le_right _ _))
  calc ‖source‖ ≤ ‖source - ∑ piece, dilTwoSubstitutionMean (translation.substitution piece)‖ +
        ‖∑ piece, dilTwoSubstitutionMean (translation.substitution piece)‖ := by
        have := norm_add_le (source - ∑ piece, dilTwoSubstitutionMean
          (translation.substitution piece))
          (∑ piece, dilTwoSubstitutionMean (translation.substitution piece))
        simpa only [sub_add_cancel] using this
    _ ≤ parameters.constant * X ^ (-parameters.errorPower) +
        (parameters.configurationCap : ℝ) * pieceConstant * X ^ (-gain) :=
        add_le_add translation.translation_error hsum
    _ ≤ parameters.constant * X ^ (-(min gain parameters.errorPower)) +
        (parameters.configurationCap : ℝ) * pieceConstant *
          X ^ (-(min gain parameters.errorPower)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hmin2
            (zero_le_one.trans parameters.constant_ge_one)
        · exact mul_le_mul_of_nonneg_left hmin1
            (mul_nonneg (Nat.cast_nonneg _) hpieceConstant)
    _ = constant * X ^ (-(min gain parameters.errorPower)) := by
        dsimp only [constant]; ring

/-! ## The cases "pure power plus a constant" and `s = 1` -/

/-- A normalized bound `‖X⁻¹ S‖ ≤ K X^{-g}` gives `‖S‖ ≤ K X^{1-g}`. -/
theorem dil_norm_of_normalized {X K g : ℝ} (hX : 0 < X) {S : ℂ}
    (h : ‖(X : ℂ)⁻¹ * S‖ ≤ K * X ^ (-g)) : ‖S‖ ≤ K * X ^ (1 - g) := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hS : S = (X : ℂ) * ((X : ℂ)⁻¹ * S) := by
    rw [← mul_assoc, mul_inv_cancel₀ hX0, one_mul]
  rw [hS, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  calc X * ‖(X : ℂ)⁻¹ * S‖ ≤ X * (K * X ^ (-g)) := mul_le_mul_of_nonneg_left h hX.le
    _ = K * (X ^ (1 : ℝ) * X ^ (-g)) := by rw [Real.rpow_one]; ring
    _ = K * X ^ (1 - g) := by rw [← Real.rpow_add hX]; ring_nf

/-- A bound for a quarter of a normalized sum gives four times the bound for the sum. -/
theorem dil_norm_of_quarter {X K g : ℝ} (hX : 0 < X) {S : ℂ}
    (h : ‖(4 : ℂ)⁻¹ * ((X : ℂ)⁻¹ * S)‖ ≤ K * X ^ (-g)) : ‖S‖ ≤ (4 * K) * X ^ (1 - g) := by
  apply dil_norm_of_normalized hX
  rw [norm_mul, norm_inv] at h
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at h
  have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4 by norm_num)
  calc ‖(X : ℂ)⁻¹ * S‖ = 4 * (4⁻¹ * ‖(X : ℂ)⁻¹ * S‖) := by ring
    _ ≤ 4 * (K * X ^ (-g)) := this
    _ = 4 * K * X ^ (-g) := by ring

/-- A prime above `b ≥ 1` is coprime to `b`, and so are its powers. -/
theorem dil_pow_coprime_of_lt {p b s : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hlt : b < p) :
    Nat.Coprime (p ^ s) b :=
  Nat.Coprime.pow_left s (Nat.coprime_of_lt_prime (by omega) hlt hp)

/-- The two-readout power bound with `c = p^s`, `d = p'^s` for primes `p > p'` above all
bases. -/
theorem dil_power_core {templateCount : ℕ} (templates : Fin templateCount → DilTwoTemplate)
    (hlocal : ∀ i, DilTwoLocalConclusionAt (templates i).fixed (templates i).epsilon
      (templates i).cubeCap (templates i).copyCap)
    {s p p' : ℕ} (hs : 1 ≤ s) (hp : p.Prime) (hp' : p'.Prime) (hlt : p' < p)
    (hbig : ∀ i a, (templates i).shape.base a < p') (parameters : CmpParameters) :
    ∃ gain constant threshold : ℝ, 0 < gain ∧ 1 ≤ threshold ∧
      ∀ X : ℝ, threshold ≤ X → ∀ source : ℂ,
        DilTwoTranslation templates (p ^ s) (p' ^ s) parameters X source →
          ‖source‖ ≤ constant * X ^ (-gain) := by
  have hd : 1 ≤ p' ^ s := Nat.one_le_pow _ _ hp'.pos
  have hdc : p' ^ s < p ^ s := Nat.pow_lt_pow_left hlt (by omega)
  have hcop : Nat.Coprime (p ^ s) (p' ^ s) :=
    Nat.Coprime.pow s s ((Nat.coprime_primes hp hp').mpr (by omega))
  have hbase : ∀ i a, Nat.Coprime (p ^ s) ((templates i).shape.base a) ∧
      Nat.Coprime (p' ^ s) ((templates i).shape.base a) := by
    intro i a
    have h2 := (templates i).shape.base_ge_two a
    exact ⟨dil_pow_coprime_of_lt hp (by omega) ((hbig i a).trans hlt),
      dil_pow_coprime_of_lt hp' (by omega) (hbig i a)⟩
  obtain ⟨gain, constant, threshold, hgain, _, hthreshold, hbound⟩ :=
    dilTwo_translation_power_bound templates hlocal (p ^ s) (p' ^ s) hd hdc hcop hbase
      parameters
  exact ⟨gain, constant, threshold, hgain, hthreshold, fun X hX source tr => hbound X hX _ tr⟩

/-- The largest base of a finite list of templates (a sum bounds every base). -/
def dilTemplateBaseBound {templateCount : ℕ} (templates : Fin templateCount → DilTwoTemplate) :
    ℕ :=
  ∑ i, ∑ a, (templates i).shape.base a

theorem dil_base_le_bound {templateCount : ℕ} (templates : Fin templateCount → DilTwoTemplate)
    (i : Fin templateCount) (a : Fin (templates i).shape.baseCount) :
    (templates i).shape.base a ≤ dilTemplateBaseBound templates := by
  unfold dilTemplateBaseBound
  calc (templates i).shape.base a ≤ ∑ a', (templates i).shape.base a' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    _ ≤ ∑ i', ∑ a', (templates i').shape.base a' :=
        Finset.single_le_sum (f := fun i' => ∑ a', (templates i').shape.base a')
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Paper: `integer-fixed.tex`, "A pure power plus a constant" (`s ≥ 2`) and "For `s = 1`": the
preparation of the product part. The model is fixed first: a finite list of two-readout
templates at which the changed local theorem holds; then the prime threshold; then, for primes
`p > p' > p₀`, fixed translation parameters such that for every large `X` the normalized
correlation on every positive interval, divided by `4` (the two terminal difference rows
`(A - V)/2`), has a two-readout translation with `c = p^s`, `d = p'^s`. -/
def DilPowerTranslationStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
    ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
      (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (sel : Fin t),
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      (DilPurePower P ∨ DilAffine P) → ∀ B₀ : ℝ, 0 < B₀ →
    ∃ (templateCount : ℕ) (templates : Fin templateCount → DilTwoTemplate),
      (∀ i, DilTwoLocalConclusionAt (templates i).fixed (templates i).epsilon
        (templates i).cubeCap (templates i).copyCap) ∧
      ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
        ∃ (parameters : CmpParameters) (X₀ : ℝ), ∀ X : ℝ, X₀ ≤ X → 2 ≤ X →
          ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
          ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
          (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
          ∀ structured : Fin t → Bool, ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            (∀ n ∈ Finset.Icc m₁ m₂, DilPositive P b p p' n) →
            Nonempty (DilTwoTranslation templates (p ^ P.natDegree) (p' ^ P.natDegree)
              parameters X
              ((4 : ℂ)⁻¹ * ((X : ℂ)⁻¹ *
                ∑ n ∈ Finset.Icc m₁ m₂, dilTerm hq F sel structured o P b p p' θ n)))

/-- Paper: `integer-fixed.tex`, "A pure power plus a constant" and "For `s = 1`", for "a single
active scalar digit character in place of this product": the preparation of the scalar part. -/
def DilScalarPowerTranslationStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ wt : ℕ → ℝ, wt 0 = 0 → 0 < carryDefect q wt →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      (DilPurePower P ∨ DilAffine P) → ∀ B₀ : ℝ, 0 < B₀ →
    ∃ (templateCount : ℕ) (templates : Fin templateCount → DilTwoTemplate),
      (∀ i, DilTwoLocalConclusionAt (templates i).fixed (templates i).epsilon
        (templates i).cubeCap (templates i).copyCap) ∧
      ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
        ∃ (parameters : CmpParameters) (X₀ : ℝ), ∀ X : ℝ, X₀ ≤ X → 2 ≤ X →
          ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ →
          ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            (∀ n ∈ Finset.Icc m₁ m₂, 0 ≤ intEval P (p * n) + b ∧
              0 ≤ intEval P (p' * n) + b) →
            Nonempty (DilTwoTranslation templates (p ^ P.natDegree) (p' ^ P.natDegree)
              parameters X
              ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, dilScalarTerm q wt P b p p' θ n))

/-- The product block statements for the pure power and the affine case from the two-readout
preparation and the changed local theorem. -/
theorem dilProductBlock_power_of_translation (h : DilPowerTranslationStatement)
    {Case : Polynomial ℚ → Prop} (hCase : ∀ P, Case P → DilPurePower P ∨ DilAffine P) :
    DilProductBlockStatement Case := by
  intro t q hq hind S _ _ M F sel P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨templateCount, templates, hlocal, p₀, hprep⟩ :=
    h t q hq hind S M F sel P hPint hdeg hlc (hCase P hc) B₀ hB₀
  refine ⟨max p₀ (dilTemplateBaseBound templates), fun p p' hp hp' h1 h2 => ?_⟩
  obtain ⟨parameters, X₀, htr⟩ := hprep p p' hp hp' (lt_of_le_of_lt (le_max_left _ _) h1) h2
  have hbig : ∀ i a, (templates i).shape.base a < p' := fun i a =>
    lt_of_le_of_lt ((dil_base_le_bound templates i a).trans (le_max_right _ _)) h1
  obtain ⟨gain, constant, threshold, hgain, hthreshold, hcore⟩ :=
    dil_power_core templates hlocal hdeg hp hp' h2 hbig parameters
  refine ⟨gain, 4 * constant, max X₀ threshold, hgain, ?_⟩
  intro X hX hX2 b hb o ho hzero structured θ m₁ m₂ hm₁ hm₂ hpos
  obtain ⟨tr⟩ := htr X ((le_max_left _ _).trans hX) hX2 b hb o ho hzero structured θ m₁ m₂
    hm₁ hm₂ hpos
  exact dil_norm_of_quarter (by linarith) (hcore X ((le_max_right _ _).trans hX) _ tr)

/-- The scalar block statements for the pure power and the affine case. -/
theorem dilScalarBlock_power_of_translation (h : DilScalarPowerTranslationStatement)
    {Case : Polynomial ℚ → Prop} (hCase : ∀ P, Case P → DilPurePower P ∨ DilAffine P) :
    DilScalarBlockStatement Case := by
  intro q hq wt hw0 hact P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨templateCount, templates, hlocal, p₀, hprep⟩ :=
    h q hq wt hw0 hact P hPint hdeg hlc (hCase P hc) B₀ hB₀
  refine ⟨max p₀ (dilTemplateBaseBound templates), fun p p' hp hp' h1 h2 => ?_⟩
  obtain ⟨parameters, X₀, htr⟩ := hprep p p' hp hp' (lt_of_le_of_lt (le_max_left _ _) h1) h2
  have hbig : ∀ i a, (templates i).shape.base a < p' := fun i a =>
    lt_of_le_of_lt ((dil_base_le_bound templates i a).trans (le_max_right _ _)) h1
  obtain ⟨gain, constant, threshold, hgain, hthreshold, hcore⟩ :=
    dil_power_core templates hlocal hdeg hp hp' h2 hbig parameters
  refine ⟨gain, constant, max X₀ threshold, hgain, ?_⟩
  intro X hX hX2 b hb θ m₁ m₂ hm₁ hm₂ hpos
  obtain ⟨tr⟩ := htr X ((le_max_left _ _).trans hX) hX2 b hb θ m₁ m₂ hm₁ hm₂ hpos
  exact dil_norm_of_normalized (by linarith) (hcore X ((le_max_right _ _).trans hX) _ tr)

/-! ## Models first, then `ε`: the preparation and the changed local theorem -/

/-- A fixed two-readout model type (`b:local-window` with one group, one label per base and the
reference as the only retained label), before `ε` and the caps of the local theorem are chosen. -/
structure DilTwoModel where
  shape : LocalShape
  fixed : LocalFixed shape
  groups_eq : shape.groups = 1
  positionCount_eq : ∀ a, shape.positionCount a = 1
  retained_eq : fixed.retained = {fixed.reference}

/-- The template of a model at an admissible `ε` with the caps of the local theorem. -/
def DilTwoModel.template (model : DilTwoModel) (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (cubeCap copyCap : ℕ) : DilTwoTemplate where
  shape := model.shape
  fixed := model.fixed
  groups_eq := model.groups_eq
  positionCount_eq := model.positionCount_eq
  retained_eq := model.retained_eq
  epsilon := epsilon
  epsilon_pos := hepsilon
  cubeCap := cubeCap
  copyCap := copyCap

/-- Paper: `integer-fixed.tex`, "A pure power plus a constant" and "For `s = 1`", the
preparation of the product part in the paper's order: the models (one model `U` per base) are
fixed first together with the cap on `ε` ("Choose `ε₀ ≤ λυ/10^4`", resp. "`ε₀ ≤ 10^{-6} Λ₀`");
then for every admissible `ε` below the cap and all caps of the local theorem there is a prime
threshold; then for primes `p > p' > p₀` there are translation parameters such that for every
large `X` the normalized correlation on every positive interval has a two-readout translation
with `c = p^s`, `d = p'^s` (`s = 1` in the affine case). -/
def DilPowerPreparationStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
    ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
      (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (sel : Fin t),
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      (DilPurePower P ∨ DilAffine P) → ∀ B₀ : ℝ, 0 < B₀ →
    ∃ (modelCount : ℕ) (models : Fin modelCount → DilTwoModel) (cap : ℝ), 0 < cap ∧
      ∀ (epsilon : Fin modelCount → ℝ) (hepsilon : ∀ i, 0 < epsilon i), (∀ i, epsilon i ≤ cap) →
      ∀ cubeCap copyCap : Fin modelCount → ℕ,
      ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
        ∃ (parameters : CmpParameters) (X₀ : ℝ), ∀ X : ℝ, X₀ ≤ X → 2 ≤ X →
          ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
          ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
          (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
          ∀ structured : Fin t → Bool, ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            (∀ n ∈ Finset.Icc m₁ m₂, DilPositive P b p p' n) →
            Nonempty (DilTwoTranslation
              (fun i => (models i).template (epsilon i) (hepsilon i) (cubeCap i) (copyCap i))
              (p ^ P.natDegree) (p' ^ P.natDegree) parameters X
              ((4 : ℂ)⁻¹ * ((X : ℂ)⁻¹ *
                ∑ n ∈ Finset.Icc m₁ m₂, dilTerm hq F sel structured o P b p p' θ n)))

/-- The scalar analogue of `DilPowerPreparationStatement`. -/
def DilScalarPowerPreparationStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ wt : ℕ → ℝ, wt 0 = 0 → 0 < carryDefect q wt →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      (DilPurePower P ∨ DilAffine P) → ∀ B₀ : ℝ, 0 < B₀ →
    ∃ (modelCount : ℕ) (models : Fin modelCount → DilTwoModel) (cap : ℝ), 0 < cap ∧
      ∀ (epsilon : Fin modelCount → ℝ) (hepsilon : ∀ i, 0 < epsilon i), (∀ i, epsilon i ≤ cap) →
      ∀ cubeCap copyCap : Fin modelCount → ℕ,
      ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
        ∃ (parameters : CmpParameters) (X₀ : ℝ), ∀ X : ℝ, X₀ ≤ X → 2 ≤ X →
          ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ →
          ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            (∀ n ∈ Finset.Icc m₁ m₂, 0 ≤ intEval P (p * n) + b ∧
              0 ≤ intEval P (p' * n) + b) →
            Nonempty (DilTwoTranslation
              (fun i => (models i).template (epsilon i) (hepsilon i) (cubeCap i) (copyCap i))
              (p ^ P.natDegree) (p' ^ P.natDegree) parameters X
              ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, dilScalarTerm q wt P b p p' θ n))

/-- The changed local theorem supplies, for every model, an admissible `ε` below the cap and the
caps; the preparation at these choices gives the two-readout translations. -/
theorem dilPowerTranslation_of_preparation (hL : DilTwoReadoutLocalStatement)
    (h : DilPowerPreparationStatement) : DilPowerTranslationStatement := by
  intro t q hq hind S _ _ M F sel P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨modelCount, models, cap, hcap, hprep⟩ :=
    h t q hq hind S M F sel P hPint hdeg hlc hc B₀ hB₀
  have hloc (i : Fin modelCount) := hL (models i).shape (models i).fixed (models i).groups_eq
    (models i).positionCount_eq (models i).retained_eq cap hcap
  choose epsilon cubeCap copyCap hepsilon hepsilonCap hlocal using hloc
  exact ⟨modelCount,
    fun i => (models i).template (epsilon i) (hepsilon i) (cubeCap i) (copyCap i), hlocal,
    hprep epsilon hepsilon hepsilonCap cubeCap copyCap⟩

/-- The scalar analogue of `dilPowerTranslation_of_preparation`. -/
theorem dilScalarPowerTranslation_of_preparation (hL : DilTwoReadoutLocalStatement)
    (h : DilScalarPowerPreparationStatement) : DilScalarPowerTranslationStatement := by
  intro q hq wt hw0 hact P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨modelCount, models, cap, hcap, hprep⟩ :=
    h q hq wt hw0 hact P hPint hdeg hlc hc B₀ hB₀
  have hloc (i : Fin modelCount) := hL (models i).shape (models i).fixed (models i).groups_eq
    (models i).positionCount_eq (models i).retained_eq cap hcap
  choose epsilon cubeCap copyCap hepsilon hepsilonCap hlocal using hloc
  exact ⟨modelCount,
    fun i => (models i).template (epsilon i) (hepsilon i) (cubeCap i) (copyCap i), hlocal,
    hprep epsilon hepsilon hepsilonCap cubeCap copyCap⟩

end GelfondSarnak.AutomaticOrbits
