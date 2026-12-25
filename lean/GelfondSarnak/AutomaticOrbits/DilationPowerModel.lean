import GelfondSarnak.AutomaticOrbits.DilationTwoModels
import GelfondSarnak.AutomaticOrbits.DilationSepScalar
import GelfondSarnak.Local.AffineEpsilonBudgets
import GelfondSarnak.Transfer.FloorWindowProduct

/-!
# Cases `F2`, `F3`, from local models of the common model `U` to translations

Paper, `appendices/integer-fixed.tex`, "A pure power plus a constant" and "For `s = 1`": "Here
`P(n) = A n^s + C` with `A, C ∈ ℤ` […] Write `c = p^s`, `d = (p')^s`. We use one model
`U(z) = A(n+Lz)^s` common to the two dilations. At each window the two actual readouts have
arguments `c U(z)/Q_a^h + (C+b_a)/Q_a^h`, `d U(z)/Q_a^h + (C+b_a)/Q_a^h`. Thus the full product is
exact, since the fixed constant is added before the digit extraction. The reference at the
selected height is the `c` factor. We verify first the tests for the model".

* `dil_eval_pure`: for a pure power plus a constant (or an affine `P`), `P(x) = A x^s + C`.
* `DilPowerShape`: the label structure (one group, one label per base, the bases of the shape
  enumerate the machines, the reference at the distinguished base).
* `dilPowerModel` (`U(w) = A w^s` at an integer point `w`), `dilPowerShift` (`C + b_a`).
* `dilTwoPeriodicValue_power_eq`, `dilTwoScalarValue_power_eq`: on a piece where all arguments are
  nonnegative and inside the full window ranges, the periodic two-readout value is
  `𝓑(pn) conj 𝓑(p'n) e(θn) / 4`, resp. `χ(P(pn)+b) conj χ(P(p'n)+b) e(θn)`.
* `DilPowerModelStatement`: the arithmetic preparation of `F2`/`F3` (the model type and the cap
  on `ε` first, then for every admissible `ε` and all caps a prime threshold, then for the primes
  fixed exponents and, for every large `X`, local models of `U`); it does not involve the
  automata.
* `dilPowerPreparation_of_model` (with `TwoSlopesAutomatonStatement`) and
  `dilScalarPowerPreparation_of_model` (with `TwoSlopesScalarStatement`).
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-- Paper: "Here `P(n) = A n^s + C`": a pure power plus a constant, or an affine polynomial, is
its leading term plus its constant term. -/
theorem dil_eval_pure {P : Polynomial ℚ} (hP : DilPurePower P ∨ DilAffine P) (x : ℝ) :
    (P.map (Rat.castHom ℝ)).eval x =
      (P.leadingCoeff : ℝ) * x ^ P.natDegree + (P.coeff 0 : ℝ) := by
  have hdeg : 1 ≤ P.natDegree := by
    rcases hP with h | h
    · exact le_trans (by norm_num) h.1
    · unfold DilAffine at h
      omega
  have hmid : ∀ j, 1 ≤ j → j < P.natDegree → P.coeff j = 0 := by
    rcases hP with h | h
    · exact h.2
    · intro j h1 h2
      unfold DilAffine at h
      omega
  obtain ⟨k, hk⟩ : ∃ k, P.natDegree = k + 1 := ⟨P.natDegree - 1, by omega⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range k, (Rat.castHom ℝ) (P.coeff (i + 1)) * x ^ (i + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hmid (i + 1) (by omega) (by rw [hk]; exact Nat.succ_lt_succ (Finset.mem_range.mp hi)),
      map_zero, zero_mul]
  rw [hzero, Polynomial.leadingCoeff, hk]
  simp only [Rat.coe_castHom, pow_zero, mul_one, pow_succ]
  ring

/-- Paper, `F2`/`F3`: the label structure of the model `U`. One group, one label per base, the
bases of the shape enumerate the machines, and the reference sits at the distinguished base. -/
structure DilPowerShape {t : ℕ} (q : Fin t → ℕ) (sel : Fin t) where
  model : DilTwoModel
  mach : Fin model.shape.baseCount → Fin t
  mach_bijective : Function.Bijective mach
  base_eq : ∀ a, model.shape.base a = q (mach a)
  reference_mach : mach model.fixed.reference.2.1 = sel

/-- The common model `U(w) = A w^s` at an integer point `w`. -/
def dilPowerModel (P : Polynomial ℚ) (w : ℤ) : ℝ :=
  (P.leadingCoeff : ℝ) * (w : ℝ) ^ P.natDegree

/-- The constant `C + b_a` of a label, added before the digit extraction. -/
def dilPowerShift {t : ℕ} {q : Fin t → ℕ} {sel : Fin t} (labels : DilPowerShape q sel)
    (P : Polynomial ℚ) (b : Fin t → ℤ) (label : LocalLabel labels.model.shape) : ℝ :=
  (P.coeff 0 : ℝ) + (b (labels.mach label.2.1) : ℝ)

/-- The readout `m^s U(n) + C + b_a` is the integer input `P(mn) + b_a`. -/
theorem dil_power_readout_eq {t : ℕ} {q : Fin t → ℕ} {sel : Fin t} (labels : DilPowerShape q sel)
    {P : Polynomial ℚ} (hPint : IntegerValued P) (hP : DilPurePower P ∨ DilAffine P)
    (b : Fin t → ℤ) (m n : ℕ) (label : LocalLabel labels.model.shape) :
    ((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P (n : ℤ) + dilPowerShift labels P b label =
      ((intEval P (m * n) + b (labels.mach label.2.1) : ℤ) : ℝ) := by
  have h := dilShiftPoly_eval hPint m (b (labels.mach label.2.1)) n
  rw [← h]
  unfold dilShiftPoly dilPowerModel dilPowerShift
  rw [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C, dil_eval_pure hP, Int.cast_natCast]
  push_cast
  ring

/-- For one group and one position per base, a product over the labels of a function of the
machine is the product over the machines. -/
theorem dil_prod_labels_one_group {t : ℕ} {q : Fin t → ℕ} {sel : Fin t}
    (labels : DilPowerShape q sel) (f : Fin t → ℂ) :
    (∏ label : LocalLabel labels.model.shape, f (labels.mach label.2.1)) = ∏ c, f c := by
  have hinner : ∀ g : Fin labels.model.shape.groups,
      (∏ σ : (Σ a : Fin labels.model.shape.baseCount, Fin (labels.model.shape.positionCount a)),
        f (labels.mach σ.1)) = ∏ c, f c := by
    intro g
    have hone : ∀ a : Fin labels.model.shape.baseCount,
        (∏ _j : Fin (labels.model.shape.positionCount a), f (labels.mach a)) =
          f (labels.mach a) := by
      intro a
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        labels.model.positionCount_eq a, pow_one]
    refine (Fintype.prod_sigma _).trans ?_
    refine (Finset.prod_congr rfl (fun a _ => hone a)).trans ?_
    exact labels.mach_bijective.prod_comp f
  refine (Fintype.prod_prod_type _).trans ?_
  refine (Finset.prod_congr rfl (fun g _ => hinner g)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, labels.model.groups_eq, pow_one]

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
  {S : Fin t → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
  {M : ∀ a, Automaton (q a) (S a)} (F : ∀ a, ResetFrame (M a))

/-- The row kind of a label: the terminal difference row at the distinguished base, otherwise
the ordinary or the finite-state row (the same for both readouts). -/
def dilPowerKind {sel : Fin t} (labels : DilPowerShape q sel) (structured : Fin t → Bool)
    (label : LocalLabel labels.model.shape) : ComparisonRowKind :=
  if labels.mach label.2.1 = sel then .balanced
  else if structured (labels.mach label.2.1) then .structured else .original

/-- Paper: "Thus the full product is exact, since the fixed constant is added before the digit
extraction." On a piece where all arguments are nonnegative and inside the full window ranges,
the periodic two-readout value is `𝓑(pn) conj 𝓑(p'n) e(θn) / 4`. -/
theorem dilTwoPeriodicValue_power_eq {sel : Fin t} (labels : DilPowerShape q sel)
    (epsilon N : ℝ) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP : DilPurePower P ∨ DilAffine P) (b : Fin t → ℤ)
    (p p' : ℕ) (θ : ℝ) (n : ℕ) (hpos : DilPositive P b p p' n)
    (hrange : ∀ label,
      ((p ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n + dilPowerShift labels P b label <
        (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^
          localUpperHeight labels.model.fixed epsilon N label.2.1 ∧
      ((p' ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n + dilPowerShift labels P b label <
        (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^
          localUpperHeight labels.model.fixed epsilon N label.2.1) :
    dilTwoPeriodicValue hq F labels.model.fixed epsilon N labels.mach o
        (dilPowerKind labels structured) (dilPowerKind labels structured) (fun _ => 0)
        (fun _ => 1) (p ^ P.natDegree) (p' ^ P.natDegree) (dilPowerModel P)
        (dilPowerShift labels P b) (dilPowerShift labels P b) (fun w => θ * w) (n : ℤ) =
      dilTerm hq F sel structured o P b p p' θ n / 4 := by
  let kindOf : Fin t → ComparisonRowKind := fun c =>
    if c = sel then .balanced else if structured c then .structured else .original
  have hlabel : ∀ (m : ℕ) (parity : ℕ),
      (∀ a, 0 ≤ intEval P (m * n) + b a) →
      (∀ label, ((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n + dilPowerShift labels P b label <
        (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^
          localUpperHeight labels.model.fixed epsilon N label.2.1) →
      (∏ label : LocalLabel labels.model.shape, conjugatePow parity
        (cmpRow hq F o (labels.mach label.2.1) (dilPowerKind labels structured label)
          (cmpPeriodicNat (localBaseRadix labels.model.fixed epsilon N label.2.1)
            (localUpperHeight labels.model.fixed epsilon N label.2.1)
            (((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
              dilPowerShift labels P b label)))) =
        conjugatePow parity (fdProduct hq F sel structured o P b (m * n) / 2) := by
    intro m parity hnonneg hlt
    have hrow : ∀ label : LocalLabel labels.model.shape,
        conjugatePow parity
          (cmpRow hq F o (labels.mach label.2.1) (dilPowerKind labels structured label)
            (cmpPeriodicNat (localBaseRadix labels.model.fixed epsilon N label.2.1)
              (localUpperHeight labels.model.fixed epsilon N label.2.1)
              (((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
                dilPowerShift labels P b label))) =
          (fun c => conjugatePow parity
            (cmpRow hq F o c (kindOf c) (intEval P (m * n) + b c).toNat))
            (labels.mach label.2.1) := by
      intro label
      have hval := dil_power_readout_eq labels hPint hP b m n label
      have hlt' : intEval P (m * n) + b (labels.mach label.2.1) <
          ((localBaseRadix labels.model.fixed epsilon N label.2.1 : ℕ) : ℤ) ^
            localUpperHeight labels.model.fixed epsilon N label.2.1 := by
        have h := hlt label
        rw [hval] at h
        exact_mod_cast h
      rw [hval, cmpPeriodicNat_intCast (hnonneg _) hlt']
      rfl
    rw [Finset.prod_congr rfl (fun label _ => hrow label),
      dil_prod_labels_one_group labels (fun c => conjugatePow parity
        (cmpRow hq F o c (kindOf c) (intEval P (m * n) + b c).toNat))]
    have hprodconj : ∀ (k : ℕ) (g : Fin t → ℂ),
        (∏ c, conjugatePow k (g c)) = conjugatePow k (∏ c, g c) := by
      intro k g
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [conjugatePow]
        rw [← map_prod, ih]
    rw [hprodconj parity]
    exact congrArg (conjugatePow parity)
      (dil_rows_prod_eq_half hq F sel structured o P b (m * n) hnonneg)
  unfold dilTwoPeriodicValue dilTerm
  rw [hlabel p 0 (fun a => (hpos a).1) (fun label => (hrange label).1),
    hlabel p' 1 (fun a => (hpos a).2) (fun label => (hrange label).2), cmp_eR_eq_e]
  simp only [conjugatePow, Int.cast_natCast, map_div₀, map_ofNat]
  ring

/-- Paper: "We also allow a single active scalar digit character in place of this product",
case `F2`/`F3`: at one base, on a piece where both arguments are nonnegative and inside the full
window ranges, the scalar two-readout value is `χ(P(pn)+b) conj χ(P(p'n)+b) e(θn)`. -/
theorem dilTwoScalarValue_power_eq {q₀ : ℕ} (labels : DilPowerShape (fun _ : Fin 1 => q₀) 0)
    (epsilon N : ℝ) (hQ : ∀ a, 2 ≤ localBaseRadix labels.model.fixed epsilon N a)
    (wt : ℕ → ℝ) (hw0 : wt 0 = 0) {P : Polynomial ℚ} (hPint : IntegerValued P)
    (hP : DilPurePower P ∨ DilAffine P) (b : ℤ) (p p' : ℕ) (θ : ℝ) (n : ℕ)
    (hpos : 0 ≤ intEval P (p * n) + b ∧ 0 ≤ intEval P (p' * n) + b)
    (hrange : ∀ label,
      ((p ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n + dilPowerShift labels P (fun _ => b) label <
        (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^
          localUpperHeight labels.model.fixed epsilon N label.2.1 ∧
      ((p' ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
          dilPowerShift labels P (fun _ => b) label <
        (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^
          localUpperHeight labels.model.fixed epsilon N label.2.1) :
    dilTwoScalarValue labels.model.fixed epsilon N q₀ wt (p ^ P.natDegree) (p' ^ P.natDegree)
        (dilPowerModel P) (dilPowerShift labels P (fun _ => b))
        (dilPowerShift labels P (fun _ => b)) (fun w => θ * w) (n : ℤ) =
      dilScalarTerm q₀ wt P b p p' θ n := by
  have hchar : ∀ (m : ℕ) (w : ℕ → ℝ), w 0 = 0 → 0 ≤ intEval P (m * n) + b →
      ∀ label : LocalLabel labels.model.shape,
      ((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
          dilPowerShift labels P (fun _ => b) label <
        (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^
          localUpperHeight labels.model.fixed epsilon N label.2.1 →
      (∏ height ∈ Finset.Icc 1 (localUpperHeight labels.model.fixed epsilon N label.2.1),
        windowCellValue (localBaseRadix labels.model.fixed epsilon N label.2.1)
          (digitCharacter q₀ w)
          ((((m ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
            dilPowerShift labels P (fun _ => b) label) /
            (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^ height)) =
        digitCharacter q₀ w (intEval P (m * n) + b).toNat := by
    intro m w hw hnonneg label hlt
    have hval := dil_power_readout_eq labels hPint hP (fun _ => b) m n label
    have hbase : labels.model.shape.base label.2.1 = q₀ := labels.base_eq _
    have hb := dil_baseRadix_exponent_pos labels.model.fixed label.2.1 (hQ label.2.1)
    have hlt' : intEval P (m * n) + b <
        ((localBaseRadix labels.model.fixed epsilon N label.2.1 : ℕ) : ℤ) ^
          localUpperHeight labels.model.fixed epsilon N label.2.1 := by
      rw [hval] at hlt
      exact_mod_cast hlt
    have hprod := digitWindow_product_Icc_of_floor_bounds
      (labels.model.shape.base_ge_two label.2.1) hb w hw
      (localUpperHeight labels.model.fixed epsilon N label.2.1)
      ((intEval P (m * n) + b : ℤ) : ℝ)
      (by rw [Int.floor_intCast]; exact hnonneg)
      (by rw [Int.floor_intCast]; exact hlt')
    rw [Int.floor_intCast] at hprod
    have key : ∀ v : ℕ, digitCharacter (labels.model.shape.base label.2.1) w v =
        digitCharacter q₀ w v := fun v => by rw [hbase]
    rw [hval]
    calc (∏ height ∈ Finset.Icc 1 (localUpperHeight labels.model.fixed epsilon N label.2.1),
          windowCellValue (localBaseRadix labels.model.fixed epsilon N label.2.1)
            (digitCharacter q₀ w) (((intEval P (m * n) + b : ℤ) : ℝ) /
              (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^ height)) =
        ∏ height ∈ Finset.Icc 1 (localUpperHeight labels.model.fixed epsilon N label.2.1),
          digitWindow (labels.model.shape.base label.2.1)
            (localBaseRadix labels.model.fixed epsilon N label.2.1) w
            (((intEval P (m * n) + b : ℤ) : ℝ) /
              (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^ height) := by
          apply Finset.prod_congr rfl
          intro height _
          unfold windowCellValue digitWindow
          rw [key]
      _ = digitCharacter (labels.model.shape.base label.2.1) w (intEval P (m * n) + b).toNat :=
          hprod
      _ = _ := key _
  unfold dilTwoScalarValue dilScalarTerm digitCharZ
  rw [ite_eq_left hpos.1, ite_eq_left hpos.2, cmp_eR_eq_e]
  have hlab : ∀ label : LocalLabel labels.model.shape,
      (∏ height ∈ Finset.Icc 1 (localUpperHeight labels.model.fixed epsilon N label.2.1),
        windowCellValue (localBaseRadix labels.model.fixed epsilon N label.2.1)
            (digitCharacter q₀ wt)
            ((((p ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
              dilPowerShift labels P (fun _ => b) label) /
              (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^ height) *
          windowCellValue (localBaseRadix labels.model.fixed epsilon N label.2.1)
            (digitCharacter q₀ (fun digit => -wt digit))
            ((((p' ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
              dilPowerShift labels P (fun _ => b) label) /
              (localBaseRadix labels.model.fixed epsilon N label.2.1 : ℝ) ^ height)) =
        (fun _ : Fin 1 => digitCharacter q₀ wt (intEval P (p * n) + b).toNat *
          conj (digitCharacter q₀ wt (intEval P (p' * n) + b).toNat)) (labels.mach label.2.1) := by
    intro label
    rw [Finset.prod_mul_distrib, hchar p wt hw0 hpos.1 label (hrange label).1,
      hchar p' (fun digit => -wt digit) (by simp [hw0]) hpos.2 label (hrange label).2,
      digitCharacter_neg]
  rw [Finset.prod_congr rfl (fun label _ => hlab label),
    dil_prod_labels_one_group labels (fun _ : Fin 1 =>
      digitCharacter q₀ wt (intEval P (p * n) + b).toNat *
        conj (digitCharacter q₀ wt (intEval P (p' * n) + b).toNat)), Fintype.prod_unique]
  beta_reduce
  rw [Int.cast_natCast]
  ring

/-! ## The arithmetic preparation and the translations -/

/-- A two-readout retained test persists for a larger constant. -/
theorem dilTwoRetainedTest_mono {q₀ ℓ c d : ℕ} {hq₀ : 2 ≤ q₀} {cellC cellD : ℕ → ℂ}
    {cubeCap copyCap : ℕ} {zeta constant constant' : ℝ}
    (h : DilTwoRetainedTest q₀ ℓ c d hq₀ cellC cellD cubeCap copyCap zeta constant)
    (h0 : 0 ≤ constant) (hle : constant ≤ constant') :
    DilTwoRetainedTest q₀ ℓ c d hq₀ cellC cellD cubeCap copyCap zeta constant' :=
  fun n hn J J' hJ hJ' selected parity parity' =>
    dil_twoSlopesTableBound_mono (h n hn J J' hJ hJ' selected parity parity') le_rfl h0 hle

/-- Paper: "since `c = p^s` and `d = p'^s` (or `c = p`, `d = p'`) are coprime, prime to every
base, and all prime factors of `c` exceed `p₀`". -/
theorem dil_twoSlopesAdmissible_of_primes {q₀ p₀ p p' s : ℕ} (hq₀ : 2 ≤ q₀) (hp : p.Prime)
    (hp' : p'.Prime) (hlt : p' < p) (hs : 1 ≤ s) (hq₀p' : q₀ < p') (hp₀ : p₀ < p') :
    ArithmeticTools.TwoSlopesAdmissible q₀ p₀ (p ^ s) (p' ^ s) :=
  ⟨Nat.pow_lt_pow_left hlt (by omega), Nat.one_le_pow _ _ hp'.pos,
    dil_pow_coprime_of_lt hp (by omega) (by omega), dil_pow_coprime_of_lt hp' (by omega) hq₀p',
    Nat.Coprime.pow s s ((Nat.coprime_primes hp hp').mpr (by omega)),
    fun l hl hdvd => by
      have := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hdvd)
      omega⟩

/-- Paper: `integer-fixed.tex`, "A pure power plus a constant" and "For `s = 1`", the arithmetic
preparation, in the paper's order. The model type (one group, one label per base, reference at
the distinguished base) and the cap on `ε` ("decreased to at most `λυ/10^4`", resp.
"`0 < ε_0 ≤ 10^{-6} Λ_0`") are fixed first. For every admissible `ε` below the cap and all caps
of the local theorem there is a prime threshold; for primes `p > p' > p₀` there are fixed
exponents such that for every large `X`, all shifts, all phases and every interval on which all
arguments are nonnegative there is a local model of `U(w) = A w^s` with the constants `C + b_a`
for both readouts and the twist `θ w`: a verified configuration with the tests for the model
(`DilTwoHypotheses`: "Test (i) reduces to `R_0^s A(k/U'+l/T_*)` […] Test (ii) holds with slope
`D'(BU)'(x)` and zero residual […] There is one retained model and (iv) is empty"), the
translation estimate for every `G` bounded by one, the selected height inside the window range,
and full window ranges dominating both readouts on the interval. The automata do not enter. -/
def DilPowerModelStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ), (∀ a, 2 ≤ q a) → MulIndependentBases q → ∀ sel : Fin t,
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      (DilPurePower P ∨ DilAffine P) → ∀ B₀ : ℝ, 0 < B₀ →
    ∃ (labels : DilPowerShape q sel) (cap : ℝ), 0 < cap ∧
      ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ cap → ∀ cubeCap copyCap : ℕ,
      ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
        ∃ (scalePower errorPower errorConstant X₀ : ℝ), 0 < scalePower ∧ 0 < errorPower ∧
          ∀ X : ℝ, X₀ ≤ X → 2 ≤ X → ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
            ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
              (∀ n ∈ Finset.Icc m₁ m₂, DilPositive P b p p' n) →
              ∃ lm : DilTwoLocalModel (labels.model.template epsilon hepsilon cubeCap copyCap)
                  X scalePower (dilPowerModel P) (dilPowerShift labels P b)
                  (dilPowerShift labels P b) (fun w => θ * w)
                  (fun G => (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, G n)
                  (errorConstant * X ^ (-errorPower)),
                lm.configuration.grid.retainedHeight ≤
                  localUpperHeight labels.model.fixed epsilon lm.configuration.scale
                    labels.model.fixed.reference.2.1 ∧
                ∀ label, ∀ n ∈ Finset.Icc m₁ m₂,
                  ((p ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
                      dilPowerShift labels P b label <
                    (localBaseRadix labels.model.fixed epsilon lm.configuration.scale
                      label.2.1 : ℝ) ^
                      localUpperHeight labels.model.fixed epsilon lm.configuration.scale
                        label.2.1 ∧
                  ((p' ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
                      dilPowerShift labels P b label <
                    (localBaseRadix labels.model.fixed epsilon lm.configuration.scale
                      label.2.1 : ℝ) ^
                      localUpperHeight labels.model.fixed epsilon lm.configuration.scale
                        label.2.1

/-- Paper: "Lemma `b:two-slopes` now applies […] Choose the prime threshold larger than the
maximum required by the lemma for these finitely many counts and selected machines": the
arithmetic preparation of `F2`/`F3` with `b:two-slopes` for automaton entries gives the
product preparation. -/
theorem dilPowerPreparation_of_model (hA : ArithmeticTools.TwoSlopesAutomatonStatement.{0, 0})
    (h : DilPowerModelStatement) : DilPowerPreparationStatement := by
  intro t q hq hind S _ _ M F sel P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨labels, cap, hcap, hprep⟩ := h t q hq hind sel P hPint hdeg hlc hc B₀ hB₀
  refine ⟨1, fun _ => labels.model, cap, hcap, ?_⟩
  intro epsilon hepsilon hepsilonCap cubeCap copyCap
  obtain ⟨p₀M, hpM⟩ := hprep (epsilon 0) (hepsilon 0) (hepsilonCap 0) (cubeCap 0) (copyCap 0)
  obtain ⟨p₀T, hT⟩ := dilTwo_eventually_retained_terms hq F hA labels.model.fixed labels.mach
    labels.base_eq (cubeCap 0) (copyCap 0)
  refine ⟨max p₀M (max p₀T (∑ a, q a)), fun p p' hp hp' h1 h2 => ?_⟩
  have hp'M : p₀M < p' := lt_of_le_of_lt (le_max_left _ _) h1
  have hp'T : p₀T < p' :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h1
  have hqsel : q (labels.mach labels.model.fixed.reference.2.1) < p' :=
    lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)).trans ((le_max_right _ _).trans (le_max_right _ _))) h1
  have hadm := dil_twoSlopesAdmissible_of_primes (s := P.natDegree) (hq _) hp hp' h2 hdeg hqsel
    hp'T
  obtain ⟨ζ, K, hζ, hK, hret⟩ := hT _ _ hadm
  obtain ⟨scalePower, errorPower, errorConstant, X₀, hsp, hep, hmodel⟩ :=
    hpM p p' hp hp' hp'M h2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_local_height_cap_atEpsilon labels.model.fixed (hepsilon 0))
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hsp).eventually (eventually_ge_atTop N₁))
  let cap' := localHeightCapAtEpsilon labels.model.fixed (epsilon 0)
  let R : ℕ := Finset.univ.sup fun c : Fin t => Fintype.card (Automaton.ImageState (S := S c))
  let termCap : ℕ := ((R ^ cap') ^ (Fintype.card (LocalLabel labels.model.shape) + 1)) *
    (R ^ cap') ^ Fintype.card (LocalLabel labels.model.shape)
  let constant : ℝ := max 1 (max errorConstant (max K (termCap : ℝ)))
  let parameters : CmpParameters :=
    { scalePower := scalePower
      scalePower_pos := hsp
      errorPower := errorPower
      errorPower_pos := hep
      retainedPower := ζ
      retainedPower_pos := hζ
      constant := constant
      constant_ge_one := le_max_left _ _
      configurationCap := 1
      termCap := termCap }
  refine ⟨parameters, max X₀ X₁, ?_⟩
  intro X hX hX2 b hb o ho hzero structured θ m₁ m₂ hm₁ hm₂ hpos
  obtain ⟨lm, hrh, hrange⟩ :=
    hmodel X ((le_max_left _ _).trans hX) hX2 b hb θ m₁ m₂ hm₁ hm₂ hpos
  have hN : N₁ ≤ lm.configuration.scale :=
    (hX₁ X ((le_max_right _ _).trans hX)).trans lm.configuration.scale_lower
  have hcapN := hN₁ lm.configuration.scale hN lm.configuration.grid
  have hrh1 := lm.configuration.grid.retainedHeight_pos
  have hupcap := (hcapN labels.model.fixed.reference.2.1).2
  have hsel : localUpperHeight labels.model.fixed (epsilon 0) lm.configuration.scale
      labels.model.fixed.reference.2.1 =
      (lm.configuration.grid.retainedHeight - 1) +
        ((localUpperHeight labels.model.fixed (epsilon 0) lm.configuration.scale
          labels.model.fixed.reference.2.1 - lm.configuration.grid.retainedHeight) + 1) := by
    omega
  have hcard : Fintype.card (DilCTerm (M := M) labels.model.fixed (epsilon 0)
      lm.configuration.scale labels.mach (lm.configuration.grid.retainedHeight - 1)
      (localUpperHeight labels.model.fixed (epsilon 0) lm.configuration.scale
        labels.model.fixed.reference.2.1 - lm.configuration.grid.retainedHeight) ×
      DilDTerm (M := M) labels.model.fixed (epsilon 0) lm.configuration.scale labels.mach) ≤
      termCap := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul
      (card_dilCTerm_le (M := M) labels.model.fixed (epsilon 0) lm.configuration.scale
        labels.mach _ _ cap' (by omega) (fun a => (hcapN a).2))
      (card_dilDTerm_le (M := M) labels.model.fixed (epsilon 0) lm.configuration.scale
        labels.mach cap' (fun a => (hcapN a).2))
  have hkind : dilPowerKind labels structured labels.model.fixed.reference = .balanced := by
    unfold dilPowerKind
    rw [ite_eq_left labels.reference_mach]
  have hconstTerm : (termCap : ℝ) ≤ constant :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hconstK : K ≤ constant :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hconstE : errorConstant ≤ constant := (le_max_left _ _).trans (le_max_right _ _)
  have hheight : lm.configuration.grid.retainedHeight - 1 + 1 =
      lm.configuration.grid.retainedHeight := by omega
  have hretained : ∀ term : DilCTerm (M := M) labels.model.fixed (epsilon 0)
      lm.configuration.scale labels.mach (lm.configuration.grid.retainedHeight - 1)
      (localUpperHeight labels.model.fixed (epsilon 0) lm.configuration.scale
        labels.model.fixed.reference.2.1 - lm.configuration.grid.retainedHeight) ×
      DilDTerm (M := M) labels.model.fixed (epsilon 0) lm.configuration.scale labels.mach,
      DilTwoRetainedTest (labels.model.shape.base labels.model.fixed.reference.2.1)
        (dilTwoRadixExponent labels.model.fixed (epsilon 0) lm.configuration.scale)
        (p ^ P.natDegree) (p' ^ P.natDegree)
        (labels.model.shape.base_ge_two labels.model.fixed.reference.2.1)
        (dilCTable hq F labels.model.fixed (epsilon 0) lm.configuration.scale labels.mach term.1
          labels.model.fixed.reference lm.configuration.grid.retainedHeight)
        (dilDTable hq F labels.model.fixed (epsilon 0) lm.configuration.scale labels.mach term.2
          labels.model.fixed.reference lm.configuration.grid.retainedHeight)
        (cubeCap 0) (copyCap 0) ζ constant := by
    intro term
    have hr := hret (epsilon 0) lm.configuration.scale _ _ hsel term
    rw [hheight] at hr
    exact dilTwoRetainedTest_mono hr hK.le hconstK
  have hsrc : (4 : ℂ)⁻¹ * ((X : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc m₁ m₂, dilTerm hq F sel structured o P b p p' θ n) =
      (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂,
        dilTwoPeriodicValue hq F labels.model.fixed (epsilon 0) lm.configuration.scale
          labels.mach o (dilPowerKind labels structured) (dilPowerKind labels structured)
          (fun _ => 0) (fun _ => 1) (p ^ P.natDegree) (p' ^ P.natDegree) (dilPowerModel P)
          (dilPowerShift labels P b) (dilPowerShift labels P b) (fun w => θ * w) (n : ℤ) := by
    rw [Finset.sum_congr rfl (fun n hn => dilTwoPeriodicValue_power_eq hq F labels (epsilon 0)
      lm.configuration.scale structured o hPint hc b p p' θ n (hpos n hn)
      (fun label => hrange label n hn))]
    rw [← Finset.sum_div]
    ring
  have herr := dilTwoSubstitutionMean_automatic hq F lm labels.mach labels.base_eq o ho hzero
    (dilPowerKind labels structured) (dilPowerKind labels structured) hkind (fun _ => 0)
    (fun _ => 1) (p ^ P.natDegree) (p' ^ P.natDegree) _ _ hsel termCap hcard constant
    hconstTerm ζ constant hretained
  refine ⟨{ pieceCount := 1
            pieceCount_le := le_rfl
            templateIndex := fun _ => 0
            configuration := fun _ => lm.configuration
            substitution := fun _ => dilTwoAutomaticSubstitution hq F lm labels.mach
              labels.base_eq o ho hzero (dilPowerKind labels structured)
              (dilPowerKind labels structured) hkind (fun _ => 0) (fun _ => 1)
              (p ^ P.natDegree) (p' ^ P.natDegree) _ _ hsel termCap hcard constant hconstTerm ζ
              constant hretained
            translation_error := ?_ }⟩
  rw [Fin.sum_univ_one, hsrc]
  refine herr.trans ?_
  exact mul_le_mul_of_nonneg_right hconstE (Real.rpow_nonneg (by linarith) _)

/-- The arithmetic preparation of `F2`/`F3` at one base with `b:two-slopes` for scalar
digit characters gives the scalar preparation. -/
theorem dilScalarPowerPreparation_of_model (hS : ArithmeticTools.TwoSlopesScalarStatement.{0, 0})
    (h : DilPowerModelStatement) : DilScalarPowerPreparationStatement := by
  intro q₀ hq₀ wt hw0 hact P hPint hdeg hlc hc B₀ hB₀
  obtain ⟨labels, cap, hcap, hprep⟩ := h 1 (fun _ => q₀) (fun _ => hq₀)
    (dil_mulIndependent_one q₀) 0 P hPint hdeg hlc hc B₀ hB₀
  refine ⟨1, fun _ => labels.model, cap, hcap, ?_⟩
  intro epsilon hepsilon hepsilonCap cubeCap copyCap
  obtain ⟨p₀M, hpM⟩ := hprep (epsilon 0) (hepsilon 0) (hepsilonCap 0) (cubeCap 0) (copyCap 0)
  obtain ⟨p₀T, hT⟩ := dilTwoRetained_scalar hS hq₀ (cubeCap 0) (copyCap 0)
  refine ⟨max p₀M (max p₀T q₀), fun p p' hp hp' h1 h2 => ?_⟩
  have hp'M : p₀M < p' := lt_of_le_of_lt (le_max_left _ _) h1
  have hp'T : p₀T < p' :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h1
  have hq₀p' : q₀ < p' := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) h1
  have hadm := dil_twoSlopesAdmissible_of_primes (s := P.natDegree) hq₀ hp hp' h2 hdeg hq₀p'
    hp'T
  obtain ⟨ζ, K, hζ, hK, hret⟩ := hT _ _ hadm wt (fun digit => -wt digit) hw0 (by simp [hw0])
    hact
  obtain ⟨scalePower, errorPower, errorConstant, X₀, hsp, hep, hmodel⟩ :=
    hpM p p' hp hp' hp'M h2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventual_local_radix_bounds_atEpsilon labels.model.fixed (hepsilon 0))
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hsp).eventually (eventually_ge_atTop N₁))
  let constant : ℝ := max 1 (max errorConstant K)
  let parameters : CmpParameters :=
    { scalePower := scalePower
      scalePower_pos := hsp
      errorPower := errorPower
      errorPower_pos := hep
      retainedPower := ζ
      retainedPower_pos := hζ
      constant := constant
      constant_ge_one := le_max_left _ _
      configurationCap := 1
      termCap := 1 }
  refine ⟨parameters, max X₀ X₁, ?_⟩
  intro X hX hX2 b hb θ m₁ m₂ hm₁ hm₂ hpos
  obtain ⟨lm, hrh, hrange⟩ := hmodel X ((le_max_left _ _).trans hX) hX2 (fun _ => b)
    (fun _ => hb) θ m₁ m₂ hm₁ hm₂ (fun n hn _ => hpos n hn)
  have hN : N₁ ≤ lm.configuration.scale :=
    (hX₁ X ((le_max_right _ _).trans hX)).trans lm.configuration.scale_lower
  have hQ : ∀ a, 2 ≤ localBaseRadix labels.model.fixed (epsilon 0) lm.configuration.scale a :=
    fun a => by
      have := ((hN₁ lm.configuration.scale hN).2 a).2.2
      omega
  have hconstK : K ≤ constant := (le_max_right _ _).trans (le_max_right _ _)
  have hconstE : errorConstant ≤ constant := (le_max_left _ _).trans (le_max_right _ _)
  have hretained : DilTwoRetainedTest (labels.model.shape.base labels.model.fixed.reference.2.1)
      (dilTwoRadixExponent labels.model.fixed (epsilon 0) lm.configuration.scale)
      (p ^ P.natDegree) (p' ^ P.natDegree)
      (labels.model.shape.base_ge_two labels.model.fixed.reference.2.1)
      (digitCharacter q₀ wt) (digitCharacter q₀ (fun digit => -wt digit))
      (cubeCap 0) (copyCap 0) ζ constant :=
    dilTwoRetainedTest_congr_base (labels.base_eq _).symm _ _
      (dilTwoRetainedTest_mono (hret _) hK.le hconstK)
  have hsrc : (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, dilScalarTerm q₀ wt P b p p' θ n =
      (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂,
        dilTwoScalarValue labels.model.fixed (epsilon 0) lm.configuration.scale q₀ wt
          (p ^ P.natDegree) (p' ^ P.natDegree) (dilPowerModel P)
          (dilPowerShift labels P (fun _ => b)) (dilPowerShift labels P (fun _ => b))
          (fun w => θ * w) (n : ℤ) := by
    congr 1
    exact Finset.sum_congr rfl (fun n hn => (dilTwoScalarValue_power_eq labels (epsilon 0)
      lm.configuration.scale hQ wt hw0 hPint hc b p p' θ n (hpos n hn)
      (fun label => hrange label n hn)).symm)
  have herr := dilTwoSubstitutionMean_scalar lm q₀ wt (p ^ P.natDegree) (p' ^ P.natDegree) 1
    le_rfl constant (by simp [constant]) ζ constant hretained
  refine ⟨{ pieceCount := 1
            pieceCount_le := le_rfl
            templateIndex := fun _ => 0
            configuration := fun _ => lm.configuration
            substitution := fun _ => dilTwoScalarSubstitution lm q₀ wt (p ^ P.natDegree)
              (p' ^ P.natDegree) 1 le_rfl constant (by simp [constant]) ζ constant hretained
            translation_error := ?_ }⟩
  rw [Fin.sum_univ_one, hsrc]
  refine herr.trans ?_
  exact mul_le_mul_of_nonneg_right hconstE (Real.rpow_nonneg (by linarith) _)

end GelfondSarnak.AutomaticOrbits
