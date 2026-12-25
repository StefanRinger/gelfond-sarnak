import GelfondSarnak.AutomaticOrbits.DilationF1Slope
import GelfondSarnak.AutomaticOrbits.DilationSepModel
import GelfondSarnak.Automata.RationalPolynomialDenominator

/-!
# The local models of `F1`, building blocks

Paper, `appendices/integer-fixed.tex` ("Two or more positive-degree terms"):

"Use `g=2`, `m_1=p'`, `m_2=p`, `L=1` and the following local parameters. […] The models are
`P_{i,a}(z)=P(m_i(n+z))+b_a` with `C_i=A m_i^s` and `A=lc(P)>0`. Retain just `(2,*)`."

* `dilF1Fixed`: the fixed local parameters. A copy of `Transfer.polynomialFixed`
  (`Transfer/PolynomialFixed.lean`) with `β = 1/10` (`h_{b,*} = 1/10 + α`, `h_{b,a} = 2sρ`),
  `badBound = 1` and the root exponent capped: `testPower = min(polynomialTestPower, cap)`.
  Since `localEpsilon ≤ testPower` (`PolynomialRows.localEpsilon_le_testPower`), the cap bounds
  the local exponent. (Paper: "Choose `ε_0` by the tree […], decreased to at most `λυ/10^4`";
  here the tree's own `ε` is made small through the cap.)
* `dilF1ModelPoly`: the model `P(m(n+z)) + b` as a real polynomial in `z`, with its degree and
  leading coefficient `A m^s`.
* `dilF1_expansion`: test (ii) with zero residual ("The exact expansion at `z ≡ x mod R_0` has
  slope `D'u_0F_i'(x)` modulo `M_0` since `R_0 ∣ D'` and `M_0 ∣ (D')^2`. The residual is zero").
* `dilF1_eventually_roots`: test (i) ("Absorb the fixed powers into the integers `k,l`"), from
  `TestGeometry.eventual_typeI_upper_tests` with the coefficient `A`.
* `dilF1_poly_abs_le`, `dilF1_numeric`, `dilF1_threshold_numeric`: size bounds and the final
  numerical inequalities of test (iii).
-/

set_option autoImplicit false

noncomputable section
open Classical Filter Polynomial
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer TestGeometry

/-! ## The fixed local parameters -/

/-- Paper: `integer-fixed.tex`, the fixed local parameters of `F1`. Copied from
`Transfer.polynomialFixed` (`Transfer/PolynomialFixed.lean`) with `β = 1/10`, `badBound = 1` and
the root exponent `min(polynomialTestPower, cap)`. -/
def dilF1Fixed (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length cap : ℝ) (hcap : 0 < cap)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (1 / 10) a + 1 < length) :
    LocalFixed shape where
  heightScale := bottomExponent star shape.degree
    (testRho shape.degree (primeProportion (shape.base star) p))
    (testAlpha shape.degree (primeProportion (shape.base star) p)) (1 / 10)
  heightScale_pos a := by
    have hlambda := primeProportion_pos (shape.base_ge_two star) hp hpdvd
    have hrho := testRho_pos hs hlambda
    have halpha := (testAlpha_bounds hs hlambda
      (primeProportion_bounds (shape.base_ge_two star) p).2).1
    have hdegree : (0 : ℝ) < shape.degree := by exact_mod_cast (show 0 < shape.degree by omega)
    unfold bottomExponent
    split_ifs <;> positivity
  windowLength := length
  windowLength_large := hlength
  testPower := min (polynomialTestPower shape star p) cap
  testPower_pos := lt_min (polynomialTestPower_pos shape star hs hindep hp hpdvd) hcap
  testPower_le := (min_le_left _ _).trans
    ((polynomialTestPower_bounds shape star p).2.1.trans (by norm_num))
  reference := polynomialReference shape star position
  reference_last_group := by
    dsimp only [polynomialReference]
    rcases shape.groups_one_or_two with h | h <;> omega
  retained := {polynomialReference shape star position}
  reference_mem := Finset.mem_singleton_self _
  retained_group_base := by
    intro label h
    have heq := Finset.mem_singleton.mp h
    subst label
    exact ⟨rfl, rfl⟩
  massBound := 2
  massBound_pos := by norm_num
  badBound := 1
  badBound_pos := by norm_num
  offsetBound := 1
  offsetBound_pos := by norm_num

/-! ## The model polynomials -/

/-- Paper: the model `P(m(n+z)) + b` as a real polynomial in `z`. -/
def dilF1ModelPoly (P : Polynomial ℚ) (m : ℕ) (b : ℤ) (n : ℝ) : Polynomial ℝ :=
  (dilShiftPoly P m b).comp (X + C n)

theorem dilF1ModelPoly_eval (P : Polynomial ℚ) (m : ℕ) (b : ℤ) (n w : ℝ) :
    (dilF1ModelPoly P m b n).eval w = (dilShiftPoly P m b).eval (w + n) := by
  simp only [dilF1ModelPoly, eval_comp, eval_add, eval_X, eval_C]

/-- The dilated polynomial `P(mX)` before the constant. -/
theorem dilF1_dilated_degree (P : Polynomial ℚ) {m : ℕ} (hm : 0 < m) :
    ((P.map (Rat.castHom ℝ)).comp (C (m : ℝ) * X)).natDegree = P.natDegree ∧
      ((P.map (Rat.castHom ℝ)).comp (C (m : ℝ) * X)).leadingCoeff =
        (P.leadingCoeff : ℝ) * (m : ℝ) ^ P.natDegree := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlin : (C (m : ℝ) * X).natDegree = 1 := natDegree_C_mul_X _ hmR
  refine ⟨?_, ?_⟩
  · rw [natDegree_comp, hlin, mul_one, natDegree_map]
  · rw [leadingCoeff_comp (by rw [hlin]; norm_num), leadingCoeff_map, natDegree_map,
      leadingCoeff_C_mul_X]
    rfl

theorem dilF1_shift_degree (P : Polynomial ℚ) (hs : 1 ≤ P.natDegree) {m : ℕ} (hm : 0 < m)
    (b : ℤ) :
    (dilShiftPoly P m b).natDegree = P.natDegree ∧
      (dilShiftPoly P m b).leadingCoeff = (P.leadingCoeff : ℝ) * (m : ℝ) ^ P.natDegree := by
  obtain ⟨hd, hl⟩ := dilF1_dilated_degree P hm
  have hdeg : (dilShiftPoly P m b).natDegree = P.natDegree := by
    unfold dilShiftPoly
    rw [natDegree_add_C, hd]
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg]
  unfold dilShiftPoly
  rw [coeff_add, coeff_C, ite_eq_right (by omega), add_zero]
  have h := hl
  rw [leadingCoeff, hd] at h
  exact h

theorem dilF1ModelPoly_degree (P : Polynomial ℚ) (hs : 1 ≤ P.natDegree) {m : ℕ} (hm : 0 < m)
    (b : ℤ) (n : ℝ) :
    (dilF1ModelPoly P m b n).natDegree = P.natDegree ∧
      (dilF1ModelPoly P m b n).leadingCoeff = (P.leadingCoeff : ℝ) * (m : ℝ) ^ P.natDegree := by
  obtain ⟨hd, hl⟩ := dilF1_shift_degree P hs hm b
  have hlin : (X + C n : Polynomial ℝ).natDegree = 1 := natDegree_X_add_C n
  refine ⟨?_, ?_⟩
  · unfold dilF1ModelPoly
    rw [natDegree_comp, hlin, mul_one, hd]
  · unfold dilF1ModelPoly
    rw [leadingCoeff_comp (by rw [hlin]; norm_num), leadingCoeff_X_add_C, one_pow, mul_one, hl]

/-- Paper: `F1`, the polynomial datum at the origin `n` with step `d` and return modulus
`R_0`: the models `P(m_g(n+z)) + b_a`, leading coefficients `A m_g^s`, the twist `θ(n+z)`. -/
def dilF1Datum (shape : LocalShape) (P : Polynomial ℚ) (hdeg : shape.degree = P.natDegree)
    (hs : 1 ≤ P.natDegree) (mult : Fin shape.groups → ℕ) (hmult : ∀ g, 0 < mult g)
    (shift : Fin shape.baseCount → ℤ) (n : ℝ) (step : ℕ) (hstep : 1 ≤ step) (R : ℕ)
    (hR : 1 ≤ R) (θ : ℝ) (htwist : 1 ≤ shape.twistDegree) : LocalDatum shape where
  polynomial label := dilF1ModelPoly P (mult label.1) (shift label.2.1) n
  exactDegree label := by rw [(dilF1ModelPoly_degree P hs (hmult _) _ _).1, hdeg]
  leading g := (P.leadingCoeff : ℝ) * (mult g : ℝ) ^ P.natDegree
  leading_eq label := (dilF1ModelPoly_degree P hs (hmult _) _ _).2
  step := step
  step_pos := hstep
  returnModulus := R
  returnModulus_pos := hR
  twist := C (θ * n) + C θ * X
  twistDegree_le := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) ?_)
    exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans htwist

/-! ## Test (ii): the exact expansion -/

/-- The real values of `P` at integers through the integer polynomial `F = B P`. -/
theorem dilF1_eval_int {P : Polynomial ℚ} {B : ℕ} (hB : 0 < B) {F : Polynomial ℤ}
    (hF : F.map (Int.castRingHom ℚ) = C (B : ℚ) * P) (y : ℤ) :
    (P.map (Rat.castHom ℝ)).eval (y : ℝ) = ((F.eval y : ℤ) : ℝ) / (B : ℝ) := by
  have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have h1 : (P.map (Rat.castHom ℝ)).eval (y : ℝ) = ((P.eval (y : ℚ) : ℚ) : ℝ) := by
    rw [eval_intCast_map]; rfl
  have h2 : ((F.eval y : ℤ) : ℚ) = (B : ℚ) * P.eval (y : ℚ) := by
    have := eval_intCast_map (Int.castRingHom ℚ) F y
    rw [hF, eval_mul, eval_C] at this
    exact this.symm
  have h3 : ((F.eval y : ℤ) : ℝ) = (B : ℝ) * ((P.eval (y : ℚ) : ℚ) : ℝ) := by
    have := congrArg (fun r : ℚ => (r : ℝ)) h2
    push_cast at this
    exact this
  rw [h1, h3]
  field_simp

/-- The value of the dilated shifted polynomial at an integer. -/
theorem dilF1_shift_eval_int {P : Polynomial ℚ} {B : ℕ} (hB : 0 < B) {F : Polynomial ℤ}
    (hF : F.map (Int.castRingHom ℚ) = C (B : ℚ) * P) (m : ℕ) (b y : ℤ) :
    (dilShiftPoly P m b).eval (y : ℝ) =
      ((F.eval ((m : ℤ) * y) : ℤ) : ℝ) / (B : ℝ) + (b : ℝ) := by
  unfold dilShiftPoly
  simp only [eval_add, eval_comp, eval_mul, eval_C, eval_X]
  have : (m : ℝ) * (y : ℝ) = (((m : ℤ) * y : ℤ) : ℝ) := by push_cast; ring
  rw [this, dilF1_eval_int hB hF]

/-- Paper: `integer-fixed.tex`, test (ii) for `F1`: "The exact expansion at `z ≡ x mod R_0`
has slope `D'u_0F_i'(x)` modulo `M_0` since `R_0 ∣ D'` and `M_0 ∣ (D')^2`. The residual is
zero for all real arguments, and the congruence holds on all integer arguments." Step
`d = B D u`, slope `D u m F'(m(n+x))`. -/
theorem dilF1_expansion {P : Polynomial ℚ} {B : ℕ} (hB : 0 < B) {F : Polynomial ℤ}
    (hF : F.map (Int.castRingHom ℚ) = C (B : ℚ) * P) (m : ℕ) (b n z x t D R M u : ℤ)
    (hzx : R ∣ z - x) (hMD : M ∣ D ^ 2) (hDR : D * R = M) :
    ∃ multiple : ℤ,
      (dilShiftPoly P m b).eval ((n + z + ((B : ℤ) * D * u) * t : ℤ) : ℝ) =
        (dilShiftPoly P m b).eval ((n + z : ℤ) : ℝ) +
          ((D * u * ((m : ℤ) * (derivative F).eval ((m : ℤ) * (n + x))) : ℤ) : ℝ) * (t : ℝ) +
          (multiple : ℝ) * (M : ℝ) := by
  have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  set y : ℤ := (m : ℤ) * (n + z) with hy
  set y₀ : ℤ := (m : ℤ) * (n + x) with hy₀
  set hh : ℤ := (m : ℤ) * ((B : ℤ) * D * u * t) with hhh
  obtain ⟨κ, hκ⟩ := binomExpansion F y hh
  obtain ⟨σ, hσ⟩ := evalSubFactor (derivative F) y y₀
  obtain ⟨j, hj⟩ := hzx
  obtain ⟨e, he⟩ := hMD
  have hyy : y - y₀ = (m : ℤ) * (R * j) := by rw [hy, hy₀, ← hj]; ring
  set multiple : ℤ := σ * (m : ℤ) ^ 2 * j * u * t + κ * (m : ℤ) ^ 2 * (B : ℤ) * e * u ^ 2 * t ^ 2
  have hint : F.eval ((m : ℤ) * (n + z + (B : ℤ) * D * u * t)) =
      F.eval y + (B : ℤ) * (D * u * ((m : ℤ) * (derivative F).eval y₀) * t + multiple * M) := by
    have hsum : (m : ℤ) * (n + z + (B : ℤ) * D * u * t) = y + hh := by rw [hy, hhh]; ring
    rw [hsum, hκ]
    have hd : (derivative F).eval y = (derivative F).eval y₀ + σ * (y - y₀) := by
      linarith [hσ]
    rw [hd, hyy, hhh]
    simp only [multiple]
    rw [← hDR] at *
    linear_combination (κ * (m : ℤ) ^ 2 * (B : ℤ) ^ 2 * u ^ 2 * t ^ 2) * he
  refine ⟨multiple, ?_⟩
  rw [dilF1_shift_eval_int hB hF, dilF1_shift_eval_int hB hF]
  have hcast := congrArg (fun w : ℤ => (w : ℝ)) hint
  have hmz : (m : ℤ) * (n + z) = y := rfl
  rw [hmz]
  rw [show (m : ℤ) * (n + z + (B : ℤ) * D * u * t) = (m : ℤ) * (n + z + (B : ℤ) * D * u * t)
    from rfl] at hcast
  have hlhs : ((F.eval ((m : ℤ) * (n + z + (B : ℤ) * D * u * t)) : ℤ) : ℝ) / (B : ℝ) =
      ((F.eval y : ℤ) : ℝ) / (B : ℝ) +
        ((D * u * ((m : ℤ) * (derivative F).eval y₀) * t + multiple * M : ℤ) : ℝ) := by
    rw [hcast]
    push_cast
    field_simp
  rw [hlhs]
  push_cast
  ring

/-! ## Test (i): the root tests -/

/-- Paper: `integer-fixed.tex`, test (i) for `F1`: "Absorb the fixed powers into the
integers `k,l`, now of size at most `N^{2υ}`". For a datum with leading coefficients
`A m_g^s` (multipliers bounded by `C`) and return modulus `R_0`, all literal root tests hold,
eventually in `N`, by `TestGeometry.eventual_typeI_upper_tests` with frequencies `k m_g^s`,
`l m_2^s`. -/
theorem dilF1_eventually_roots {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {A epsilon : ℝ} (hA : 0 < A) (hepsilon : 0 < epsilon) (heps : epsilon ≤ 1 / 1000)
    (hnu : fixed.testPower ≤ testNu shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p)
      (baseSeparation shape.base fixed.reference.2.1) / 2)
    (mult : Fin shape.groups → ℕ) (hmult0 : ∀ g, 0 < mult g) (Cm : ℕ)
    (hmult : ∀ g, mult g ≤ Cm) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N),
      (∀ a, grid.lowerHeight a = ceilingHeight (localBaseRadix fixed epsilon N a) N
        (bottomExponent fixed.reference.2.1 shape.degree
          (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
          (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
          (1 / 10) a)) →
      grid.targetModulus = selectedTargetModulus (shape.base fixed.reference.2.1)
        (actualRadixExponents shape.base fixed.reference.2.1 N epsilon fixed.reference.2.1) N
        (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) (1 / 10) →
      ∀ (datum : LocalDatum shape),
      (∀ g, datum.leading g = A * (mult g : ℝ) ^ shape.degree) →
      datum.returnModulus = p ^ primeScaleHeight p N
        (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) →
      A ≤ N ^ (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p) /
        1000) →
      LocalRootTests grid datum := by
  set ν := testNu shape.degree (primeProportion (shape.base fixed.reference.2.1) p)
    (baseSeparation shape.base fixed.reference.2.1) with hνdef
  have hlambda := primeProportion_pos (shape.base_ge_two _) hp hpdvd
  have hsep := baseSeparation_pos shape.base shape.base_ge_two fixed.reference.2.1 hindep
  have hν : 0 < ν := (testNu_bounds hs hlambda hsep).1
  have hCm : ∀ᶠ N : ℝ in atTop, ((Cm : ℝ) ^ shape.degree) ≤ N ^ (ν / 2) :=
    (tendsto_rpow_atTop (by positivity)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon,
    eventual_typeI_upper_tests shape.base shape.base_ge_two fixed.reference.2.1 hindep hs hp hpdvd
      hA, hCm]
    with N hN hgrid htests hCmN
  intro grid hlower htarget datum hleading hreturn hhigh
  rw [LocalRootTests, ite_eq_right (by omega : shape.degree ≠ 1)]
  intro group a height hheight hupper k l hk hl hlfreq
  have hN0 : 0 < N := by linarith
  have hfreq : Real.rpow N fixed.testPower ≤ N ^ (ν / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN.le hnu
  have hlzero : l ≠ 0 := by
    intro hz
    simp only [hz, Int.cast_zero, abs_zero] at hl
    norm_num at hl
  have hpow : ∀ g, ((mult g : ℝ) ^ shape.degree) ≤ N ^ (ν / 2) := by
    intro g
    refine le_trans ?_ hCmN
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmult g) _
  have hNν : N ^ (ν / 2) * N ^ (ν / 2) = N ^ ν := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hfreqmul : ∀ (g : Fin shape.groups) (k : ℤ), |(k : ℝ)| ≤ Real.rpow N fixed.testPower →
      |((k * (mult g : ℤ) ^ shape.degree : ℤ) : ℝ)| ≤ N ^ ν := by
    intro g k hk
    push_cast
    rw [abs_mul, abs_pow, Nat.abs_cast]
    calc |(k : ℝ)| * (mult g : ℝ) ^ shape.degree ≤ N ^ (ν / 2) * N ^ (ν / 2) :=
          mul_le_mul (hk.trans hfreq) (hpow g) (by positivity) (by positivity)
      _ = N ^ ν := hNν
  have hv : l * (mult fixed.reference.1 : ℤ) ^ shape.degree ≠ 0 :=
    mul_ne_zero hlzero (pow_ne_zero _ (by exact_mod_cast (hmult0 _).ne'))
  have h := htests (actualRadixExponents shape.base fixed.reference.2.1 N epsilon) epsilon
    (fun a => (hgrid a).2.2.2) heps (fun a => (hgrid a).2.1)
    a height A (k * (mult group : ℤ) ^ shape.degree)
    (l * (mult fixed.reference.1 : ℤ) ^ shape.degree)
    (by simpa only [hlower a, polynomialGrid_radix] using hheight.le)
    le_rfl hhigh hv (hfreqmul group k hk) (hfreqmul _ l hlfreq)
  convert h using 1
  congr 1
  simp only [localRootExpression, hreturn, hleading, htarget, polynomialGrid_radix,
    Nat.cast_pow]
  push_cast
  ring

/-! ## Sizes -/

/-- `|P(y)| ≤ (Σ |c_i|) y^s` for `y ≥ 1`. -/
theorem dilF1_poly_abs_le (P : Polynomial ℝ) {y : ℝ} (hy : 1 ≤ y) :
    |P.eval y| ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * y ^ P.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < y)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_right₀ hy (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Paper: "The sum over `O(Q^{30})` tests including the exceptional `x` is `O(Q^{-1})`": the
final numerical inequality of test (iii) for `F1`. The exceptional outer samples contribute
`Scard s (1/W + 1/Z)` (`W = ℓ^w` the root-count precision), the `u_0` average
`Scard (12 Q^{-40} + 6 BV/R_0)`. -/
theorem dilF1_numeric {ε ρ C₁ ℓ N Q R Z W BV Scard : ℝ} {s : ℕ} (hs : 1 ≤ s) (hρ : 0 < ρ)
    (hε : 31 * ε ≤ ρ / (8 * s)) (hε1 : 31 * ε ≤ 1) (hC₁ : 0 ≤ C₁) (hℓ : 0 < ℓ)
    (hN1 : 1 ≤ N) (hQlo : N ^ (ε / 2) ≤ Q) (hQhi : Q ≤ N ^ ε) (hQ1 : 1 ≤ Q)
    (hS : Scard ≤ C₁ * Q ^ 30)
    (hW : N ^ (ρ / (4 * s)) / ℓ ≤ W) (hZ : N ^ 2 / 2 ≤ Z) (hBV0 : 0 ≤ BV)
    (hBV : BV ≤ N ^ (ρ / 2)) (hR : N ^ ρ / ℓ ≤ R)
    (e1 : 4 * C₁ * s * ℓ ≤ N ^ (ρ / (8 * s))) (e2 : 8 * C₁ * s ≤ N)
    (e3 : 48 * C₁ ≤ N ^ (9 * ε / 2)) (e4 : 24 * C₁ * ℓ ≤ N ^ (ρ / 4)) :
    Scard * (s * (1 / W + 1 / Z)) + Scard * (12 * (Q ^ 40)⁻¹ + 6 * BV / R) ≤ 1 / Q := by
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < Q := by linarith
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hQ31 : ∀ e : ℝ, 31 * ε ≤ e → Q ^ 31 ≤ N ^ e := by
    intro e he
    calc Q ^ 31 ≤ (N ^ ε) ^ 31 := pow_le_pow_left₀ hQ0.le hQhi 31
      _ = N ^ (31 * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
      _ ≤ N ^ e := Real.rpow_le_rpow_of_exponent_le hN1 he
  have hWpos : 0 < N ^ (ρ / (4 * s)) / ℓ := by positivity
  have hW0 : 0 < W := hWpos.trans_le hW
  have hZpos : 0 < N ^ 2 / 2 := by positivity
  have hZ0 : 0 < Z := hZpos.trans_le hZ
  have hRpos : 0 < N ^ ρ / ℓ := by positivity
  have hR0 : 0 < R := hRpos.trans_le hR
  have hSQ : Scard * Q ≤ C₁ * Q ^ 31 := by
    calc Scard * Q ≤ C₁ * Q ^ 30 * Q := mul_le_mul_of_nonneg_right hS hQ0.le
      _ = C₁ * Q ^ 31 := by ring
  -- (c) the precision of the root count
  have hc : Scard * s * (1 / W) * Q ≤ 1 / 4 := by
    have h1 : 1 / W ≤ ℓ * N ^ (-(ρ / (4 * s))) := by
      rw [Real.rpow_neg hN0.le, one_div, ← div_eq_mul_inv, ← inv_div]
      exact inv_anti₀ hWpos hW
    have hsplit : N ^ (-(ρ / (4 * s))) = N ^ (-(ρ / (8 * s))) * N ^ (-(ρ / (8 * s))) := by
      rw [← Real.rpow_add hN0]; congr 1; field_simp; ring
    have hQ' := hQ31 (ρ / (8 * s)) hε
    have hinv : N ^ (ρ / (8 * s)) * N ^ (-(ρ / (8 * s))) = 1 := by
      rw [← Real.rpow_add hN0]; simp
    calc Scard * s * (1 / W) * Q = (Scard * Q) * s * (1 / W) := by ring
      _ ≤ (C₁ * Q ^ 31) * s * (ℓ * N ^ (-(ρ / (4 * s)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hSQ (by positivity)) h1 (by positivity)
            (by positivity)
      _ = (4 * C₁ * s * ℓ) * N ^ (-(ρ / (8 * s))) * (Q ^ 31 * N ^ (-(ρ / (8 * s)))) / 4 := by
          rw [hsplit]; ring
      _ ≤ N ^ (ρ / (8 * s)) * N ^ (-(ρ / (8 * s))) *
            (N ^ (ρ / (8 * s)) * N ^ (-(ρ / (8 * s)))) / 4 := by
          gcongr
      _ = 1 / 4 := by rw [hinv]; ring
  -- (d) the outer length
  have hd : Scard * s * (1 / Z) * Q ≤ 1 / 4 := by
    have h1 : 1 / Z ≤ 2 / N ^ 2 := by
      rw [one_div, show 2 / N ^ 2 = (N ^ 2 / 2)⁻¹ by field_simp]
      exact inv_anti₀ hZpos hZ
    have hQ' := hQ31 1 hε1
    rw [Real.rpow_one] at hQ'
    calc Scard * s * (1 / Z) * Q = (Scard * Q) * s * (1 / Z) := by ring
      _ ≤ (C₁ * Q ^ 31) * s * (2 / N ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hSQ (by positivity)) h1 (by positivity)
            (by positivity)
      _ = (8 * C₁ * s) * Q ^ 31 / (4 * N ^ 2) := by ring
      _ ≤ N * N / (4 * N ^ 2) := by gcongr
      _ = 1 / 4 := by field_simp
  -- (a) the thresholds
  have ha : Scard * (12 * (Q ^ 40)⁻¹) * Q ≤ 1 / 4 := by
    have hQ9 : 48 * C₁ ≤ Q ^ 9 := by
      refine e3.trans ?_
      calc N ^ (9 * ε / 2) = (N ^ (ε / 2)) ^ (9 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
        _ ≤ Q ^ 9 := pow_le_pow_left₀ (by positivity) hQlo 9
    have h1 : Scard * (12 * (Q ^ 40)⁻¹) * Q ≤ C₁ * Q ^ 30 * (12 * (Q ^ 40)⁻¹) * Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS (by positivity)) hQ0.le
    have heq : C₁ * Q ^ 30 * (12 * (Q ^ 40)⁻¹) * Q = (12 * C₁) / Q ^ 9 := by
      field_simp
    rw [heq] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- (b) the denominator
  have hb : Scard * (6 * BV / R) * Q ≤ 1 / 4 := by
    have hRinv : 1 / R ≤ ℓ * N ^ (-ρ) := by
      rw [Real.rpow_neg hN0.le, one_div, ← div_eq_mul_inv, ← inv_div]
      exact inv_anti₀ hRpos hR
    have hQ' := hQ31 (ρ / 4) (hε.trans (div_le_div_of_nonneg_left hρ.le (by norm_num)
      (by linarith)))
    have hexp : N ^ (ρ / 4) * N ^ (ρ / 4) * (N ^ (ρ / 2) * N ^ (-ρ)) = 1 := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      ring_nf; simp
    calc Scard * (6 * BV / R) * Q = (Scard * Q) * 6 * BV * (1 / R) := by ring
      _ ≤ (C₁ * Q ^ 31) * 6 * N ^ (ρ / 2) * (ℓ * N ^ (-ρ)) := by
          gcongr
      _ = (24 * C₁ * ℓ) * Q ^ 31 * (N ^ (ρ / 2) * N ^ (-ρ)) / 4 := by ring
      _ ≤ N ^ (ρ / 4) * N ^ (ρ / 4) * (N ^ (ρ / 2) * N ^ (-ρ)) / 4 := by gcongr
      _ = 1 / 4 := by rw [hexp]
  have hsum : (Scard * (s * (1 / W + 1 / Z)) + Scard * (12 * (Q ^ 40)⁻¹ + 6 * BV / R)) * Q ≤ 1 := by
    have : (Scard * (s * (1 / W + 1 / Z)) + Scard * (12 * (Q ^ 40)⁻¹ + 6 * BV / R)) * Q =
        Scard * s * (1 / W) * Q + Scard * s * (1 / Z) * Q + Scard * (12 * (Q ^ 40)⁻¹) * Q +
          Scard * (6 * BV / R) * Q := by ring
    rw [this]
    linarith
  rw [le_div_iff₀ hQ0]
  linarith

/-- Paper: "Thus the highest nonzero coefficient has `ℓ_0`-part at most
`O_{P,p,p'}(Δ_*Q^{40+8/λ}) ≤ N^{ρ/5}`" together with the level `⌊(ρ/2)log_{ℓ_0}N⌋` of the root
count: the threshold `Cf Bμ ℓ^{(w-1)(s-1)} < ℓ^{v_0}` with `Bμ = 2 p^s Q^{40+8q} Q^c`. -/
theorem dilF1_threshold_numeric {ε ρ α ℓ N Q Yc Cf Pw W V0 : ℝ} {s q : ℕ}
    (hα : α ≤ ρ / 8) (hεq : ε * (41 + 8 * q) ≤ ρ / 16)
    (hℓ : 1 ≤ ℓ) (hN1 : 1 ≤ N) (hQ1 : 1 ≤ Q) (hQhi : Q ≤ N ^ ε) (hYc : Yc ≤ Q * N ^ α)
    (hCf : 0 ≤ Cf) (hPw : 0 ≤ Pw) (hW0 : 0 ≤ W)
    (hW : W ^ (s - 1) ≤ N ^ (ρ / 4)) (hV0 : N ^ (ρ / 2) / ℓ ≤ V0)
    (e5 : 2 * Cf * Pw * ℓ < N ^ (ρ / 16)) :
    Cf * (2 * Pw * Q ^ (40 + 8 * q) * Yc) * W ^ (s - 1) < V0 := by
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < Q := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hQpow : Q ^ (41 + 8 * q) ≤ N ^ (ρ / 16) := by
    calc Q ^ (41 + 8 * q) ≤ (N ^ ε) ^ (41 + 8 * q) := pow_le_pow_left₀ hQ0.le hQhi _
      _ = N ^ (ε * (41 + 8 * q)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
      _ ≤ N ^ (ρ / 16) := Real.rpow_le_rpow_of_exponent_le hN1 hεq
  have h1 : Cf * (2 * Pw * Q ^ (40 + 8 * q) * Yc) * W ^ (s - 1) ≤
      (2 * Cf * Pw) * Q ^ (41 + 8 * q) * N ^ α * N ^ (ρ / 4) := by
    have hYc' : Q ^ (40 + 8 * q) * Yc ≤ Q ^ (41 + 8 * q) * N ^ α := by
      calc Q ^ (40 + 8 * q) * Yc ≤ Q ^ (40 + 8 * q) * (Q * N ^ α) :=
            mul_le_mul_of_nonneg_left hYc (by positivity)
        _ = Q ^ (41 + 8 * q) * N ^ α := by
            rw [show 41 + 8 * q = (40 + 8 * q) + 1 by ring, pow_succ]; ring
    calc Cf * (2 * Pw * Q ^ (40 + 8 * q) * Yc) * W ^ (s - 1)
        = (2 * Cf * Pw) * (Q ^ (40 + 8 * q) * Yc) * W ^ (s - 1) := by ring
      _ ≤ (2 * Cf * Pw) * (Q ^ (41 + 8 * q) * N ^ α) * N ^ (ρ / 4) := by
          gcongr
      _ = (2 * Cf * Pw) * Q ^ (41 + 8 * q) * N ^ α * N ^ (ρ / 4) := by ring
  have h2 : (2 * Cf * Pw) * Q ^ (41 + 8 * q) * N ^ α * N ^ (ρ / 4) ≤
      (2 * Cf * Pw) * (N ^ (ρ / 16) * N ^ (3 * ρ / 8)) := by
    have hNα : N ^ α * N ^ (ρ / 4) ≤ N ^ (3 * ρ / 8) := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc (2 * Cf * Pw) * Q ^ (41 + 8 * q) * N ^ α * N ^ (ρ / 4)
        = (2 * Cf * Pw) * (Q ^ (41 + 8 * q) * (N ^ α * N ^ (ρ / 4))) := by ring
      _ ≤ (2 * Cf * Pw) * (N ^ (ρ / 16) * N ^ (3 * ρ / 8)) := by gcongr
  have h3 : (2 * Cf * Pw) * (N ^ (ρ / 16) * N ^ (3 * ρ / 8)) < N ^ (ρ / 2) / ℓ := by
    rw [lt_div_iff₀ hℓ0]
    have hsplit : N ^ (ρ / 2) = N ^ (ρ / 16) * (N ^ (ρ / 16) * N ^ (3 * ρ / 8)) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
    rw [hsplit]
    have hpos : 0 < N ^ (ρ / 16) * N ^ (3 * ρ / 8) := by positivity
    have := mul_lt_mul_of_pos_right e5 hpos
    linarith
  exact (h1.trans h2).trans_lt (h3.trans_le hV0)

end GelfondSarnak.AutomaticOrbits
