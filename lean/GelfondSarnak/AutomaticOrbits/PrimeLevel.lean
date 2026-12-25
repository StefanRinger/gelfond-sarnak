import GelfondSarnak.AutomaticOrbits.PrimeGRH
import GelfondSarnak.Automata.PeriodicStructuredApproximation
import GelfondSarnak.Automata.ResetPowerSaving
import GelfondSarnak.Automata.LowResetWords
import GelfondSarnak.Automata.ResetWord

/-!
# The level estimate `PrimeShiftLevelStatement` from `b:z1-comparison`

Paper, proof of Theorem `thm:automatic-prime` (Appendix `integer-automata.tex`),
coordinate case. For a LSD automaton `A` in normal form, `y = P(n) + b`, `0 ≤ b ≤ X^{B₀}`:

1. Proposition `b:z1-comparison` with one base, the weight `Λ`, the trivial progression and the
   zero phase replaces `A(y)` by the structured output `V_A(y)` at cost `O(X^{1−η₀})`.
2. Equation (P) (`Automata.ResetFrame.structuredNatural_eq_periodic_of_good`): outside the low
   reset failure at level `l`, `V_A(y)` is the progression mean of `A` on the class of `y` modulo
   `D q^l`; the bad set has density `O(q^{−δl})` along `n ↦ P(n) + b` (`b:z1-pull`,
   `Automata.rational_polynomial_shifted_pullback`).
3. The resulting periodic sequence of `n` (period `d D q^l`) is summed against `Λ` by residue
   classes with Lemma `a:grh-progression` (`PrimeLevel.periodic_mangoldt_sum_bound`).

With `q^l ≍ X^{γ/2}` the three errors are power savings; at two scales `X ≤ X' ≤ X²` the same `l`
and the same main constant are used, so the normalized sums differ by `O(X^{−η})`.

Main results:
* `primeShiftLevel_normalized`: the estimate for output rows of modulus at most one.
* `primeShiftLevel_of (hC : ZOneComparisonStatement) : PrimeShiftLevelStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

namespace PrimeLevel

/-! ### Elementary real estimates -/

theorem floor_div_mem {Y : ℝ} (hY : 1 ≤ Y) :
    1 - 1 / Y ≤ (⌊Y⌋₊ : ℝ) / Y ∧ (⌊Y⌋₊ : ℝ) / Y ≤ 1 := by
  have hY0 : 0 < Y := by linarith
  have h1 := Nat.floor_le hY0.le
  have h2 := Nat.lt_floor_add_one Y
  constructor
  · rw [one_sub_div hY0.ne', div_le_div_iff_of_pos_right hY0]
    linarith
  · rw [div_le_one hY0]
    exact h1

theorem floor_div_sub_le {X X' : ℝ} (hX : 1 ≤ X) (hXX' : X ≤ X') :
    |(⌊X⌋₊ : ℝ) / X - (⌊X'⌋₊ : ℝ) / X'| ≤ 1 / X := by
  obtain ⟨a1, a2⟩ := floor_div_mem hX
  obtain ⟨b1, b2⟩ := floor_div_mem (hX.trans hXX')
  have : 1 / X' ≤ 1 / X := one_div_le_one_div_of_le (by linarith) hXX'
  rw [abs_le]
  constructor <;> linarith

theorem log_mul_rpow_le {X η a : ℝ} (hX : 1 ≤ X) (hη : 0 < η) (ha : 2 * η ≤ a) :
    Real.log X * X ^ (-a) ≤ η⁻¹ * X ^ (-η) := by
  have hX0 : 0 < X := by linarith
  have hlog := Real.log_le_rpow_div hX0.le hη
  calc Real.log X * X ^ (-a) ≤ X ^ η / η * X ^ (-a) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = η⁻¹ * X ^ (η + -a) := by rw [Real.rpow_add hX0]; ring
    _ ≤ η⁻¹ * X ^ (-η) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
          (by positivity)

/-- The exponent of the level estimate. -/
def levelExponent (η₁ γ s : ℝ) : ℝ := min η₁ (min (γ / 4) (γ * s / 4))

theorem levelExponent_pos {η₁ γ s : ℝ} (hη₁ : 0 < η₁) (hγ : 0 < γ) (hs : 0 < s) :
    0 < levelExponent η₁ γ s := by
  unfold levelExponent
  exact lt_min hη₁ (lt_min (by positivity) (by positivity))

/-- The three error terms at one scale `Y ∈ [X, X²]`, with `Q = q^l`, `E Q ≤ X^{γ/2}` and
`Q ≥ X^{γ/2}/(2Eq)`, are bounded by one power `X^{−η}`. -/
theorem scale_error_le {q E γ s c C₁ CG η₁ X Y Q : ℝ}
    (hq : 1 ≤ q) (hE : 1 ≤ E) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hs : 0 < s) (hc : 0 ≤ c)
    (hC₁ : 0 ≤ C₁) (hCG : 0 ≤ CG) (hη₁ : 0 < η₁)
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hYX : Y ≤ X ^ 2)
    (hQ1 : E * Q ≤ X ^ (γ / 2)) (hQ2 : X ^ (γ / 2) / (2 * E * q) ≤ Q) :
    C₁ * Y ^ (-η₁) + 2 * Real.log Y * (c * Q ^ (-s) + 2 * Q / Y) + E * Q * CG * Y ^ (-γ) ≤
      (C₁ + 4 * c * (2 * E * q) ^ s * (levelExponent η₁ γ s)⁻¹ +
        8 * (levelExponent η₁ γ s)⁻¹ + CG) * X ^ (-(levelExponent η₁ γ s)) := by
  set η := levelExponent η₁ γ s with hηdef
  have hη : 0 < η := levelExponent_pos hη₁ hγ hs
  have hηη₁ : η ≤ η₁ := min_le_left _ _
  have hηγ : η ≤ γ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηs : η ≤ γ * s / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hXg : 0 < X ^ (γ / 2) := Real.rpow_pos_of_pos hX0 _
  have hEq : 0 < 2 * E * q := by positivity
  have hQ0 : 0 < Q := lt_of_lt_of_le (div_pos hXg hEq) hQ2
  have hXη : 0 ≤ X ^ (-η) := by positivity
  -- (a) the comparison error
  have ha : C₁ * Y ^ (-η₁) ≤ C₁ * X ^ (-η) := by
    apply mul_le_mul_of_nonneg_left _ hC₁
    calc Y ^ (-η₁) ≤ X ^ (-η₁) := Real.rpow_le_rpow_of_nonpos hX0 hXY (by linarith)
      _ ≤ X ^ (-η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  -- (b) the logarithm
  have hlogY : Real.log Y ≤ 2 * Real.log X := by
    calc Real.log Y ≤ Real.log (X ^ 2) := Real.log_le_log hY0 hYX
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg (hX.trans hXY)
  -- (c) the reset saving
  have hc1 : Q ^ (-s) ≤ (2 * E * q) ^ s * X ^ (-(γ * s / 2)) := by
    calc Q ^ (-s) ≤ (X ^ (γ / 2) / (2 * E * q)) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hXg hEq) hQ2 (by linarith)
      _ = (2 * E * q) ^ s * X ^ (-(γ * s / 2)) := by
          rw [Real.div_rpow hXg.le hEq.le, ← Real.rpow_mul hX0.le, Real.rpow_neg hEq.le,
            div_inv_eq_mul]
          ring_nf
  -- (d) the trivial part of the bad count
  have hd1 : Q / Y ≤ X ^ (-(1 / 2 : ℝ)) := by
    have hQX : Q ≤ X ^ (γ / 2) := by nlinarith
    calc Q / Y ≤ X ^ (γ / 2) / X := div_le_div₀ hXg.le hQX hX0 hXY
      _ = X ^ (γ / 2 - 1) := by rw [Real.rpow_sub hX0, Real.rpow_one]
      _ ≤ X ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  -- (e) the GRH error
  have he : E * Q * CG * Y ^ (-γ) ≤ CG * X ^ (-η) := by
    have hYg : Y ^ (-γ) ≤ X ^ (-γ) := Real.rpow_le_rpow_of_nonpos hX0 hXY (by linarith)
    calc E * Q * CG * Y ^ (-γ) ≤ X ^ (γ / 2) * CG * X ^ (-γ) := by
          have h0 : 0 ≤ Y ^ (-γ) := by positivity
          have := mul_le_mul hQ1 hYg h0 hXg.le
          nlinarith
      _ = CG * X ^ (-(γ / 2)) := by
          rw [mul_comm (X ^ (γ / 2)) CG, mul_assoc, ← Real.rpow_add hX0]
          ring_nf
      _ ≤ CG * X ^ (-η) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hCG
  -- the logarithmic terms
  have hl1 := log_mul_rpow_le hX hη (show 2 * η ≤ γ * s / 2 by linarith)
  have hl2 := log_mul_rpow_le hX hη (show 2 * η ≤ 1 / 2 by linarith)
  have hcE : 0 ≤ c * (2 * E * q) ^ s := by positivity
  have hb : 2 * Real.log Y * (c * Q ^ (-s) + 2 * Q / Y) ≤
      (4 * c * (2 * E * q) ^ s * η⁻¹ + 8 * η⁻¹) * X ^ (-η) := by
    have hinner : c * Q ^ (-s) + 2 * Q / Y ≤
        c * ((2 * E * q) ^ s * X ^ (-(γ * s / 2))) + 2 * X ^ (-(1 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hc1 hc
      have h2 : 2 * Q / Y ≤ 2 * X ^ (-(1 / 2 : ℝ)) := by
        rw [mul_div_assoc]; linarith
      linarith
    have hinner0 : 0 ≤ c * Q ^ (-s) + 2 * Q / Y := by positivity
    calc 2 * Real.log Y * (c * Q ^ (-s) + 2 * Q / Y)
        ≤ 2 * (2 * Real.log X) * (c * ((2 * E * q) ^ s * X ^ (-(γ * s / 2))) +
            2 * X ^ (-(1 / 2 : ℝ))) := by
          apply mul_le_mul (by linarith) hinner hinner0 (by linarith)
      _ = 4 * (c * (2 * E * q) ^ s) * (Real.log X * X ^ (-(γ * s / 2))) +
            8 * (Real.log X * X ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ 4 * (c * (2 * E * q) ^ s) * (η⁻¹ * X ^ (-η)) + 8 * (η⁻¹ * X ^ (-η)) := by
          have := mul_le_mul_of_nonneg_left hl1 (by positivity : (0 : ℝ) ≤ 4 * (c * (2 * E * q) ^ s))
          linarith
      _ = (4 * c * (2 * E * q) ^ s * η⁻¹ + 8 * η⁻¹) * X ^ (-η) := by ring
  nlinarith

/-- Splitting `S/Y − (N/Y) c` along three successive approximations. -/
theorem norm_div_sub_le {Sy Vy Ty ch : ℂ} {Y : ℝ} (hY : 0 < Y) (N : ℕ) {e1 e2 e3 : ℝ}
    (h1 : ‖Sy - Vy‖ ≤ e1) (h2 : ‖Vy - Ty‖ ≤ e2) (h3 : ‖Ty - (N : ℂ) * ch‖ ≤ e3) :
    ‖Sy / (Y : ℂ) - (((N : ℝ) / Y : ℝ) : ℂ) * ch‖ ≤ (e1 + e2 + e3) / Y := by
  have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have heq : Sy / (Y : ℂ) - (((N : ℝ) / Y : ℝ) : ℂ) * ch =
      ((Sy - Vy) + (Vy - Ty) + (Ty - (N : ℂ) * ch)) / (Y : ℂ) := by
    push_cast
    field_simp
    ring
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  apply div_le_div_of_nonneg_right _ hY.le
  calc ‖(Sy - Vy) + (Vy - Ty) + (Ty - (N : ℂ) * ch)‖
      ≤ ‖(Sy - Vy) + (Vy - Ty)‖ + ‖Ty - (N : ℂ) * ch‖ := norm_add_le _ _
    _ ≤ ‖Sy - Vy‖ + ‖Vy - Ty‖ + ‖Ty - (N : ℂ) * ch‖ := by
        linarith [norm_add_le (Sy - Vy) (Vy - Ty)]
    _ ≤ e1 + e2 + e3 := by linarith

/-! ### The low reset failure along polynomial values -/

/-- Paper: `b:z1-pull` with `thm:automatic-prime`. The number of `n ≤ N` for which the low word of
length `l` of `P(n) + b` misses the reset word is `O(N q^{−sl} + q^l)`, uniformly in `b`. -/
theorem lowReset_count_bound {q : ℕ} (hq : 2 ≤ q) {S : Type} [Fintype S] [DecidableEq S]
    {M : Automaton q S} (F : ResetFrame M) (P : Polynomial ℚ) (hP : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) :
    ∃ s c : ℝ, 0 < s ∧ 0 ≤ c ∧ ∀ (L N : ℕ) (b : ℤ),
      (((Finset.Icc 1 N).filter (fun n => lowResetResidue (by omega : 0 < q) F.resetDigits L
          ((intEval P n + b : ℤ) : ZMod (q ^ L)))).card : ℝ) ≤
        c * N * ((q : ℝ) ^ L) ^ (-s) + 2 * (q : ℝ) ^ L := by
  have hint : IntegerValuedOnPositive P := fun n _ => by
    obtain ⟨z, hz⟩ := hP n
    exact ⟨z, hz.symm⟩
  have hr : 0 < F.word.length := List.length_pos_of_ne_nil F.word_nonempty
  set ρ := resetSavingExponent q F.word.length
  have hρ : 0 < ρ := resetSavingExponent_pos hq hr
  obtain ⟨den, hden, sav, cst, hsav, hcst, hbound⟩ :=
    rational_polynomial_shifted_pullback P hint hdeg q hq ρ hρ
  set t : ℝ := Real.exp (((q : ℝ) ^ F.word.length)⁻¹)
  have ht : 0 ≤ t := (Real.exp_pos _).le
  refine ⟨sav, cst * (t + 1), hsav, by positivity, ?_⟩
  intro L N b
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqL : (0 : ℝ) < (q : ℝ) ^ L := pow_pos hqR L
  have hcard : (Nat.card {y : ZMod (q ^ L) // lowResetResidue (by omega : 0 < q)
      F.resetDigits L y} : ℝ) ≤ t * (q : ℝ) ^ ((1 - ρ) * (L : ℝ)) := by
    have h1 := lowResetResidue_fraction_le (by omega : 0 < q) F.resetDigits L
    have h2 := resetProbability_power_bound hq hr L
    rw [div_le_iff₀ hqL] at h1
    have hpow : (q : ℝ) ^ ((1 - ρ) * (L : ℝ)) = ((q : ℝ) ^ L) ^ (-ρ) * (q : ℝ) ^ L := by
      rw [show (1 - ρ) * (L : ℝ) = (L : ℝ) * (-ρ) + (L : ℝ) by ring,
        Real.rpow_add hqR, Real.rpow_mul hqR.le, Real.rpow_natCast]
    rw [hpow]
    calc _ ≤ resetProbability q F.word.length L * (q : ℝ) ^ L := h1
      _ ≤ t * ((q : ℝ) ^ L) ^ (-ρ) * (q : ℝ) ^ L :=
          mul_le_mul_of_nonneg_right h2 hqL.le
      _ = _ := by ring
  have := (hbound L t ht b _ hcard).2.2 N
  simpa [intEval, rationalPolynomialIntegerValue, mul_assoc] using this

/-! ### Step 1: the comparison -/

theorem intEval_nonneg {P : Polynomial ℚ} (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ intEval P n :=
  Int.floor_nonneg.mpr (hPn n hn)

/-- Paper: `b:z1-comparison` (one base, weight `Λ`, trivial progression, zero phase): the
automatic output may be replaced by the structured output `V_A` at cost `O(Y^{1−η})`. -/
theorem comparison_step (hC : ZOneComparisonStatement) {q : ℕ} (hq : 2 ≤ q) {S : Type}
    [Fintype S] [DecidableEq S] (M : Automaton q S) (F : ResetFrame M) (P : Polynomial ℚ)
    (hP : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ o : S → ℂ, (∀ s, ‖o s‖ ≤ 1) →
      (∀ s, o (M.step ⟨0, by omega⟩ s) = o s) →
      ∀ Y : ℝ, 2 ≤ Y → ∀ b : ℕ, (b : ℝ) ≤ Y ^ B₀ →
        ‖primeShiftSum (M.lsdOutput hq o) P b Y -
          ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
            autStructuredMean F hq o ((intEval P n).toNat + b)‖ ≤ C * Y ^ (1 - η) := by
  have hlc : 0 < P.leadingCoeff := cfOrb_leading_pos hdeg hPn
  obtain ⟨η, C, hη, hbound⟩ := hC.1 1 (fun _ => q) (fun _ => hq)
    (by intro i j hij; exact absurd (Subsingleton.elim i j) hij)
    (fun _ => S) (fun _ => M) (fun _ => F) P hP hdeg hlc B₀ hB₀ 0
  refine ⟨η, max C 0, hη, le_max_right _ _, ?_⟩
  intro o ho hzero Y hY b hb
  let cut : ProgressionCut := ⟨1, Y, 0, 1, le_rfl⟩
  have h := hbound Y hY (fun _ => (b : ℤ))
    (fun _ => by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hb)
    (fun _ => o) (fun _ s => ho s) (fun _ s => hzero s) .vonMangoldt cut le_rfl 0 (by simp)
  have hset : (cut.indices ⌊Y⌋₊).filter
      (fun n => ∀ a : Fin 1, 0 ≤ intEval P n + (fun _ => (b : ℤ)) a) = Finset.Icc 1 ⌊Y⌋₊ := by
    unfold ProgressionCut.indices
    rw [Finset.filter_filter]
    apply Finset.filter_true_of_mem
    intro n hn
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hnY : (n : ℝ) ≤ Y :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hn).2).trans (Nat.floor_le (by linarith))
    refine ⟨⟨show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1, hnY, Int.modEq_one⟩, fun _ => ?_⟩
    have := intEval_nonneg hPn hn1
    positivity
  rw [hset] at h
  have heq : primeShiftSum (M.lsdOutput hq o) P b Y -
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
        autStructuredMean F hq o ((intEval P n).toNat + b) =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ((ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ) *
        eR ((0 : Polynomial ℝ).eval (n : ℝ)) *
        (∏ a : Fin 1, M.lsdOutput hq o (intEval P n + (fun _ => (b : ℤ)) a).toNat -
          ∏ a : Fin 1, autStructuredMean F hq o (intEval P n + (fun _ => (b : ℤ)) a).toNat) := by
    rw [primeShiftSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 := (Finset.mem_Icc.1 hn).1
    have h0 := intEval_nonneg hPn hn1
    have htn : (intEval P n + (b : ℤ)).toNat = (intEval P n).toNat + b := by omega
    simp only [Fin.prod_univ_one, htn, Polynomial.eval_zero, ArithmeticWeight.value]
    have he : eR 0 = 1 := by simp [eR]
    rw [he]
    ring
  rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-! ### Step 2: the structured output and the periodic table -/

/-- The output row as a map into its finite range, for Equation (P). -/
def rangeOut {S : Type} (o : S → ℂ) (s : S) : ↥(Set.range o) := ⟨o s, s, rfl⟩

theorem autStructuredMean_eq {q : ℕ} (hq : 2 ≤ q) {S : Type} [Fintype S] [DecidableEq S]
    {M : Automaton q S} (F : ResetFrame M) (o : S → ℂ) (y : ℕ) :
    autStructuredMean F hq o y =
      F.structuredNaturalOutput hq (rangeOut o) (fun a => (a : ℂ)) y := by
  unfold autStructuredMean ResetFrame.structuredNaturalOutput
  rw [ResetFrame.paddedWordLaw_expectation]
  rfl

theorem natCast_toNat_add {P : Polynomial ℚ} {n : ℕ} (h0 : 0 ≤ intEval P n) (b m : ℕ) :
    ((((intEval P n).toNat + b : ℕ)) : ZMod m) = ((intEval P n + b : ℤ) : ZMod m) := by
  have hy : (((intEval P n).toNat + b : ℕ) : ℤ) = intEval P n + b := by push_cast; omega
  rw [← hy, Int.cast_natCast]

/-- Paper: Equation (P) with the bad set. On `[1, N]` the von Mangoldt sums of `V_A(P(n)+b)`
and of the periodic table differ by at most `2 log N` times the number of bad `n`. -/
theorem structured_to_periodic {q : ℕ} (hq : 2 ≤ q) {S : Type} [Fintype S] [DecidableEq S]
    (M : Automaton q S) (F : ResetFrame M) (o : S → ℂ) (ho : ∀ s, ‖o s‖ ≤ 1)
    (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) (L : ℕ)
    (mean : ZMod (F.incrementOrder hq * q ^ L) → ℂ)
    (hmean : ∀ res, Tendsto (progressionMean (M.lsdOutput hq o)
      (F.incrementOrder hq * q ^ L) res) atTop (nhds (mean res)))
    (P : Polynomial ℚ) (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (b N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        autStructuredMean F hq o ((intEval P n).toNat + b) -
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        F.periodicStructuredTable hq L mean
          ((intEval P n + b : ℤ) : ZMod (F.incrementOrder hq * q ^ L))‖ ≤
      2 * (Real.log N * (((Finset.Icc 1 N).filter (fun n => lowResetResidue (by omega : 0 < q)
        F.resetDigits L ((intEval P n + b : ℤ) : ZMod (q ^ L)))).card : ℝ)) := by
  have htest : ∀ a : ↥(Set.range o), ‖(a : ℂ)‖ ≤ 1 := by
    rintro ⟨_, s, rfl⟩
    exact ho s
  have hzero' : ∀ s, rangeOut o (M.step ⟨0, by omega⟩ s) = rangeOut o s := by
    intro s
    exact Subtype.ext (hzero s)
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℂ) *
          autStructuredMean F hq o ((intEval P n).toNat + b) -
        (ArithmeticFunction.vonMangoldt n : ℂ) * F.periodicStructuredTable hq L mean
          ((intEval P n + b : ℤ) : ZMod (F.incrementOrder hq * q ^ L)))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
          autStructuredMean F hq o ((intEval P n).toNat + b) -
        (ArithmeticFunction.vonMangoldt n : ℂ) * F.periodicStructuredTable hq L mean
          ((intEval P n + b : ℤ) : ZMod (F.incrementOrder hq * q ^ L))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (if lowResetResidue (by omega : 0 < q)
          F.resetDigits L ((intEval P n + b : ℤ) : ZMod (q ^ L)) then 2 * Real.log N else 0) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 := (Finset.mem_Icc.1 hn).1
        have h0 := intEval_nonneg hPn hn1
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        split_ifs with hbad
        · have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log N :=
            ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hn1)
                (by exact_mod_cast (Finset.mem_Icc.1 hn).2))
          have hV : ‖autStructuredMean F hq o ((intEval P n).toNat + b)‖ ≤ 1 :=
            F.norm_paddedWordMean_le hq _ o 1 ho _
          have hT := F.norm_periodicStructuredTable_le_one hq (rangeOut o) (fun a => (a : ℂ))
            htest L mean hmean ((intEval P n + b : ℤ) : ZMod (F.incrementOrder hq * q ^ L))
          have hdiff := ((norm_sub_le _ _).trans (add_le_add hV hT)).trans
            (by norm_num : (1 : ℝ) + 1 ≤ 2)
          have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
          calc ArithmeticFunction.vonMangoldt n * ‖_ - _‖ ≤ Real.log N * 2 :=
                mul_le_mul hΛ hdiff (norm_nonneg _) hlogN
            _ = 2 * Real.log N := mul_comm _ _
        · have hgood : ¬ lowResetResidue (by omega : 0 < q) F.resetDigits L
              ((((intEval P n).toNat + b : ℕ)) : ZMod (q ^ L)) := by
            rw [natCast_toNat_add h0]
            exact hbad
          rw [autStructuredMean_eq hq F o, F.structuredNatural_eq_periodic_of_good hq (rangeOut o)
            (fun a => (a : ℂ)) htest hzero' L mean hmean _ hgood,
            ResetFrame.periodicStructuredOutput, natCast_toNat_add h0, sub_self, norm_zero,
            mul_zero]
    _ = 2 * (Real.log N * (((Finset.Icc 1 N).filter (fun n => lowResetResidue (by omega : 0 < q)
        F.resetDigits L ((intEval P n + b : ℤ) : ZMod (q ^ L)))).card : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring

end PrimeLevel

end GelfondSarnak.AutomaticOrbits
