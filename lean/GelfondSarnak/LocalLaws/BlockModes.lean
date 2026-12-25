import GelfondSarnak.PisotNumeration.CTermDyadic
import GelfondSarnak.LocalLaws.BlockStatements
import GelfondSarnak.Arithmetic.PrimeBounds

/-!
# Lemma cllt:blockmodeslemma (= cllt:quadratic-modes)

Paper, Appendix `pisot-laws.tex`: `blockModes_holds : BlockModesStatement`. For
`ω = (a + bφ)/D₀` with `1 ≤ |b| ≤ X^s φ^{-w/2}`, the norm of `D₀ b₀ v ζ ∈ ℤ[φ]` gives
`|lc(P) ω - u/v| ≥ (K₀ |b| v²)^{-1}` (`block_gap`); with `R = φ^{w/16}` and the dyadic blocks
above `Y₀ = X φ^{-w/(16s)}` the leading-coefficient minor-arc bounds `PisotNumeration.cterm_minor_five`
(Paper: `a:classical-prime-minor-leading`, `a:linear-minor`) apply (`block_dyadic_minor`);
dividing by `B(X) ≫ X / log X` (`Arithmetic.primeCount_lower`) gives `≪ exp(-cw)`.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset GelfondSarnak.PisotNumeration GelfondSarnak.Arithmetic Polynomial
open scoped goldenRatio

/-- Dyadic minor arcs on `[lower, upper] ⊆ [1, X]`, with the minor-arc condition required on each
block `[Y, 2Y)`, `Y ≥ Y₀` (a variant of `PisotNumeration.cterm_dyadic_minor`, whose proof is copied; there
the condition is derived from a gap `γ q^{-d}` with `R^{d+1} < γ Y₀`). -/
theorem block_dyadic_minor (D : ℕ) (hD : 1 ≤ D) :
    ∃ (K c : ℝ) (A : ℕ), 0 < K ∧ 0 < c ∧ ∀ {X Y0 R : ℝ}, 3 ≤ Y0 → Y0 ≤ X →
      2 ≤ R → R ≤ Y0 →
      ∀ Q : ℝ[X], Q.natDegree ≤ D →
      (∀ Y : ℝ, Y0 ≤ Y → ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        R < |Q.coeff D - (num : ℝ) / (q : ℝ)| * Y ^ D) →
      ∀ (weight : Targets.ArithmeticWeight) (lower upper : ℕ), (upper : ℝ) ≤ X →
        ‖∑ n ∈ Icc lower upper, (weight.value n : ℂ) * e (Q.eval (n : ℝ))‖ ≤
          (Y0 + 1) * (1 + Real.log (2 * X)) +
            2 * (1 + Real.log (2 * X)) * (K * X * (1 + Real.log (2 * X)) ^ A *
              (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ))) := by
  obtain ⟨K, c, A, hK, hc, hmin⟩ := cterm_minor_five D hD
  refine ⟨K, c, A, hK, hc, ?_⟩
  intro X Y0 R hY0 hY0X hR hRY0 Q hQ hgap weight lower upper hup
  have hX1 : 1 ≤ X := by linarith
  have hY00 : 0 < Y0 := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ 1 + Real.log (2 * X) := by linarith
  set f : ℕ → ℂ := fun n => (weight.value n : ℂ) * e (Q.eval (n : ℝ)) with hf
  have hfb : ∀ n : ℕ, (n : ℝ) ≤ 2 * X → ‖f n‖ ≤ 1 + Real.log (2 * X) := by
    intro n hn
    rw [hf, norm_mul, norm_e, mul_one]
    exact cterm_weight_norm_le hX1 weight n hn
  change ‖∑ n ∈ Icc lower upper, f n‖ ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (Icc lower upper) (fun n : ℕ => (n : ℝ) < Y0)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    have hsub : (Icc lower upper).filter (fun n : ℕ => (n : ℝ) < Y0) ⊆ range (⌊Y0⌋₊ + 1) := by
      intro n hn
      rw [mem_range]
      have := Nat.le_floor (mem_filter.1 hn).2.le
      omega
    calc _ ≤ ∑ _n ∈ (Icc lower upper).filter (fun n : ℕ => (n : ℝ) < Y0), (1 + Real.log (2 * X)) :=
          sum_le_sum fun n hn => hfb n (by linarith [(mem_filter.1 hn).2])
      _ = ((Icc lower upper).filter (fun n : ℕ => (n : ℝ) < Y0)).card * (1 + Real.log (2 * X)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Y0 + 1) * (1 + Real.log (2 * X)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have h1 := card_le_card hsub
          rw [card_range] at h1
          have h2 : ((⌊Y0⌋₊ + 1 : ℕ) : ℝ) ≤ Y0 + 1 := by
            push_cast; linarith [Nat.floor_le hY00.le]
          exact (by exact_mod_cast h1 : (_ : ℝ) ≤ ((⌊Y0⌋₊ + 1 : ℕ) : ℝ)).trans h2
  · set Nb := Nat.log 2 ⌊X / Y0⌋₊ + 1 with hNb
    have hmaps : ∀ n ∈ (Icc lower upper).filter (fun n : ℕ => ¬ (n : ℝ) < Y0),
        Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ ∈ range Nb := by
      intro n hn
      rw [mem_range, hNb, Nat.lt_succ_iff]
      refine Nat.log_mono_right (Nat.floor_le_floor ?_)
      have hnu : (n : ℝ) ≤ upper := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hn).1).2
      exact div_le_div_of_nonneg_right (by linarith) hY00.le
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans ?_
    have hblock : ∀ i ∈ range Nb,
        ‖∑ n ∈ ((Icc lower upper).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
            (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i), f n‖ ≤
          K * X * (1 + Real.log (2 * X)) ^ A * (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)) := by
      intro i hi
      rw [cterm_block_fiber hY00]
      set Y := Y0 * 2 ^ i with hY
      have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      have hYY0 : Y0 ≤ Y := by rw [hY]; nlinarith
      have hYX : Y ≤ X := by
        have hi' : i ≤ Nat.log 2 ⌊X / Y0⌋₊ := by rw [mem_range] at hi; omega
        have hm : ⌊X / Y0⌋₊ ≠ 0 := by
          have : 1 ≤ ⌊X / Y0⌋₊ :=
            Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hY00]; linarith)
          omega
        have h1 : 2 ^ i ≤ ⌊X / Y0⌋₊ :=
          (Nat.pow_le_pow_right (by norm_num) hi').trans (Nat.pow_log_le_self 2 hm)
        have h2 : ((2 ^ i : ℕ) : ℝ) ≤ X / Y0 :=
          (by exact_mod_cast h1 : ((2 ^ i : ℕ) : ℝ) ≤ ⌊X / Y0⌋₊).trans (Nat.floor_le (by positivity))
        push_cast at h2
        rw [le_div_iff₀ hY00] at h2
        rw [hY]; linarith
      have hb := hmin (X := Y) (R := R) (by linarith) hR (by linarith) Q hQ (hgap Y hYY0)
        (ctermBlock Y0 lower upper i) weight
      refine hb.trans ?_
      have hlogY : Real.log (2 * Y) ≤ Real.log (2 * X) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlY0 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
      have hpowA : (1 + Real.log (2 * Y)) ^ A ≤ (1 + Real.log (2 * X)) ^ A :=
        pow_le_pow_left₀ (by linarith) (by linarith) A
      have hYq : Y ^ (-1 / 4 : ℝ) ≤ Y0 ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hY00 hYY0 (by norm_num)
      have hRc : 0 ≤ R ^ (-c) := Real.rpow_nonneg (by linarith) _
      have hYq0 : 0 ≤ Y ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      gcongr
    calc _ ≤ ∑ _i ∈ range Nb, K * X * (1 + Real.log (2 * X)) ^ A *
          (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)) := sum_le_sum hblock
      _ = (Nb : ℝ) * (K * X * (1 + Real.log (2 * X)) ^ A * (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ))) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (cterm_log2_count (by linarith) hY0X) ?_
          have hRc : 0 ≤ R ^ (-c) := Real.rpow_nonneg (by linarith) _
          have hYq0 : 0 ≤ Y0 ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
          positivity

/-! ### The gap for `ω = (a + bφ)/D₀` -/

lemma block_norm_ne_zero (m n : ℤ) (hn : n ≠ 0) : (m : ℝ) + n * φ ≠ 0 ∧ (m : ℝ) + n * ψ ≠ 0 :=
  ⟨((Real.goldenRatio_irrational.intCast_mul hn).intCast_add m).ne_zero,
    ((Real.goldenConj_irrational.intCast_mul hn).intCast_add m).ne_zero⟩

lemma block_norm_ge_one (m n : ℤ) (hn : n ≠ 0) : 1 ≤ |((m : ℝ) + n * φ) * ((m : ℝ) + n * ψ)| := by
  have e : ((m : ℝ) + n * φ) * ((m : ℝ) + n * ψ) = ((m ^ 2 + m * n - n ^ 2 : ℤ) : ℝ) := by
    push_cast
    have h1 := Real.goldenRatio_add_goldenConj
    have h2 := Real.goldenRatio_mul_goldenConj
    linear_combination (m * n : ℝ) * h1 + (n : ℝ) ^ 2 * h2
  have hne : m ^ 2 + m * n - n ^ 2 ≠ 0 := by
    intro h0
    have := mul_ne_zero (block_norm_ne_zero m n hn).1 (block_norm_ne_zero m n hn).2
    rw [e, h0, Int.cast_zero] at this; exact this rfl
  rw [e, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hne

/-- Paper: cllt:blockmodeslemma (proof): `|ζ| ≫ (|b| v²)^{-1}` for
`ζ = a_0 ω / b_0 - u/v`, `ω = (a + bφ)/D₀`. -/
lemma block_gap (a0 b0 D0 : ℕ) (ha0 : 1 ≤ a0) (hb0 : 1 ≤ b0) (hD0 : 1 ≤ D0) (a b : ℤ)
    (hb : b ≠ 0) (u : ℤ) (v : ℕ) (hv : 1 ≤ v) :
    1 / (|(b : ℝ)| * ((D0 * b0 : ℝ) * (D0 * b0 + 3 * a0)) * (v : ℝ) ^ 2) ≤
      |(a + b * φ) / D0 * ((a0 : ℝ) / b0) - u / v| := by
  set ζ := (a + b * φ) / D0 * ((a0 : ℝ) / b0) - u / v with hζ
  have hbabs : (1 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hb
  have hD0r : (1 : ℝ) ≤ D0 := by exact_mod_cast hD0
  have hb0r : (1 : ℝ) ≤ b0 := by exact_mod_cast hb0
  have ha0r : (1 : ℝ) ≤ a0 := by exact_mod_cast ha0
  have hvr : (1 : ℝ) ≤ v := by exact_mod_cast hv
  set K0 : ℝ := (D0 * b0 : ℝ) * (D0 * b0 + 3 * a0) with hK0
  have hK01 : 1 ≤ K0 := by
    rw [hK0]
    have h1 : 1 ≤ (D0 * b0 : ℝ) := one_le_mul_of_one_le_of_one_le hD0r hb0r
    have h2 : 1 ≤ (D0 * b0 + 3 * a0 : ℝ) := by linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hden1 : 1 ≤ |(b : ℝ)| * K0 * (v : ℝ) ^ 2 := by
    have : 1 ≤ (v : ℝ) ^ 2 := one_le_pow₀ hvr
    have := mul_le_mul hbabs hK01 zero_le_one (by linarith)
    nlinarith
  by_cases hz : |ζ| ≤ 1
  · set m : ℤ := a0 * v * a - D0 * b0 * u
    set n : ℤ := a0 * v * b
    have hn : n ≠ 0 := by
      have : (a0 : ℤ) * v ≠ 0 := by positivity
      exact mul_ne_zero this hb
    have hZ : (D0 * b0 * v : ℝ) * ζ = m + n * φ := by
      rw [hζ]; simp only [m, n]; push_cast; field_simp; ring
    have hZ' : (m : ℝ) + n * ψ = (D0 * b0 * v : ℝ) * ζ + n * (ψ - φ) := by rw [hZ]; ring
    have hpos : (0 : ℝ) < D0 * b0 * v := by positivity
    have hZb : |(D0 * b0 * v : ℝ) * ζ| ≤ D0 * b0 * v := by
      rw [abs_mul, abs_of_pos hpos]; nlinarith [abs_nonneg ζ]
    have hpsi : |ψ - φ| ≤ 3 := by
      rw [show ψ - φ = -√5 by rw [Real.goldenRatio, Real.goldenConj]; ring, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hnabs : |(n : ℝ)| = a0 * v * |(b : ℝ)| := by
      simp only [n]; push_cast
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have hZ'b : |(m : ℝ) + n * ψ| ≤ v * |(b : ℝ)| * (D0 * b0 + 3 * a0) := by
      rw [hZ']
      calc |(D0 * b0 * v : ℝ) * ζ + n * (ψ - φ)| ≤ |(D0 * b0 * v : ℝ) * ζ| + |(n : ℝ)| * |ψ - φ| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ D0 * b0 * v + a0 * v * |(b : ℝ)| * 3 := by
            rw [hnabs]; gcongr
        _ ≤ v * |(b : ℝ)| * (D0 * b0 + 3 * a0) := by nlinarith
    have hprod := block_norm_ge_one m n hn
    rw [← hZ, abs_mul] at hprod
    have hZ'pos : 0 < v * |(b : ℝ)| * (D0 * b0 + 3 * a0) := by positivity
    have h1 : 1 ≤ |(D0 * b0 * v : ℝ) * ζ| * (v * |(b : ℝ)| * (D0 * b0 + 3 * a0)) :=
      hprod.trans (mul_le_mul_of_nonneg_left hZ'b (abs_nonneg _))
    rw [abs_mul, abs_of_pos hpos] at h1
    rw [div_le_iff₀ (by linarith), hK0]
    nlinarith
  · push Not at hz
    calc 1 / (|(b : ℝ)| * K0 * (v : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (by linarith)]; exact hden1
      _ ≤ |ζ| := hz.le


/-! ### Samples -/

/-- `eR = e` (a copy of `PisotNumeration.eR_eq_e`, `PisotNumeration/CAperPhase.lean`). -/
lemma block_eR_eq_e (t : ℝ) : eR t = e t := by
  rw [eR, e_eq_exp]
  congr 1
  push_cast
  ring

lemma block_sample_sum (ps : Bool) (X : ℝ) (g : ℕ → ℂ) :
    ∃ weight : Targets.ArithmeticWeight, ∑ n ∈ blockSample ps X, g n =
      ∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) * g n := by
  cases ps
  · refine ⟨.unit, ?_⟩
    simp only [blockSample, Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
    simp [Targets.ArithmeticWeight.value, this]
  · refine ⟨.prime, ?_⟩
    simp only [blockSample, ↓reduceIte]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime <;> simp [Targets.ArithmeticWeight.value, hp]

lemma block_one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

lemma block_log_two_lt_one : Real.log 2 < 1 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])

lemma block_card_lower (ps : Bool) (X : ℝ) (hN : 3 ≤ ⌊X⌋₊) :
    Real.log 2 / 3 * (⌊X⌋₊ : ℝ) / Real.log ⌊X⌋₊ ≤ ((blockSample ps X).card : ℝ) := by
  cases ps
  · simp only [blockSample, Bool.false_eq_true, ↓reduceIte, Nat.card_Icc, Nat.add_sub_cancel]
    have hl : 1 ≤ Real.log (⌊X⌋₊ : ℝ) :=
      block_one_le_log_three.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
    rw [div_le_iff₀ (by linarith)]
    have := block_log_two_lt_one
    have h0 : (0 : ℝ) ≤ ⌊X⌋₊ := Nat.cast_nonneg _
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  · simp only [blockSample, ↓reduceIte]
    exact Arithmetic.primeCount_lower _ hN

lemma block_mean_norm_le_one (ps : Bool) (X : ℝ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖blockMean ps X g‖ ≤ 1 := by
  unfold blockMean
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (blockSample ps X).card with h0 | hpos
  · rw [h0]; simp
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hpos), mul_one]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _n ∈ blockSample ps X, (1 : ℝ) := sum_le_sum fun n _ => hg n
      _ = _ := by simp

lemma block_intEval (P : Polynomial ℚ) (hP : IntegerValued P) (n : ℕ) :
    (intEval P n : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
  obtain ⟨m, hm⟩ := hP n
  rw [eval_natCast_map, intEval, hm, Int.floor_intCast, map_intCast]


/-! ### Lemma cllt:blockmodeslemma: numerical parts -/

lemma block_scales {X w ℓ s : ℝ} (hX : 16 ≤ X) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hs : 1 ≤ s)
    (hw0 : 0 < w) (hwl : w ≤ Real.log X) :
    Real.exp (Real.log X / 2) ^ 2 = X ∧ 4 ≤ Real.exp (Real.log X / 2) ∧
    Real.exp (Real.log X / 2) ≤ X * Real.exp (-(w * ℓ / (16 * s))) ∧
    X * Real.exp (-(w * ℓ / (16 * s))) ≤ X ∧ Real.exp (w * ℓ / 16) ≤ Real.exp (Real.log X / 2) := by
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (Real.log X / 2) := ⟨_, rfl⟩
  rw [← ht]
  have ht2 : t ^ 2 = X := by
    rw [ht, ← Real.exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * (Real.log X / 2) = Real.log X by ring, Real.exp_log hX0]
  have ht0 : 0 < t := by rw [ht]; exact Real.exp_pos _
  have hwl' : w * ℓ ≤ Real.log X := by nlinarith
  refine ⟨ht2, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : t * t < 4 * 4 := mul_self_lt_mul_self ht0.le hc
    rw [← sq, ht2] at this; linarith
  · have hle : Real.exp (-(Real.log X / 2)) ≤ Real.exp (-(w * ℓ / (16 * s))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have e1 : X * Real.exp (-(Real.log X / 2)) = t := by
      rw [Real.exp_neg, ← ht, ← ht2]; field_simp
    calc t = X * Real.exp (-(Real.log X / 2)) := e1.symm
      _ ≤ X * Real.exp (-(w * ℓ / (16 * s))) := mul_le_mul_of_nonneg_left hle hX0.le
  · have : Real.exp (-(w * ℓ / (16 * s))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    calc X * Real.exp (-(w * ℓ / (16 * s))) ≤ X * 1 := mul_le_mul_of_nonneg_left this hX0.le
      _ = X := mul_one X
  · rw [ht]; exact Real.exp_le_exp.2 (by linarith)

lemma block_final {X K c L Y0 E ee e2 lgX card Cm : ℝ} (A : ℕ) (hX0 : 0 < X) (hK : 0 < K)
    (hL1 : 1 ≤ L) (hL2 : L ≤ 2 * lgX) (hlg : 0 < lgX) (hY0 : 1 ≤ Y0) (hY0e : Y0 ≤ X * ee)
    (hEc : E ^ (-c) ≤ ee) (hY0q : Y0 ^ (-1 / 4 : ℝ) ≤ ee) (hee0 : 0 < ee)
    (hpow : lgX ^ (A + 2) * ee ≤ e2) (he20 : 0 < e2)
    (hcard : Real.log 2 / 6 * X / lgX ≤ card)
    (hCm : (6 / Real.log 2) * (2 + 4 * K) * 2 ^ (A + 1) ≤ Cm) :
    (Y0 + 1) * L + 2 * L * (K * X * L ^ A * (E ^ (-c) + Y0 ^ (-1 / 4 : ℝ))) ≤ card * (Cm * e2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLA : L ≤ L ^ (A + 1) := le_self_pow₀ hL1 (by omega)
  have b1 : (Y0 + 1) * L ≤ 2 * X * ee * L ^ (A + 1) := by
    have : Y0 + 1 ≤ 2 * X * ee := by linarith
    calc (Y0 + 1) * L ≤ (2 * X * ee) * L ^ (A + 1) :=
          mul_le_mul this hLA (by linarith) (by positivity)
      _ = _ := by ring
  have b2 : 2 * L * (K * X * L ^ A * (E ^ (-c) + Y0 ^ (-1 / 4 : ℝ))) ≤
      4 * K * X * L ^ (A + 1) * ee := by
    have hsum2 : E ^ (-c) + Y0 ^ (-1 / 4 : ℝ) ≤ 2 * ee := by linarith
    have hnn : 0 ≤ 2 * K * X * L ^ (A + 1) := by positivity
    calc 2 * L * (K * X * L ^ A * (E ^ (-c) + Y0 ^ (-1 / 4 : ℝ)))
        = (2 * K * X * L ^ (A + 1)) * (E ^ (-c) + Y0 ^ (-1 / 4 : ℝ)) := by ring
      _ ≤ (2 * K * X * L ^ (A + 1)) * (2 * ee) := mul_le_mul_of_nonneg_left hsum2 hnn
      _ = _ := by ring
  have hkey : L ^ (A + 1) * lgX * ee ≤ 2 ^ (A + 1) * e2 := by
    have hp : L ^ (A + 1) ≤ (2 * lgX) ^ (A + 1) := pow_le_pow_left₀ (by linarith) hL2 _
    calc L ^ (A + 1) * lgX * ee ≤ (2 * lgX) ^ (A + 1) * lgX * ee := by gcongr
      _ = 2 ^ (A + 1) * (lgX ^ (A + 2) * ee) := by ring
      _ ≤ 2 ^ (A + 1) * e2 := by gcongr
  have hcard0 : 0 ≤ card := le_trans (by positivity) hcard
  calc (Y0 + 1) * L + 2 * L * (K * X * L ^ A * (E ^ (-c) + Y0 ^ (-1 / 4 : ℝ)))
      ≤ (2 + 4 * K) * X * (L ^ (A + 1) * ee) := by
        have : (2 + 4 * K) * X * (L ^ (A + 1) * ee) =
            2 * X * ee * L ^ (A + 1) + 4 * K * X * L ^ (A + 1) * ee := by ring
        rw [this]; exact add_le_add b1 b2
    _ ≤ (2 + 4 * K) * X * (2 ^ (A + 1) * e2 / lgX) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ hlg]; linarith
    _ = Real.log 2 / 6 * X / lgX * ((6 / Real.log 2) * (2 + 4 * K) * 2 ^ (A + 1) * e2) := by
        field_simp
    _ ≤ card * (Cm * e2) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_right hCm he20.le) (by positivity) hcard0


lemma block_minor_cond {X E K0 bb Y0 Y G q : ℝ} (s : ℕ) (hX0 : 0 < X) (hE0 : 0 < E)
    (hK0 : 1 ≤ K0) (hbb : 1 ≤ bb) (hbE : bb * E ^ 8 ≤ X ^ s) (hE4 : K0 < E ^ 4)
    (hY0s : Y0 ^ s = X ^ s / E) (hY0 : 0 ≤ Y0) (hY : Y0 ≤ Y) (hq0 : 0 < q) (hqE : q ≤ E)
    (hg : 1 / (bb * K0 * q ^ 2) ≤ G) : E < G * Y ^ s := by
  have hYs : X ^ s / E ≤ Y ^ s := by rw [← hY0s]; exact pow_le_pow_left₀ hY0 hY _
  have hXs : 0 < X ^ s := by positivity
  have hG : E ^ 6 / (X ^ s * K0) ≤ G := by
    refine le_trans ?_ hg
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq2 : q ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hq0.le hqE 2
    calc E ^ 6 * (bb * K0 * q ^ 2) ≤ E ^ 6 * (bb * K0 * E ^ 2) := by gcongr
      _ = (bb * E ^ 8) * K0 := by ring
      _ ≤ X ^ s * K0 := by gcongr
      _ = 1 * (X ^ s * K0) := by ring
  have hG0 : 0 ≤ G := le_trans (by positivity) hG
  calc E < E ^ 5 / K0 := by
        rw [lt_div_iff₀ (by linarith)]
        have := pow_pos hE0 4
        calc E * K0 < E * E ^ 4 := mul_lt_mul_of_pos_left hE4 hE0
          _ = E ^ 5 := by ring
    _ = E ^ 6 / (X ^ s * K0) * (X ^ s / E) := by field_simp
    _ ≤ G * Y ^ s := mul_le_mul hG hYs (by positivity) hG0

/-! ### Lemma cllt:blockmodeslemma -/

/-- Paper: cllt:blockmodeslemma (= cllt:quadratic-modes). -/
theorem blockModes_holds : BlockModesStatement := by
  intro P hIV hdeg hlc D₀ hD₀
  obtain ⟨K, c, A, hK, hc, hdy⟩ := block_dyadic_minor P.natDegree hdeg
  have hnum : 0 < P.leadingCoeff.num := Rat.num_pos.2 hlc
  obtain ⟨a0, ha0def⟩ : ∃ a0, a0 = P.leadingCoeff.num.toNat := ⟨_, rfl⟩
  obtain ⟨b0, hb0def⟩ : ∃ b0, b0 = P.leadingCoeff.den := ⟨_, rfl⟩
  have ha0z : (a0 : ℤ) = P.leadingCoeff.num := by rw [ha0def]; exact Int.toNat_of_nonneg hnum.le
  have ha0 : 1 ≤ a0 := by omega
  have hb0 : 1 ≤ b0 := by rw [hb0def]; exact P.leadingCoeff.den_pos
  have hlcr : (P.leadingCoeff : ℝ) = (a0 : ℝ) / b0 := by
    rw [show ((a0 : ℕ) : ℝ) = ((a0 : ℤ) : ℝ) by norm_cast, ha0z, Rat.cast_def, hb0def]
  have hD0r : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD₀
  have hb0r : (1 : ℝ) ≤ b0 := by exact_mod_cast hb0
  have ha0r : (1 : ℝ) ≤ a0 := by exact_mod_cast ha0
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (D₀ * b0 : ℝ) * (D₀ * b0 + 3 * a0) := ⟨_, rfl⟩
  have hK01 : 1 ≤ K0 := by
    rw [hK0]
    have h1 : 1 ≤ (D₀ * b0 : ℝ) := one_le_mul_of_one_le_of_one_le hD0r hb0r
    have h2 : 1 ≤ (D₀ * b0 + 3 * a0 : ℝ) := by linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log φ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; exact Real.log_pos Real.one_lt_goldenRatio
  have hℓ1 : ℓ < 1 := by
    have := Real.log_le_sub_one_of_pos Real.goldenRatio_pos
    rw [hℓ]; linarith [Real.goldenRatio_lt_two]
  have hs1 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hdeg
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ℓ * min (1 / (16 * (P.natDegree : ℝ))) (c / 16) := ⟨_, rfl⟩
  have hm0 : 0 < min (1 / (16 * (P.natDegree : ℝ))) (c / 16) :=
    lt_min (by positivity) (by positivity)
  have hκ0 : 0 < κ := by rw [hκ]; exact mul_pos hℓ0 hm0
  have hκs : κ ≤ ℓ / (16 * P.natDegree) := by
    calc κ ≤ ℓ * (1 / (16 * (P.natDegree : ℝ))) := by
          rw [hκ]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hℓ0.le
      _ = ℓ / (16 * P.natDegree) := by ring
  have hκc : κ ≤ ℓ * c / 16 := by
    calc κ ≤ ℓ * (c / 16) := by rw [hκ]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hℓ0.le
      _ = ℓ * c / 16 := by ring
  have hκ16 : κ ≤ ℓ / 16 :=
    hκs.trans (div_le_div_of_nonneg_left hℓ0.le (by norm_num) (by linarith))
  refine ⟨κ / 2, by positivity, ?_⟩
  intro w hww hwlog
  have hlK0 : 0 ≤ Real.log K0 := Real.log_nonneg hK01
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = (16 * Real.log 2 + 4 * Real.log K0 + 1) / ℓ := ⟨_, rfl⟩
  have hW₀0 : 0 < W₀ := by rw [hW₀]; positivity
  have hW₀ℓ : W₀ * ℓ = 16 * Real.log 2 + 4 * Real.log K0 + 1 := by
    rw [hW₀]; field_simp
  have ev1 := hwlog.bound (show (0 : ℝ) < 1 by norm_num)
  have ev2 := hww.bound (show 0 < κ / (2 * ((A : ℝ) + 2)) by positivity)
  obtain ⟨X₀, hX₀⟩ :=
    Filter.eventually_atTop.1 (ev1.and (ev2.and (Filter.eventually_ge_atTop (16 : ℝ))))
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (6 / Real.log 2) * (2 + 4 * K) * 2 ^ (A + 1) := ⟨_, rfl⟩
  refine ⟨max C₁ (Real.exp (κ / 2 * W₀)), X₀, ?_⟩
  intro ps X hX a b hb1 hbX
  obtain ⟨h1, h2, h3⟩ := hX₀ X hX
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = ((a : ℝ) + b * φ) / D₀ := ⟨_, rfl⟩
  have hnorm1 : ∀ n, ‖eR (ω * (intEval P n : ℝ))‖ ≤ 1 := fun n => by
    rw [block_eR_eq_e, norm_e]
  rw [← hω]
  by_cases hwW : w X < W₀
  · refine (block_mean_norm_le_one ps X _ hnorm1).trans ?_
    have h4 : 1 ≤ Real.exp (κ / 2 * W₀) * Real.exp (-(κ / 2 * w X)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left hwW.le (show 0 ≤ κ / 2 by positivity)
      linarith
    have he := Real.exp_pos (-(κ / 2 * w X))
    calc (1 : ℝ) ≤ Real.exp (κ / 2 * W₀) * Real.exp (-(κ / 2 * w X)) := h4
      _ ≤ max C₁ (Real.exp (κ / 2 * W₀)) * Real.exp (-(κ / 2 * w X)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) he.le
  push Not at hwW
  obtain ⟨wX, hwX⟩ : ∃ wX, wX = w X := ⟨_, rfl⟩
  rw [← hwX] at hwW h1 h2 hbX ⊢
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hwpos : 0 < wX := lt_of_lt_of_le hW₀0 hwW
  have hwlogX : wX ≤ Real.log X := by
    have := h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hwpos, abs_of_pos hlogX] at this
    exact this
  have hloglog : Real.log (Real.log X) ≤ κ / (2 * ((A : ℝ) + 2)) * wX := by
    have := h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hwpos] at this
    exact (le_abs_self _).trans this
  have hwℓ : W₀ * ℓ ≤ wX * ℓ := mul_le_mul_of_nonneg_right hwW hℓ0.le
  obtain ⟨ht2, ht4, hY0t, hY0X, hRt⟩ := block_scales h3 hℓ0 hℓ1 hs1 hwpos hwlogX
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (wX * ℓ / 16) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (Real.log X / 2) := ⟨_, rfl⟩
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = X * Real.exp (-(wX * ℓ / (16 * P.natDegree))) := ⟨_, rfl⟩
  rw [← ht] at ht2 ht4 hY0t hRt
  rw [← hY0] at hY0t hY0X
  rw [← hE] at hRt
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have ht0 : 0 < t := by rw [ht]; exact Real.exp_pos _
  have hR2 : 2 ≤ E := by
    rw [hE, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    exact Real.exp_le_exp.2 (by linarith)
  -- the phase polynomial
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ[X], Q = C ω * P.map (algebraMap ℚ ℝ) := ⟨_, rfl⟩
  have hQdeg : Q.natDegree ≤ P.natDegree := by
    rw [hQ]; exact (natDegree_C_mul_le _ _).trans natDegree_map_le
  have hQcoeff : Q.coeff P.natDegree = ω * ((a0 : ℝ) / b0) := by
    rw [hQ, coeff_C_mul, coeff_map, ← hlcr]; rfl
  have hQeval : ∀ n : ℕ, Q.eval (n : ℝ) = ω * (intEval P n : ℝ) := fun n => by
    rw [hQ, eval_mul, eval_C, block_intEval P hIV n]
  have hbne : b ≠ 0 := by intro h; rw [h] at hb1; simp at hb1
  have hbabs1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hb1
  have hbE : |(b : ℝ)| * E ^ 8 ≤ X ^ P.natDegree := by
    have e1 : φ ^ (-(wX / 2)) = (E ^ 8)⁻¹ := by
      rw [Real.rpow_def_of_pos Real.goldenRatio_pos, hE, ← Real.exp_nat_mul, ← Real.exp_neg, ← hℓ]
      congr 1; push_cast; ring
    have := hbX
    rw [e1, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at this
    exact this
  have hE4 : K0 < E ^ 4 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_log (by linarith : 0 < K0)]
    exact Real.exp_lt_exp.2 (by push_cast; linarith)
  have hY0s : Y0 ^ P.natDegree = X ^ P.natDegree / E := by
    rw [hY0, mul_pow, ← Real.exp_nat_mul, hE, div_eq_mul_inv (X ^ _), ← Real.exp_neg]
    congr 2; field_simp
  have hminor : ∀ Y : ℝ, Y0 ≤ Y → ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ E →
      E < |Q.coeff P.natDegree - (num : ℝ) / (q : ℝ)| * Y ^ P.natDegree := by
    intro Y hY num q hq1 hqE
    have hg := block_gap a0 b0 D₀ ha0 hb0 hD₀ a b hbne num q hq1
    rw [hQcoeff, hω]
    rw [← hK0] at hg
    exact block_minor_cond P.natDegree hX0 hE0 hK01 hbabs1 hbE hE4 hY0s (by linarith) hY
      (by exact_mod_cast hq1) hqE hg
  -- the exponential sum
  obtain ⟨weight, hsum⟩ := block_sample_sum ps X (fun n => eR (ω * (intEval P n : ℝ)))
  have hS := hdy (X := X) (Y0 := Y0) (R := E) (by linarith) hY0X hR2 (hRt.trans hY0t) Q hQdeg
    hminor weight 1 ⌊X⌋₊ (Nat.floor_le hX0.le)
  have hsum' : ∑ n ∈ blockSample ps X, eR (ω * (intEval P n : ℝ)) =
      ∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) * e (Q.eval (n : ℝ)) := by
    rw [hsum]; refine Finset.sum_congr rfl fun n _ => ?_; rw [hQeval, block_eR_eq_e]
  unfold blockMean
  rw [norm_mul, norm_inv, Complex.norm_natCast, hsum']
  -- the size of the sample
  have hN3 : 3 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hcard := block_card_lower ps X hN3
  have hNX : X / 2 ≤ (⌊X⌋₊ : ℝ) := by have := Nat.lt_floor_add_one X; linarith
  have hlogN : Real.log ⌊X⌋₊ ≤ Real.log X :=
    Real.log_le_log (by positivity) (Nat.floor_le hX0.le)
  have hlogNpos : 0 < Real.log ⌊X⌋₊ :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊X⌋₊))
  have hcard2 : Real.log 2 / 6 * X / Real.log X ≤ ((blockSample ps X).card : ℝ) := by
    refine le_trans ?_ hcard
    rw [div_le_div_iff₀ hlogX hlogNpos]
    have hm : X * Real.log ⌊X⌋₊ ≤ (2 * ⌊X⌋₊) * Real.log X :=
      mul_le_mul (by linarith) hlogN hlogNpos.le (by positivity)
    have : Real.log 2 / 6 * X * Real.log ⌊X⌋₊ = Real.log 2 / 6 * (X * Real.log ⌊X⌋₊) := by ring
    rw [this]
    calc Real.log 2 / 6 * (X * Real.log ⌊X⌋₊) ≤ Real.log 2 / 6 * ((2 * ⌊X⌋₊) * Real.log X) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have hcardpos : 0 < ((blockSample ps X).card : ℝ) := lt_of_lt_of_le (by positivity) hcard2
  rw [inv_mul_le_iff₀ hcardpos]
  refine hS.trans ?_
  -- the final estimate
  have hL1 : 1 ≤ 1 + Real.log (2 * X) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); linarith
  have hL2 : 1 + Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have h16 : Real.log 16 ≤ Real.log X := Real.log_le_log (by norm_num) h3
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h16
    have := Real.log_two_gt_d9
    push_cast at h16; linarith
  have hEc : E ^ (-c) ≤ Real.exp (-(κ * wX)) := by
    rw [Real.rpow_def_of_pos hE0, hE, Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hκc hwpos.le
    linarith
  have hY0q : Y0 ^ (-1 / 4 : ℝ) ≤ Real.exp (-(κ * wX)) := by
    refine (Real.rpow_le_rpow_of_nonpos ht0 hY0t (by norm_num)).trans ?_
    rw [Real.rpow_def_of_pos ht0, ht, Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hκ16 hwpos.le
    have : wX * ℓ ≤ wX := mul_le_of_le_one_right hwpos.le hℓ1.le
    linarith
  have hY0e : Y0 ≤ X * Real.exp (-(κ * wX)) := by
    rw [hY0]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hX0.le
    have := mul_le_mul_of_nonneg_right hκs hwpos.le
    calc κ * wX ≤ ℓ / (16 * P.natDegree) * wX := this
      _ = wX * ℓ / (16 * P.natDegree) := by ring
  have hpow : Real.log X ^ (A + 2) * Real.exp (-(κ * wX)) ≤ Real.exp (-(κ / 2 * wX)) := by
    have hlogpow : Real.log X ^ (A + 2) ≤ Real.exp (κ / 2 * wX) := by
      rw [← Real.exp_log hlogX, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hloglog (show (0 : ℝ) ≤ ((A + 2 : ℕ) : ℝ) by positivity)
      calc ((A + 2 : ℕ) : ℝ) * Real.log (Real.log X)
          ≤ ((A + 2 : ℕ) : ℝ) * (κ / (2 * ((A : ℝ) + 2)) * wX) := this
        _ = κ / 2 * wX := by push_cast; field_simp
    calc Real.log X ^ (A + 2) * Real.exp (-(κ * wX))
        ≤ Real.exp (κ / 2 * wX) * Real.exp (-(κ * wX)) :=
          mul_le_mul_of_nonneg_right hlogpow (Real.exp_pos _).le
      _ = Real.exp (-(κ / 2 * wX)) := by rw [← Real.exp_add]; congr 1; ring
  exact block_final A hX0 hK hL1 hL2 hlogX (by linarith) hY0e hEc hY0q (Real.exp_pos _) hpow
    (Real.exp_pos _) hcard2 (by rw [← hC₁]; exact le_max_left _ _)

end GelfondSarnak.LocalLaws
