import GelfondSarnak.AutomaticOrbits.NormalResetLaws
import GelfondSarnak.Automata.ProgressionMeanSegments
import GelfondSarnak.Automata.ArithmeticTestCriterion

/-!
# Unrestricted tests and uniform letters on progressions

Paper: `b:automatic-normality` ("The unrestricted tests are equivalent to uniform letter
frequencies in the original sequence on every fixed infinite progression"), proof: "First
consider unrestricted tests in the original sequence. If they pass, all `y < q^W` whose digits
contain `z` have uniform `ν_y`. At most `q^W(1−q^{−r})^{⌊W/r⌋}` fail.
Corollary `b:aut-progressions` gives uniform letter frequencies on every fixed progression.
Conversely …" (the converse is
`Automata.ResetFrame.uniformArithmeticTests_of_uniformProgressionLetters`).

Main result: `normTestsLetters_holds : NormTestsLettersStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.Targets
open scoped BigOperators

/-! ### Elementary progression facts -/

/-- A residue-filtered initial segment is a literal arithmetic progression. -/
theorem normal_sum_filter_range_eq (f : ℕ → ℂ) (N d r0 : ℕ) (hd : 0 < d) (hr0 : r0 < d) :
    (∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = (r0 : ZMod d)), f n) =
      ∑ i ∈ Finset.range ((N + d - 1 - r0) / d), f (r0 + d * i) := by
  rw [sum_progression_eq_filtered_interval f r0 d _ hd]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hn, hres⟩
    have hmod : n % d = r0 := by
      have := (ZMod.natCast_eq_natCast_iff' n r0 d).mp hres
      rwa [Nat.mod_eq_of_lt hr0] at this
    refine ⟨⟨?_, ?_⟩, hres⟩
    · have := Nat.mod_add_div n d; omega
    · have hk := Nat.mod_add_div n d
      rw [hmod] at hk
      have hlt : n / d + 1 ≤ (N + d - 1 - r0) / d := by
        rw [Nat.le_div_iff_mul_le hd]
        have : (n / d + 1) * d = d * (n / d) + d := by ring
        omega
      have := Nat.mul_le_mul_left d hlt
      have h2 : d * ((N + d - 1 - r0) / d) ≥ d * (n / d) + d := by
        have : d * (n / d + 1) = d * (n / d) + d := by ring
        omega
      omega
  · rintro ⟨⟨hlo, hhi⟩, hres⟩
    refine ⟨?_, hres⟩
    have hmod : n % d = r0 := by
      have := (ZMod.natCast_eq_natCast_iff' n r0 d).mp hres
      rwa [Nat.mod_eq_of_lt hr0] at this
    have hk := Nat.mod_add_div n d
    rw [hmod] at hk
    have hlt : d * (n / d) < d * ((N + d - 1 - r0) / d) := by omega
    have hlt' : n / d < (N + d - 1 - r0) / d := (Nat.mul_lt_mul_left hd).mp hlt
    have := (Nat.lt_div_iff_mul_lt hd).mp hlt'
    have : (n / d) * d + d ≤ N + d - 1 - r0 := by
      have h1 : (n / d + 1) * d ≤ (N + d - 1 - r0) / d * d := Nat.mul_le_mul_right d hlt'
      have h2 := Nat.div_mul_le_self (N + d - 1 - r0) d
      nlinarith
    rw [mul_comm] at hk
    omega

/-- The terms of a filtered initial segment stay below the segment end. -/
theorem normal_progression_term_lt (N d r0 i : ℕ) (hd : 0 < d)
    (hi : i < (N + d - 1 - r0) / d) : r0 + d * i < N := by
  have h1 : (i + 1) * d ≤ (N + d - 1 - r0) / d * d := Nat.mul_le_mul_right d hi
  have h2 := Nat.div_mul_le_self (N + d - 1 - r0) d
  have h3 : i * d + d ≤ N + d - 1 - r0 := by nlinarith
  have : d * i = i * d := mul_comm _ _
  omega

/-- A power-saving bound for the centered sums over initial segments of a fixed progression
gives the progression mean. -/
theorem normal_progressionMean_tendsto_of_power (a : ℕ → ℂ) (d : ℕ) [NeZero d] (r : ZMod d)
    (c : ℂ) (C η : ℝ) (hη : 0 < η)
    (hbound : ∀ N : ℕ, 1 ≤ N →
      ‖∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r), (a n - c)‖ ≤
        C * (N : ℝ) ^ (1 - η)) :
    Tendsto (progressionMean a d r) atTop (𝓝 c) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  -- the centered restricted prefix mean tends to zero
  have hcent : Tendsto (prefixMean (progressionRestricted (fun n => a n - c) d r)) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdecay : Tendsto (fun N : ℕ => |C| * (N : ℝ) ^ (-η)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hdecay
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hsum : (∑ n ∈ Finset.range N, progressionRestricted (fun n => a n - c) d r n) =
        ∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r), (a n - c) := by
      rw [Finset.sum_filter]; rfl
    rw [prefixMean, hsum, norm_div, Complex.norm_natCast, div_le_iff₀ hNR]
    calc _ ≤ C * (N : ℝ) ^ (1 - η) := hbound N hN
      _ ≤ |C| * (N : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = |C| * (N : ℝ) ^ (-η) * N := by
        rw [show (1 : ℝ) - η = -η + 1 by ring, Real.rpow_add hNR, Real.rpow_one]; ring
  have hdens : Tendsto (prefixMean (fun n => c * residueIndicator d r n)) atTop
      (𝓝 (c * (d : ℂ)⁻¹)) := by
    have h := (tendsto_progression_density d r).const_mul c
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    rw [prefixMean, ← Finset.mul_sum, mul_div_assoc, ← prefixMean, prefixMean_residueIndicator]
  have hsplit : prefixMean (progressionRestricted a d r) =
      fun N => prefixMean (progressionRestricted (fun n => a n - c) d r) N +
        prefixMean (fun n => c * residueIndicator d r n) N := by
    funext N
    simp only [prefixMean, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    simp only [progressionRestricted, residueIndicator]
    split_ifs <;> ring
  have hlim := progressionMean_tendsto_of_prefix a d r (c * (d : ℂ)⁻¹)
    (by rw [hsplit]; simpa only [zero_add] using hcent.add hdens)
  have hval : c * (d : ℂ)⁻¹ / (d : ℂ)⁻¹ = c := by field_simp
  rwa [hval] at hlim

/-! ### Counting window words without a reset -/

variable {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- The fixed-length window word, as a digit block. -/
theorem normal_fixedWord_eq_ofFn {q : ℕ} (hq : 0 < q) (W y : ℕ) :
    fixedLSDWord hq W y =
      List.ofFn (finFunctionFinEquiv.symm (⟨y % q ^ W, Nat.mod_lt _ (pow_pos hq W)⟩ :
        Fin (q ^ W))) := rfl

/-- A window word that does not avoid the reset word contains it as a factor. -/
theorem normal_reset_factor_of_not_avoids (hq : 2 ≤ q) (W y : ℕ)
    (h : ¬ AvoidsReset F.resetDigits
      (finFunctionFinEquiv.symm (⟨y % q ^ W, Nat.mod_lt _ (pow_pos (by omega) W)⟩ :
        Fin (q ^ W)))) :
    ∃ u v : List (Fin q), fixedLSDWord (q := q) (by omega) W y = u ++ (F.word ++ v) := by
  obtain ⟨u, v, huv⟩ := F.reset_segment_of_not_avoids _ h
  exact ⟨u, v, by rw [normal_fixedWord_eq_ofFn]; exact huv⟩

/-- Paper: proof of `b:automatic-normality` ("At most `q^W(1−q^{−r})^{⌊W/r⌋}` fail"). The
number of `y < q^W` whose window word avoids the reset word has an explicit power saving. -/
theorem normal_card_avoid_le (hq : 2 ≤ q) (W : ℕ) :
    (((Finset.range (q ^ W)).filter fun y => AvoidsReset F.resetDigits
        (finFunctionFinEquiv.symm (⟨y % q ^ W, Nat.mod_lt _ (pow_pos (by omega) W)⟩ :
          Fin (q ^ W)))).card : ℝ) ≤
      Real.exp (((q : ℝ) ^ F.word.length)⁻¹) *
        ((q : ℝ) ^ W) ^ (1 - resetSavingExponent q F.word.length) := by
  have hqpos : 0 < q := by omega
  have hr : 0 < F.word.length := List.length_pos_of_ne_nil F.word_nonempty
  have hcard : ((Finset.range (q ^ W)).filter fun y => AvoidsReset F.resetDigits
        (finFunctionFinEquiv.symm (⟨y % q ^ W, Nat.mod_lt _ (pow_pos hqpos W)⟩ :
          Fin (q ^ W)))).card ≤
      Fintype.card {w : DigitBlock q W // AvoidsReset F.resetDigits w} := by
    rw [Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn
      (fun y => finFunctionFinEquiv.symm (⟨y % q ^ W, Nat.mod_lt _ (pow_pos hqpos W)⟩ :
        Fin (q ^ W))) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hy.2
    · intro y hy y' hy' heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy hy'
      have h1 := congrArg (fun w : DigitBlock q W => (finFunctionFinEquiv w : Fin (q ^ W)).val) heq
      simp only [Equiv.apply_symm_apply] at h1
      rwa [Nat.mod_eq_of_lt hy.1, Nat.mod_eq_of_lt hy'.1] at h1
  have hfrac := avoidsReset_fraction_power_bound hq hr F.resetDigits W
  have hQ : (0 : ℝ) < (q : ℝ) ^ W := by positivity
  rw [div_le_iff₀ hQ] at hfrac
  calc (_ : ℝ) ≤ (Fintype.card {w : DigitBlock q W // AvoidsReset F.resetDigits w} : ℝ) := by
        exact_mod_cast hcard
    _ ≤ _ := hfrac
    _ = _ := by
      rw [show (1 : ℝ) - resetSavingExponent q F.word.length =
        -resetSavingExponent q F.word.length + 1 by ring, Real.rpow_add hQ, Real.rpow_one]
      ring

/-- Paper: proof of `b:automatic-normality`, first paragraph: passing unrestricted tests give
uniform letter frequencies on every fixed infinite progression (via `b:aut-progressions`). -/
theorem normal_progressionLetters_of_tests (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (htests : F.UniformArithmeticTests hq output) : UniformProgressionLetters M hq output := by
  intro d hd residue letter
  have : NeZero d := ⟨hd.ne'⟩
  have : Nonempty A := ⟨letter⟩
  have hq1 : 1 < q := by omega
  have hqpos : 0 < q := by omega
  set test : A → ℂ := fun b => if b = letter then 1 else 0 with htestdef
  have htest : ∀ b, ‖test b‖ ≤ 1 := by
    intro b; simp only [htestdef]; split_ifs <;> norm_num
  obtain ⟨ρ, C, hρ, hC, hprog⟩ := F.automatic_progressions hq output test htest hzero
  set s := resetSavingExponent q F.word.length
  have hr : 0 < F.word.length := List.length_pos_of_ne_nil F.word_nonempty
  have hs : 0 < s := resetSavingExponent_pos hq hr
  set E := Real.exp (((q : ℝ) ^ F.word.length)⁻¹)
  set η := min ρ (min s 1)
  have hη : 0 < η := lt_min hρ (lt_min hs one_pos)
  set m : ℂ := (Fintype.card A : ℂ)⁻¹
  apply normal_progressionMean_tendsto_of_power (fun n => test (M.lsdOutput hq output n)) d residue
    m ((C + 2 * E) * q) η hη
  intro N hN
  set r0 := residue.val
  have hr0 : r0 < d := ZMod.val_lt residue
  have hres : residue = (r0 : ZMod d) := (ZMod.natCast_zmod_val residue).symm
  rw [hres, normal_sum_filter_range_eq _ N d r0 hd hr0]
  set len := (N + d - 1 - r0) / d
  set W := Nat.log q N + 1
  have hNW : N < q ^ W := Nat.lt_pow_succ_log_self hq1 N
  have hWN : q ^ W ≤ q * N := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left q (Nat.pow_log_le_self q (by omega))
  have hinside : ∀ i < len, r0 + d * i < q ^ W :=
    fun i hi => (normal_progression_term_lt N d r0 i hd hi).trans hNW
  have hfirst := hprog W r0 d len hd hinside
  -- the structured part is uniform outside reset-avoiding window words
  set bad := (Finset.range (q ^ W)).filter fun y => AvoidsReset F.resetDigits
    (finFunctionFinEquiv.symm (⟨y % q ^ W, Nat.mod_lt _ (pow_pos hqpos W)⟩ : Fin (q ^ W)))
  have hgood : ∀ y < q ^ W, y ∉ bad →
      (F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq y)).expectation test = m := by
    intro y hy hybad
    have hnot : ¬ AvoidsReset F.resetDigits
        (finFunctionFinEquiv.symm (⟨y % q ^ W, Nat.mod_lt _ (pow_pos hqpos W)⟩ : Fin (q ^ W))) := by
      intro h; exact hybad (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, h⟩)
    obtain ⟨u, v, huv⟩ := normal_reset_factor_of_not_avoids F hq W y hnot
    have hlow : M.MinimalImage (M.image Finset.univ (u ++ (F.word ++ []))) :=
      normal_minimal_of_reset_factor F u []
    have hword : fixedLSDWord (q := q) (by omega) W y = (u ++ (F.word ++ [])) ++ v := by
      rw [huv]; simp
    rw [← F.paddedWordLaw_fixedLSDWord hq output hzero W y hy, hword,
      normal_paddedLaw_eq_test_of_minimal F hq output hzero _ _ hlow, htestdef,
      ← OutputLaw.mass_eq_indicator_expectation]
    have hne : u ++ (F.word ++ []) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_append, List.length_nil] at this
      omega
    rw [htests _ hne hlow _ _ _ letter]
    simp [m]
  have hsecond : ‖∑ i ∈ Finset.range len,
      ((F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq (r0 + d * i))).expectation test -
        m)‖ ≤ 2 * (bad.card : ℝ) := by
    calc _ ≤ ∑ i ∈ Finset.range len,
          ‖(F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq (r0 + d * i))).expectation test -
            m‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ (Finset.range len).filter (fun i => r0 + d * i ∈ bad), (2 : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro i hi
        split_ifs with hbad
        · calc _ ≤ ‖(F.paddedWordLaw hq ⟨0, by omega⟩ output
                (lsdDigits hq (r0 + d * i))).expectation test‖ + ‖m‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by
              apply add_le_add (OutputLaw.norm_expectation_le _ _ 1 htest)
              simp only [m, norm_inv, Complex.norm_natCast]
              exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
            _ = 2 := by norm_num
        · rw [hgood _ (hinside i (Finset.mem_range.mp hi)) hbad, sub_self, norm_zero]
      _ = 2 * (((Finset.range len).filter (fun i => r0 + d * i ∈ bad)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (bad.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hinj : ((Finset.range len).filter (fun i => r0 + d * i ∈ bad)).card ≤ bad.card := by
          apply Finset.card_le_card_of_injOn (fun i => r0 + d * i)
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i _ j _ hij
            have : d * i = d * j := by simpa using hij
            exact Nat.eq_of_mul_eq_mul_left hd this
        exact_mod_cast hinj
  have hbadcard := normal_card_avoid_le F hq W
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) ^ W := one_le_pow₀ (by exact_mod_cast hq1.le)
  have hQ : ((q : ℝ) ^ W) ≤ q * N := by exact_mod_cast hWN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow1 : ((q : ℝ) ^ W) ^ (1 - ρ) ≤ ((q : ℝ) ^ W) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [min_le_left ρ (min s 1)])
  have hpow2 : ((q : ℝ) ^ W) ^ (1 - s) ≤ ((q : ℝ) ^ W) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hQ1
      (by linarith [min_le_right ρ (min s 1), min_le_left s 1])
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hpow3 : ((q : ℝ) ^ W) ^ (1 - η) ≤ (q : ℝ) * (N : ℝ) ^ (1 - η) := by
    calc ((q : ℝ) ^ W) ^ (1 - η) ≤ ((q : ℝ) * N) ^ (1 - η) :=
          Real.rpow_le_rpow (by positivity) hQ (by linarith)
      _ = (q : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (q : ℝ) * (N : ℝ) ^ (1 - η) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (q : ℝ) ^ (1 - η) ≤ (q : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1.le) (by linarith)
          _ = q := Real.rpow_one _
  have hsplit : (∑ i ∈ Finset.range len, (test (M.lsdOutput hq output (r0 + d * i)) - m)) =
      (∑ i ∈ Finset.range len, (test (M.lsdOutput hq output (r0 + d * i)) -
        (F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq (r0 + d * i))).expectation test)) +
      ∑ i ∈ Finset.range len,
        ((F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq (r0 + d * i))).expectation test -
          m) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hsplit]
  have hE : 0 ≤ E := (Real.exp_pos _).le
  calc _ ≤ C * ((q : ℝ) ^ W) ^ (1 - ρ) + 2 * (bad.card : ℝ) :=
        (norm_add_le _ _).trans (add_le_add hfirst hsecond)
    _ ≤ C * ((q : ℝ) ^ W) ^ (1 - η) + 2 * (E * ((q : ℝ) ^ W) ^ (1 - η)) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hpow1 hC.le)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hbadcard.trans (mul_le_mul_of_nonneg_left hpow2 hE)
    _ = (C + 2 * E) * ((q : ℝ) ^ W) ^ (1 - η) := by ring
    _ ≤ (C + 2 * E) * ((q : ℝ) * (N : ℝ) ^ (1 - η)) :=
        mul_le_mul_of_nonneg_left hpow3 (by positivity)
    _ = (C + 2 * E) * q * (N : ℝ) ^ (1 - η) := by ring

/-- Paper: `b:automatic-normality`, "The unrestricted tests are equivalent to uniform letter
frequencies in the original sequence on every fixed infinite progression." -/
theorem normTestsLetters_holds : NormTestsLettersStatement := by
  intro q hq S A _ _ _ M F output hzero
  exact ⟨normal_progressionLetters_of_tests F hq output hzero,
    F.uniformArithmeticTests_of_uniformProgressionLetters hq output hzero⟩

end GelfondSarnak.AutomaticOrbits
