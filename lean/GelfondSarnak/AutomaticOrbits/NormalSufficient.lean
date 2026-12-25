import GelfondSarnak.AutomaticOrbits.NormalSufficientCount
import GelfondSarnak.AutomataComparison.PowerComparison

/-!
# The positive direction of the normality criterion with rates

Paper: proof of `b:automatic-normality`, sufficiency: "On every remaining input the actual
test is required and its law is uniform. Apply Theorem `b:aut-comparison`. The exceptional
integer count also bounds exceptional prime starts; a factor `log N` is absorbed by reducing the
exponent. This proves both positive word formulas."

`b:aut-comparison` is `AutomataComparison.allInputs_automaticComparisonConclusion` (proved,
unconditional). The exceptional count is `normal_bad_starts_count` (hypothesis: the
`Supplements.PowerPhaseCylindersStatement`).

Main result: `normSufficient_of : Supplements.PowerPhaseCylindersStatement → NormSufficientStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.Targets
open scoped BigOperators

variable {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- The product of the structured one-letter probabilities of a word at a start. -/
def normalProductMass (hq : 2 ≤ q) (output : S → A) (input : AdmissibleInput) {l : ℕ}
    (word : Fin l → A) (n : ℕ) : ℝ :=
  ∏ j : Fin l, (F.paddedWordLaw hq ⟨0, by omega⟩ output
    (lsdDigits hq (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat)).mass (word j)

theorem normalProductMass_bounds (hq : 2 ≤ q) (output : S → A) (input : AdmissibleInput)
    {l : ℕ} (word : Fin l → A) (n : ℕ) :
    0 ≤ normalProductMass F hq output input word n ∧
      normalProductMass F hq output input word n ≤ 1 := by
  unfold normalProductMass
  exact ⟨Finset.prod_nonneg fun j _ => OutputLaw.nonnegative _ _,
    Finset.prod_le_one₀ (fun j _ => OutputLaw.nonnegative _ _)
      (fun j _ => OutputLaw.mass_le_one _ _)⟩

/-- Paper: `b:aut-comparison`, "each word count has main term the sum of the corresponding
products of one-letter measures". The exact decomposition of the word discrepancy into the
comparison sum, the deviation of the product of one-letter laws from the uniform density, and
the bounded initial omission. -/
theorem normal_count_discrepancy_eq (hq : 2 ≤ q) (input : AdmissibleInput) (output : S → A)
    {l : ℕ} (word : Fin l → A) (N : ℕ) (primeStarts : Bool) :
    (automaticWordCount (M := M) hq input output word N primeStarts : ℂ) -
        (mainBaseline N primeStarts : ℂ) * (uniformWordDensity A l : ℂ) =
      (∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight primeStarts).value n : ℂ) *
        (2 * automaticWordComparisonSequence F hq input output word n)) +
      (∑ n ∈ Finset.Icc 1 N, automaticWordWeight input l primeStarts n *
        ((normalProductMass F hq output input word n : ℂ) - (uniformWordDensity A l : ℂ))) +
      ((∑ n ∈ Finset.Icc 1 N, automaticWordWeight input l primeStarts n) -
        (mainBaseline N primeStarts : ℂ)) * (uniformWordDensity A l : ℂ) := by
  have hterm (n : ℕ) : ((mainSamplingWeight primeStarts).value n : ℂ) *
      (2 * automaticWordComparisonSequence F hq input output word n) =
      automaticWordWeight input l primeStarts n *
        ((if automaticWordMatches (M := M) hq input output word n then 1 else 0) -
          (normalProductMass F hq output input word n : ℂ)) := by
    by_cases hdefined : automaticWordDefined input l n
    · have h := twice_automaticComparisonSequence
        (S := fun _ : Fin l => S) (fun _ => F) hq input (fun j => j.val)
        (fun j => letterIndicator output (word j)) n hdefined
      rw [prod_lsd_letterIndicator] at h
      have hprod : (∏ j : Fin l, (F.paddedWordLaw hq ⟨0, by omega⟩ (fun state : S => state)
          (lsdDigits hq (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat)).expectation
            (letterIndicator output (word j))) =
          (normalProductMass F hq output input word n : ℂ) := by
        rw [normalProductMass, Complex.ofReal_prod]
        apply Finset.prod_congr rfl
        intro j _
        exact stateLaw_letterIndicator F hq _ output _ (word j)
      rw [hprod] at h
      simp only [automaticWordComparisonSequence, automaticWordWeight, if_pos hdefined]
      rw [h]
    · have hraw : ¬ ∀ j : Fin l,
          0 ≤ Int.floor (input.eval ((n + j.val : ℕ) : ℝ)) := hdefined
      rw [automaticWordComparisonSequence, automaticComparisonSequence, if_neg hraw,
        automaticWordWeight, if_neg hdefined]
      simp only [mul_zero, zero_mul]
  rw [automaticWordCount_eq_sum]
  simp_rw [hterm]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, ← Finset.sum_mul]
  ring

/-- Paper: `b:automatic-normality`, positive direction with rates. -/
theorem normSufficient_of (hcyl : Supplements.PowerPhaseCylindersStatement) :
    NormSufficientStatement := by
  intro q hq S A _ _ _ M F output hcard hzero input htests l
  have hApos : 0 < Fintype.card A := by omega
  have : Nonempty A := Fintype.card_pos_iff.mp hApos
  obtain ⟨ηE, CE, hηE, hηE1, hCE, hbad⟩ :=
    normal_bad_starts_count F hcyl hq output hzero input htests l
  have hcomparison : ∀ word : Fin l → A,
      AutomaticComparisonConclusion (automaticWordComparisonSequence F hq input output word) 0 := by
    intro word
    have hz : ∀ (j : Fin l) (state : S),
        letterIndicator output (word j) (M.step ⟨0, by omega⟩ state) =
          letterIndicator output (word j) state := by
      intro j state
      unfold letterIndicator
      rw [hzero]
    exact AutomataComparison.allInputs_automaticComparisonConclusion
      (S := fun _ : Fin l => S) (fun _ => F) hq input
      (fun j => j.val) (fun _ _ h => Fin.ext h)
      (fun j => letterIndicator output (word j))
      (fun j state => norm_letterIndicator_le_one output (word j) state)
      hz 0
  choose saving constant cutoff hsaving hconstant hcutoff hcmp using hcomparison
  obtain ⟨s₁, C₁, hs₁, hC₁, hcommon⟩ :=
    exists_finite_positive_uniform_bounds saving constant hsaving hconstant
  obtain ⟨start, hstart⟩ := input.eventually_nonnegative
  set s₀ := min s₁ ηE
  have hs₀ : 0 < s₀ := lt_min hs₁ hηE
  set C₀ := C₁ + CE + 1
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨η, C, hη, hC, henvelope⟩ := eventually_envelope_power_saving
    C₀ 0 s₀ start hC₀ hs₀ (Nat.cast_nonneg _)
  have henvelopeNat := (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually henvelope
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (henvelopeNat.and (eventually_ge_atTop ((Finset.univ : Finset (Fin l → A)).sup cutoff)))
  set T := max 3 T₀
  have hT3 : 3 ≤ T := le_max_left _ _
  have hTR : (3 : ℝ) ≤ T := by exact_mod_cast hT3
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  set C' := max C ((T : ℝ) * (Real.log T + 1))
  set η' := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'1 : η' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hC'C : C ≤ C' := le_max_left _ _
  have hC'T : (T : ℝ) * (Real.log T + 1) ≤ C' := le_max_right _ _
  have hC'pos : 0 < C' := lt_of_lt_of_le hC hC'C
  refine ⟨η', C', hη', ?_⟩
  intro N hN word
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - η') := Real.one_le_rpow hN1 (by linarith)
  have hdens := uniformWordDensity_bounds A l
  -- the real discrepancy is the norm of the complex one
  have hreal (b : Bool) :
      |(automaticWordCount (M := M) hq input output word N b : ℝ) -
          (mainBaseline N b : ℝ) * uniformWordDensity A l| =
        ‖(automaticWordCount (M := M) hq input output word N b : ℂ) -
          (mainBaseline N b : ℂ) * (uniformWordDensity A l : ℂ)‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hbaseline (b : Bool) : (mainBaseline N b : ℝ) ≤ N := by
    cases b
    · simp [mainBaseline]
    · simp only [mainBaseline, ite_true, primeCount]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hcountN (b : Bool) : (automaticWordCount (M := M) hq input output word N b : ℝ) ≤ N := by
    unfold automaticWordCount
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  -- the trivial bound
  have htrivial (b : Bool) :
      |(automaticWordCount (M := M) hq input output word N b : ℝ) -
          (mainBaseline N b : ℝ) * uniformWordDensity A l| ≤ N := by
    have h1 : 0 ≤ (automaticWordCount (M := M) hq input output word N b : ℝ) := by positivity
    have h2 : 0 ≤ (mainBaseline N b : ℝ) * uniformWordDensity A l :=
      mul_nonneg (by positivity) hdens.1
    have h3 : (mainBaseline N b : ℝ) * uniformWordDensity A l ≤ N :=
      (mul_le_of_le_one_right (by positivity) hdens.2).trans (hbaseline b)
    rw [abs_le]; constructor <;> linarith [hcountN b]
  -- the large-`N` bound
  have hlarge (hNT : T ≤ N) (b : Bool) :
      |(automaticWordCount (M := M) hq input output word N b : ℝ) -
          (mainBaseline N b : ℝ) * uniformWordDensity A l| ≤
        C * (N : ℝ) ^ (1 - η) / Real.log N := by
    obtain ⟨⟨_, hlog1, henv⟩, hcut⟩ := hT₀ N (le_trans (le_max_right _ _) hNT)
    have hwordCut : cutoff word ≤ N := (Finset.le_sup (Finset.mem_univ word)).trans hcut
    have hNpos : (0 : ℝ) < N := by linarith
    have hfactor : C₀ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ (0 : ℝ) *
        Real.exp (-s₀ * Real.log (N : ℝ)) = C₀ * (N : ℝ) ^ (1 - s₀) := by
      have hexp : Real.exp (-s₀ * Real.log (N : ℝ)) = (N : ℝ) ^ (-s₀) := by
        rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
      rw [Real.rpow_zero, mul_one, hexp,
        show 1 - s₀ = 1 + (-s₀) by ring, Real.rpow_add hNpos, Real.rpow_one]
      ring
    rw [hfactor] at henv
    -- first term: the comparison
    have hA1 : ‖∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
        (2 * automaticWordComparisonSequence F hq input output word n)‖ ≤
        C₁ * (N : ℝ) ^ (1 - s₁) := by
      have h := hcmp word N hwordCut 0 (by simp) (positivePrefixCut N) (mainSamplingWeight b)
      rw [positivePrefixCut_indices] at h
      simp only [Polynomial.eval_zero, e_zero, mul_one, Real.rpow_eq_pow] at h
      have hden : 1 ≤ (if mainSamplingWeight b = ArithmeticWeight.prime then
          Real.log (N : ℝ) else 1) := by split_ifs <;> linarith
      have hdenPos : 0 < (if mainSamplingWeight b = ArithmeticWeight.prime then
          Real.log (N : ℝ) else 1) := by linarith
      calc _ ≤ constant word * (N : ℝ) ^ (1 - saving word) /
            (if mainSamplingWeight b = ArithmeticWeight.prime then Real.log (N : ℝ) else 1) := h
        _ ≤ constant word * (N : ℝ) ^ (1 - saving word) := by
          apply (div_le_iff₀ hdenPos).mpr
          exact le_mul_of_one_le_right
            (mul_nonneg (hconstant word).le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hden
        _ ≤ _ := mul_le_mul (hcommon word).2
          (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(hcommon word).1]))
          (by positivity) hC₁.le
    -- second term: the exceptional starts
    have hA2 : ‖∑ n ∈ Finset.Icc 1 N, automaticWordWeight input l b n *
        ((normalProductMass F hq output input word n : ℂ) - (uniformWordDensity A l : ℂ))‖ ≤
        CE * (N : ℝ) ^ (1 - ηE) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Finset.Icc 1 N, ‖automaticWordWeight input l b n *
          ((normalProductMass F hq output input word n : ℂ) - (uniformWordDensity A l : ℂ))‖ ≤
          if (∃ j : Fin l, NormalBadStart F hq output input j n) then 1 else 0 := by
        intro n _
        by_cases hdef : automaticWordDefined input l n
        · by_cases hbadn : ∃ j : Fin l, NormalBadStart F hq output input j n
          · rw [if_pos hbadn, norm_mul]
            have hw : ‖automaticWordWeight input l b n‖ ≤ 1 := by
              unfold automaticWordWeight
              rw [if_pos hdef]
              simpa using mainSamplingWeight_norm_le_one b n
            have hP := normalProductMass_bounds F hq output input word n
            have hd : ‖(normalProductMass F hq output input word n : ℂ) -
                (uniformWordDensity A l : ℂ)‖ ≤ 1 := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
              constructor <;> linarith [hdens.1, hdens.2]
            calc _ ≤ 1 * 1 := mul_le_mul hw hd (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          · rw [if_neg hbadn]
            push Not at hbadn
            have hP : normalProductMass F hq output input word n = uniformWordDensity A l := by
              unfold normalProductMass uniformWordDensity
              have hj : ∀ j : Fin l, (F.paddedWordLaw hq ⟨0, by omega⟩ output
                  (lsdDigits hq (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat)).mass
                    (word j) = (Fintype.card A : ℝ)⁻¹ := by
                intro j
                have hnb := hbadn j
                unfold NormalBadStart at hnb
                push Not at hnb
                exact hnb (hdef j) (word j)
              simp only [hj, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
            rw [hP, sub_self, mul_zero, norm_zero]
        · have : automaticWordWeight input l b n = 0 := by
            unfold automaticWordWeight; rw [if_neg hdef]
          rw [this, zero_mul, norm_zero]
          split_ifs <;> norm_num
      calc _ ≤ ∑ n ∈ Finset.Icc 1 N,
            (if (∃ j : Fin l, NormalBadStart F hq output input j n) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hterm
        _ = ((((Finset.Icc 1 N).filter (fun n => ∃ j : Fin l,
              NormalBadStart F hq output input j n)).card : ℝ)) := by
          rw [Finset.sum_boole]
        _ ≤ _ := hbad N (by omega)
    -- third term: the initial omission
    have hA3 : ‖((∑ n ∈ Finset.Icc 1 N, automaticWordWeight input l b n) -
        (mainBaseline N b : ℂ)) * (uniformWordDensity A l : ℂ)‖ ≤ start := by
      have hinitial := automaticWordWeight_sum_error input l start hstart N b
      have hnd : ‖(uniformWordDensity A l : ℂ)‖ ≤ 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdens.1] using hdens.2
      rw [norm_mul]
      simpa only [mul_one] using mul_le_mul hinitial hnd (norm_nonneg _) (Nat.cast_nonneg start)
    rw [hreal b, normal_count_discrepancy_eq F hq input output word N b]
    refine norm_add₃_le.trans ?_
    refine le_trans ?_ henv
    have hp1 : (N : ℝ) ^ (1 - s₁) ≤ (N : ℝ) ^ (1 - s₀) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left s₁ ηE])
    have hp2 : (N : ℝ) ^ (1 - ηE) ≤ (N : ℝ) ^ (1 - s₀) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right s₁ ηE])
    have hpos : 0 ≤ (N : ℝ) ^ (1 - s₀) := by positivity
    calc _ ≤ C₁ * (N : ℝ) ^ (1 - s₁) + CE * (N : ℝ) ^ (1 - ηE) + (start : ℝ) :=
          add_le_add (add_le_add hA1 hA2) hA3
      _ ≤ C₁ * (N : ℝ) ^ (1 - s₀) + CE * (N : ℝ) ^ (1 - s₀) + (start : ℝ) := by
          gcongr
      _ ≤ C₀ * (N : ℝ) ^ (1 - s₀) + start := by
          simp only [C₀]; nlinarith
  -- conclusion
  have hpowle : (N : ℝ) ^ (1 - η) ≤ (N : ℝ) ^ (1 - η') :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  by_cases hNT : T ≤ N
  · have hlog1 : 1 ≤ Real.log (N : ℝ) := (hT₀ N (le_trans (le_max_right _ _) hNT)).1.2.1
    have hstep : C * (N : ℝ) ^ (1 - η) / Real.log N ≤ C' * (N : ℝ) ^ (1 - η') / Real.log N :=
      div_le_div_of_nonneg_right (mul_le_mul hC'C hpowle (by positivity) hC'pos.le) hlogN.le
    constructor
    · have h := (hlarge hNT false).trans hstep
      simp only [mainBaseline, Bool.false_eq_true, ite_false] at h
      refine h.trans ?_
      rw [div_le_iff₀ hlogN]
      exact le_mul_of_one_le_right (by positivity) hlog1
    · have h := (hlarge hNT true).trans hstep
      simpa only [mainBaseline, ite_true] using h
  · push Not at hNT
    have hNT' : (N : ℝ) ≤ T := by exact_mod_cast hNT.le
    have hlogNT : Real.log (N : ℝ) ≤ Real.log T := Real.log_le_log (by linarith) hNT'
    have hT1 : (T : ℝ) ≤ C' := by
      refine le_trans ?_ hC'T
      exact le_mul_of_one_le_right (by positivity) (by linarith [hlogT.le])
    constructor
    · have h := htrivial false
      simp only [mainBaseline, Bool.false_eq_true, ite_false] at h
      calc _ ≤ (N : ℝ) := h
        _ ≤ T := hNT'
        _ ≤ C' := hT1
        _ ≤ C' * (N : ℝ) ^ (1 - η') := le_mul_of_one_le_right hC'pos.le hNpow
    · have h := htrivial true
      simp only [mainBaseline, ite_true] at h
      refine h.trans (hNT'.trans ?_)
      rw [le_div_iff₀ hlogN]
      calc (T : ℝ) * Real.log N ≤ T * (Real.log T + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ C' := hC'T
        _ ≤ C' * (N : ℝ) ^ (1 - η') := le_mul_of_one_le_right hC'pos.le hNpow

end GelfondSarnak.AutomaticOrbits
