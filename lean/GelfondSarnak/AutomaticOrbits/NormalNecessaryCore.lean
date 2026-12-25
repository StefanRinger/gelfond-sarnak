import GelfondSarnak.AutomaticOrbits.NormalSufficient
import GelfondSarnak.AutomaticOrbits.NormalBias
import GelfondSarnak.Arithmetic.PrimeBounds

/-!
# Necessity of the tests, the probabilistic core

Paper: proof of `b:automatic-normality`, last paragraph: "Fix such an `l` with uniform
probability less than `γ/8`. Summing the comparison over its finitely many words yields a
positive lower proportion at least `γ/4` on the chosen scales, contradicting either asserted
uniform word law."

`NormalBiasedStarts` is the input of that paragraph: a fixed positive proportion `γ` of the starts
(integers, or primes), on infinitely many scales `N`, carries the law `law` on all positions of
some set `I` from a polynomially small family of position sets, each of size `≥ l/T`.
`normal_not_wordsNormal_of_biased` derives the contradiction with
`AutomataComparison.allInputs_automaticComparisonConclusion` (`b:aut-comparison`) and the
exponential tails of `NormalBias`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.Targets
open scoped BigOperators

variable {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- The structured one-letter law of the start `n` at position `j`. -/
def normalPositionLaw (hq : 2 ≤ q) (output : S → A) (input : AdmissibleInput) (n j : ℕ) :
    OutputLaw A :=
  F.paddedWordLaw hq ⟨0, by omega⟩ output
    (lsdDigits hq (Int.floor (input.eval ((n + j : ℕ) : ℝ))).toNat)

/-- At the start `n`, every position of `I` carries the law `law`. -/
def NormalLawOn (hq : 2 ≤ q) (output : S → A) (input : AdmissibleInput) {l : ℕ}
    (law : OutputLaw A) (I : Finset (Fin l)) (n : ℕ) : Prop :=
  ∀ j ∈ I, normalPositionLaw F hq output input n j.val = law

/-- Paper: proof of `b:automatic-normality`, necessity. A positive proportion `γ` of the starts
(primes if `b`), on infinitely many `N`, has the law `law` on all positions of some `I` from a
family of at most `K (l+1)^E` sets of size at least `l/T`, for every large word length `l`. -/
def NormalBiasedStarts (hq : 2 ≤ q) (output : S → A) (input : AdmissibleInput) (b : Bool)
    (law : OutputLaw A) : Prop :=
  ∃ (γ T K : ℝ) (E l₀ : ℕ), 0 < γ ∧ 0 < T ∧ ∀ l : ℕ, l₀ ≤ l →
    ∃ 𝓘 : Finset (Finset (Fin l)),
      (𝓘.card : ℝ) ≤ K * ((l : ℝ) + 1) ^ E ∧ (∀ I ∈ 𝓘, (l : ℝ) ≤ T * (I.card : ℝ)) ∧
      ∃ᶠ N : ℕ in atTop, γ * (mainBaseline N b : ℝ) ≤
        ((((Finset.Icc 1 N).filter fun n => (b = true → Nat.Prime n) ∧
          automaticWordDefined input l n ∧
            ∃ I ∈ 𝓘, NormalLawOn F hq output input law I n).card : ℕ) : ℝ)

/-- The comparison theorem `b:aut-comparison` for one output word, with both main weights. -/
theorem normal_comparison_bound (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s : S, output (M.step ⟨0, by omega⟩ s) = output s)
    (input : AdmissibleInput) {l : ℕ} (word : Fin l → A) :
    ∃ (s C : ℝ) (N₀ : ℕ), 0 < s ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ b : Bool,
      ‖∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
          (2 * automaticWordComparisonSequence F hq input output word n)‖ ≤
        C * (N : ℝ) ^ (1 - s) / (if b then Real.log (N : ℝ) else 1) := by
  have hz : ∀ (j : Fin l) (state : S),
      letterIndicator output (word j) (M.step ⟨0, by omega⟩ state) =
        letterIndicator output (word j) state := by
    intro j state
    unfold letterIndicator
    rw [hzero]
  obtain ⟨s, C, N₀, hs, hC, _, hcmp⟩ := AutomataComparison.allInputs_automaticComparisonConclusion
    (S := fun _ : Fin l => S) (fun _ => F) hq input
    (fun j => j.val) (fun _ _ h => Fin.ext h)
    (fun j => letterIndicator output (word j))
    (fun j state => norm_letterIndicator_le_one output (word j) state)
    hz 0
  refine ⟨s, C, N₀, hs, hC, fun N hN b => ?_⟩
  have h := hcmp N hN 0 (by simp) (positivePrefixCut N) (mainSamplingWeight b)
  rw [positivePrefixCut_indices] at h
  simp only [Polynomial.eval_zero, e_zero, mul_one, Real.rpow_eq_pow] at h
  have hif : (if mainSamplingWeight b = ArithmeticWeight.prime then Real.log (N : ℝ) else 1) =
      (if b then Real.log (N : ℝ) else 1) := by
    cases b <;> simp [mainSamplingWeight]
  rw [hif] at h
  exact h

/-- The comparison sums are negligible against the main baseline. -/
theorem normal_comparison_negligible (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s : S, output (M.step ⟨0, by omega⟩ s) = output s)
    (input : AdmissibleInput) {l : ℕ} (word : Fin l → A) (b : Bool) :
    Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
        (2 * automaticWordComparisonSequence F hq input output word n)‖ /
          (mainBaseline N b : ℝ)) atTop (𝓝 0) := by
  obtain ⟨s, C, N₀, hs, hC, hbound⟩ := normal_comparison_bound F hq output hzero input word
  have hpow : Tendsto (fun N : ℕ => (3 / Real.log 2 + 1) * C * (N : ℝ) ^ (-s)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul ((3 / Real.log 2 + 1) * C)
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hpow
  filter_upwards [eventually_ge_atTop (max N₀ 3)] with N hN
  have hN₀ : N₀ ≤ N := le_of_max_le_left hN
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsplit : (N : ℝ) ^ (1 - s) = (N : ℝ) * (N : ℝ) ^ (-s) := by
    rw [show 1 - s = 1 + (-s) by ring, Real.rpow_add hNpos, Real.rpow_one]
  have hb := hbound N hN₀ b
  have hpowpos : 0 < (N : ℝ) ^ (-s) := Real.rpow_pos_of_pos hNpos _
  cases b
  · simp only [mainBaseline, Bool.false_eq_true, ite_false, div_one] at hb ⊢
    rw [div_le_iff₀ hNpos]
    calc _ ≤ C * (N : ℝ) ^ (1 - s) := hb
      _ = C * (N : ℝ) ^ (-s) * N := by rw [hsplit]; ring
      _ ≤ (3 / Real.log 2 + 1) * C * (N : ℝ) ^ (-s) * N := by
          have : (1 : ℝ) ≤ 3 / Real.log 2 + 1 := by
            have : 0 ≤ 3 / Real.log 2 := by positivity
            linarith
          have h0 : 0 ≤ C * (N : ℝ) ^ (-s) * N := by positivity
          nlinarith
  · simp only [mainBaseline, ite_true] at hb ⊢
    have hπ := Arithmetic.primeCount_lower N hN3
    have hπpos : 0 < (primeCount N : ℝ) :=
      lt_of_lt_of_le (by positivity) hπ
    rw [div_le_iff₀ hπpos]
    calc _ ≤ C * (N : ℝ) ^ (1 - s) / Real.log N := hb
      _ = (3 / Real.log 2) * C * (N : ℝ) ^ (-s) * ((Real.log 2 / 3) * (N : ℝ) / Real.log N) := by
          rw [hsplit]; field_simp
      _ ≤ (3 / Real.log 2) * C * (N : ℝ) ^ (-s) * (primeCount N : ℝ) :=
          mul_le_mul_of_nonneg_left hπ (by positivity)
      _ ≤ (3 / Real.log 2 + 1) * C * (N : ℝ) ^ (-s) * (primeCount N : ℝ) := by
          have h0 : 0 ≤ C * (N : ℝ) ^ (-s) * (primeCount N : ℝ) := by positivity
          nlinarith

/-- The defined sampling weight as a real indicator. -/
theorem normal_automaticWordWeight_eq (input : AdmissibleInput) (l : ℕ) (b : Bool) (n : ℕ)
    (hn : 1 ≤ n) :
    automaticWordWeight input l b n =
      (((if (b = true → Nat.Prime n) ∧ automaticWordDefined input l n then 1 else 0 : ℝ)) : ℂ) := by
  unfold automaticWordWeight
  by_cases hdef : automaticWordDefined input l n
  · rw [if_pos hdef]
    cases b
    · simp [mainSamplingWeight, ArithmeticWeight.value, hdef, show n ≠ 0 by omega]
    · by_cases hp : Nat.Prime n
      · simp [mainSamplingWeight, ArithmeticWeight.value, hdef, hp]
      · simp [mainSamplingWeight, ArithmeticWeight.value, hdef, hp]
  · rw [if_neg hdef]
    simp [hdef]

/-- The count identity: word count = comparison sum + sum of product probabilities. -/
theorem normal_count_eq (hq : 2 ≤ q) (input : AdmissibleInput) (output : S → A)
    {l : ℕ} (word : Fin l → A) (N : ℕ) (b : Bool) :
    (automaticWordCount (M := M) hq input output word N b : ℂ) =
      (∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
        (2 * automaticWordComparisonSequence F hq input output word n)) +
      ∑ n ∈ Finset.Icc 1 N, automaticWordWeight input l b n *
        (normalProductMass F hq output input word n : ℂ) := by
  have h := normal_count_discrepancy_eq F hq input output word N b
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  linear_combination h

/-- Paper: proof of `b:automatic-normality`, necessity, last paragraph. A biased proportion of
starts for a law whose letter `a` has probability `≠ 1/m` contradicts the uniform word law. -/
theorem normal_not_wordsNormal_of_biased (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s : S, output (M.step ⟨0, by omega⟩ s) = output s)
    (input : AdmissibleInput) (b : Bool) (law : OutputLaw A) (a : A)
    (ha : law.mass a ≠ (Fintype.card A : ℝ)⁻¹)
    (hbias : NormalBiasedStarts F hq output input b law) :
    ¬ AutWordsNormal M hq input output b := by
  intro hnormal
  have : Nonempty A := ⟨a⟩
  have hcardpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hcard1 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  set ε := |law.mass a - (Fintype.card A : ℝ)⁻¹| / 3 with hεdef
  have hε : 0 < ε := by
    have : 0 < |law.mass a - (Fintype.card A : ℝ)⁻¹| := abs_pos.mpr (sub_ne_zero.mpr ha)
    positivity
  have hmass0 := law.nonnegative a
  have hmass1 := law.mass_le_one a
  have hinv0 : 0 < (Fintype.card A : ℝ)⁻¹ := inv_pos.mpr hcardpos
  have hinv1 : (Fintype.card A : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcard1
  have hε2 : 2 * ε ≤ 1 := by
    have : |law.mass a - (Fintype.card A : ℝ)⁻¹| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [hεdef]; linarith
  have hε1 : ε ≤ 1 := by linarith
  have hgap : 3 * ε ≤ |law.mass a - (Fintype.card A : ℝ)⁻¹| := by rw [hεdef]; linarith
  obtain ⟨γ, T, K, E, l₀, hγ, hT, hfamily⟩ := hbias
  -- choice of the word length
  set c := ε ^ 2 / T / 4 with hc
  have hcpos : 0 < c := by positivity
  have hsmall : ∀ᶠ l : ℕ in atTop,
      K * ((l : ℝ) + 1) ^ E * (2 * Real.exp (-(ε ^ 2 * ((l : ℝ) / T)) / 4)) < γ / 8 := by
    have hlim : Tendsto (fun l : ℕ => (2 * K * Real.exp c / c ^ E) *
        ((c * ((l : ℝ) + 1)) ^ E * Real.exp (-(c * ((l : ℝ) + 1))))) atTop (𝓝 0) := by
      have hx : Tendsto (fun l : ℕ => c * ((l : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hcpos
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero E).comp hx
      simpa using h.const_mul (2 * K * Real.exp c / c ^ E)
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < γ / 8))] with l hl
    convert hl using 1
    have hexp : Real.exp (-(ε ^ 2 * ((l : ℝ) / T)) / 4) =
        Real.exp c * Real.exp (-(c * ((l : ℝ) + 1))) := by
      rw [← Real.exp_add]; congr 1; rw [hc]; ring
    rw [hexp, mul_pow]
    field_simp
  have hhalf : ∀ᶠ l : ℕ in atTop, 2 * Real.exp (-(ε ^ 2 * ((l : ℝ) / T))) ≤ 1 / 2 := by
    have hlim : Tendsto (fun l : ℕ => 2 * Real.exp (-(ε ^ 2 / T * (l : ℝ)))) atTop (𝓝 0) := by
      have hx : Tendsto (fun l : ℕ => ε ^ 2 / T * (l : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hx
      simpa using h.const_mul 2
    filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with l hl
    convert hl using 3
    ring
  obtain ⟨l, hl₀, hlsmall, hlhalf⟩ := ((eventually_ge_atTop l₀).and (hsmall.and hhalf)).exists
  obtain ⟨𝓘, h𝓘card, h𝓘size, hfreq⟩ := hfamily l hl₀
  set 𝓔 := normalBiasEvent 𝓘 a ε with h𝓔
  -- the uniform probability of the bias event
  have huniform : (𝓔.card : ℝ) * uniformWordDensity A l < γ / 8 := by
    have hprob := normal_uniform_bias_sum_le 𝓘 a ε hε hε1 ((l : ℝ) / T)
      (fun I hI => by
        have := h𝓘size I hI
        rw [div_le_iff₀ hT]; linarith)
    have heq : ∑ w ∈ 𝓔, ∏ j : Fin l, (normalUniformLaw A).mass (w j) =
        (𝓔.card : ℝ) * uniformWordDensity A l := by
      have hmass : ∀ word : Fin l → A,
          ∏ j : Fin l, (normalUniformLaw A).mass (word j) = uniformWordDensity A l := by
        intro word
        simp only [normalUniformLaw_mass, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          uniformWordDensity, inv_pow]
      rw [Finset.sum_congr rfl (fun w _ => hmass w), Finset.sum_const, nsmul_eq_mul]
    rw [← heq]
    refine lt_of_le_of_lt (hprob.trans ?_) hlsmall
    exact mul_le_mul_of_nonneg_right h𝓘card (by positivity)
  -- the upper limit
  set upper : ℕ → ℝ := fun N =>
    (∑ w ∈ 𝓔, (automaticWordCount (M := M) hq input output w N b : ℝ) +
      ∑ w ∈ 𝓔, ‖∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
        (2 * automaticWordComparisonSequence F hq input output w n)‖) /
      (mainBaseline N b : ℝ) with hupper
  have hupperLim : Tendsto upper atTop (𝓝 ((𝓔.card : ℝ) * uniformWordDensity A l)) := by
    have h1 : Tendsto (fun N : ℕ => ∑ w ∈ 𝓔,
        (automaticWordCount (M := M) hq input output w N b : ℝ) / (mainBaseline N b : ℝ))
        atTop (𝓝 (∑ _w ∈ 𝓔, uniformWordDensity A l)) := by
      apply tendsto_finset_sum
      intro w _
      have h := hnormal l w
      convert h using 2 with N
      cases b <;> simp [mainBaseline]
    have h2 : Tendsto (fun N : ℕ => ∑ w ∈ 𝓔,
        ‖∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
          (2 * automaticWordComparisonSequence F hq input output w n)‖ /
          (mainBaseline N b : ℝ)) atTop (𝓝 (∑ _w ∈ 𝓔, (0 : ℝ))) :=
      tendsto_finset_sum _ fun w _ => normal_comparison_negligible F hq output hzero input w b
    have h3 := h1.add h2
    simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero] at h3
    convert h3 using 1
    funext N
    rw [hupper]
    simp only [add_div, Finset.sum_div]
  have hev : ∀ᶠ N : ℕ in atTop, upper N < γ / 2 ∧ 0 < (mainBaseline N b : ℝ) := by
    have hlt : (𝓔.card : ℝ) * uniformWordDensity A l < γ / 2 := by linarith
    filter_upwards [hupperLim.eventually (gt_mem_nhds hlt), eventually_ge_atTop 3] with N hN hN3
    refine ⟨hN, ?_⟩
    cases b
    · simp only [mainBaseline, Bool.false_eq_true, ite_false, Nat.cast_pos]; omega
    · simp only [mainBaseline, ite_true]
      exact lt_of_lt_of_le (by
        have : (0 : ℝ) < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        positivity) (Arithmetic.primeCount_lower N hN3)
  obtain ⟨N, hNfreq, hNup, hbase⟩ := (hfreq.and_eventually hev).exists
  -- the lower bound by the biased starts
  set good := (Finset.Icc 1 N).filter fun n => (b = true → Nat.Prime n) ∧
    automaticWordDefined input l n ∧ ∃ I ∈ 𝓘, NormalLawOn F hq output input law I n
  set wR : ℕ → ℝ := fun n =>
    if (b = true → Nat.Prime n) ∧ automaticWordDefined input l n then 1 else 0
  have hlower : (good.card : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc 1 N,
      wR n * (∑ w ∈ 𝓔, normalProductMass F hq output input w n) := by
    have hnonneg : ∀ n ∈ Finset.Icc 1 N,
        0 ≤ wR n * (∑ w ∈ 𝓔, normalProductMass F hq output input w n) := by
      intro n _
      apply mul_nonneg
      · simp only [wR]; split_ifs <;> norm_num
      · exact Finset.sum_nonneg fun w _ => (normalProductMass_bounds F hq output input w n).1
    calc (good.card : ℝ) / 2 = ∑ n ∈ good, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ n ∈ good, wR n * (∑ w ∈ 𝓔, normalProductMass F hq output input w n) := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨_, hprime, hdef, I, hI, hlaw⟩ := Finset.mem_filter.mp hn
          have hw : wR n = 1 := by simp only [wR]; rw [if_pos ⟨hprime, hdef⟩]
          rw [hw, one_mul]
          have hge := normal_product_bias_sum_ge 𝓘 a ε hε hε2
            (fun j : Fin l => normalPositionLaw F hq output input n j.val) I hI (law.mass a)
            (fun j hj => by rw [hlaw j hj]) hgap
          have hIsize : (l : ℝ) / T ≤ I.card := by
            rw [div_le_iff₀ hT]; linarith [h𝓘size I hI]
          have hexp : Real.exp (-(ε ^ 2 * (I.card : ℝ))) ≤
              Real.exp (-(ε ^ 2 * ((l : ℝ) / T))) := by
            apply Real.exp_le_exp.mpr
            nlinarith [sq_nonneg ε]
          have := hge
          change 1 - 2 * Real.exp (-(ε ^ 2 * (I.card : ℝ))) ≤
            (∑ w ∈ 𝓔, normalProductMass F hq output input w n) at this
          linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n hn _ => hnonneg n hn)
  -- the identity for the probabilities of the bias event
  have hidentity : ((∑ n ∈ Finset.Icc 1 N,
      wR n * (∑ w ∈ 𝓔, normalProductMass F hq output input w n) : ℝ) : ℂ) =
      ∑ w ∈ 𝓔, (automaticWordCount (M := M) hq input output w N b : ℂ) -
        ∑ w ∈ 𝓔, ∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
          (2 * automaticWordComparisonSequence F hq input output w n) := by
    have hw : ∀ w ∈ 𝓔, (automaticWordCount (M := M) hq input output w N b : ℂ) -
        ∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
          (2 * automaticWordComparisonSequence F hq input output w n) =
        ∑ n ∈ Finset.Icc 1 N, ((wR n * normalProductMass F hq output input w n : ℝ) : ℂ) := by
      intro w _
      rw [normal_count_eq F hq input output w N b, add_sub_cancel_left]
      apply Finset.sum_congr rfl
      intro n hn
      rw [normal_automaticWordWeight_eq input l b n (Finset.mem_Icc.mp hn).1]
      push_cast
      rfl
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hw, Finset.sum_comm]
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
  have hupperBound : ∑ n ∈ Finset.Icc 1 N,
      wR n * (∑ w ∈ 𝓔, normalProductMass F hq output input w n) ≤
      ∑ w ∈ 𝓔, (automaticWordCount (M := M) hq input output w N b : ℝ) +
        ∑ w ∈ 𝓔, ‖∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
          (2 * automaticWordComparisonSequence F hq input output w n)‖ := by
    have hre := congrArg Complex.re hidentity
    rw [Complex.ofReal_re] at hre
    rw [hre, Complex.sub_re]
    have h1 : (∑ w ∈ 𝓔, (automaticWordCount (M := M) hq input output w N b : ℂ)).re =
        ∑ w ∈ 𝓔, (automaticWordCount (M := M) hq input output w N b : ℝ) := by
      rw [Complex.re_sum]; simp
    have h2 : -(∑ w ∈ 𝓔, ∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
        (2 * automaticWordComparisonSequence F hq input output w n)).re ≤
        ∑ w ∈ 𝓔, ‖∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
          (2 * automaticWordComparisonSequence F hq input output w n)‖ := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
      exact norm_sum_le _ _
    linarith
  -- contradiction
  have hchain : γ * (mainBaseline N b : ℝ) ≤ 2 * (upper N * (mainBaseline N b : ℝ)) := by
    have hu : upper N * (mainBaseline N b : ℝ) =
        ∑ w ∈ 𝓔, (automaticWordCount (M := M) hq input output w N b : ℝ) +
          ∑ w ∈ 𝓔, ‖∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight b).value n : ℂ) *
            (2 * automaticWordComparisonSequence F hq input output w n)‖ := by
      rw [hupper]; exact div_mul_cancel₀ _ hbase.ne'
    rw [hu]
    linarith
  have : γ * (mainBaseline N b : ℝ) < γ * (mainBaseline N b : ℝ) := by
    calc γ * (mainBaseline N b : ℝ) ≤ 2 * (upper N * (mainBaseline N b : ℝ)) := hchain
      _ < 2 * (γ / 2 * (mainBaseline N b : ℝ)) := by
          apply mul_lt_mul_of_pos_left _ (by norm_num)
          exact mul_lt_mul_of_pos_right hNup hbase
      _ = γ * (mainBaseline N b : ℝ) := by ring
  exact lt_irrefl _ this

end GelfondSarnak.AutomaticOrbits
