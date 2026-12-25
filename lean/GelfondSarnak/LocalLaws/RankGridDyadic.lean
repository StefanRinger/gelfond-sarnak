import GelfondSarnak.PisotNumeration.CTermDyadic
import GelfondSarnak.PisotNumeration.CFPrmPrimeAvg

/-!
# Minor arcs on an initial segment, and the sample baselines

Paper, `appendices/pisot-laws.tex`, proof of (cllt:pinnerphase): "Take `R' = β^{w/(1000d(s+1))}`
and `Y ≥ X/(2R')` […] Lemma `a:classical-prime-minor-leading` for `s ≥ 2` and Lemma
`a:linear-minor` for `s = 1` apply with `1 ≤ R' ≤ Y^{1/4}` on these dyadic intervals for the two
required weights. After summing lengths, the smaller segment costs `O(log(2X)/R')` in normalized
expectations."

* `rgrid_dyadic_minor`: the dyadic summation of `PisotNumeration.cterm_minor_five` under the gap condition
  `R^{dd+1} < γY₀^D`. **Copy** of `LocalLaws.ost_dyadic_minor` (`LocalLaws/OstDyadic.lean`), itself
  a variant of `PisotNumeration.cterm_dyadic_minor`.
* `rgrid_weight_nonneg`, `rgrid_baseline_lower`: the sampling weights are nonnegative and the
  baselines `⌊X⌋`, `π(X)` are `≥ (log 2/6)X/log X`. **Copies** of `PisotResidues.rc_weight_nonneg`,
  `PisotResidues.rc_baseline_lower` (`PisotResidues/RankCongruence.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Arithmetic GelfondSarnak.PisotNumeration Polynomial Finset

/-- Minor arcs on `[1, X]` with the initial range omitted, under the gap condition
`R^{dd+1} < γ Y₀^D`. (Copy of `LocalLaws.ost_dyadic_minor`, `LocalLaws/OstDyadic.lean`.) -/
theorem rgrid_dyadic_minor (D : ℕ) (hD : 1 ≤ D) :
    ∃ (K c : ℝ) (A : ℕ), 0 < K ∧ 0 < c ∧ ∀ {X Y0 R γ : ℝ} (dd : ℕ), 3 ≤ Y0 → Y0 ≤ X →
      2 ≤ R → R ≤ Y0 → 0 < γ → R ^ (dd + 1) < γ * Y0 ^ D →
      ∀ Q : ℝ[X], Q.natDegree ≤ D →
      (∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        γ / (q : ℝ) ^ dd ≤ |Q.coeff D - (num : ℝ) / (q : ℝ)|) →
      ∀ (weight : Targets.ArithmeticWeight) (lower upper : ℕ), (upper : ℝ) ≤ X →
        ‖∑ n ∈ Icc lower upper, (weight.value n : ℂ) * e (Q.eval (n : ℝ))‖ ≤
          (Y0 + 1) * (1 + Real.log (2 * X)) +
            2 * (1 + Real.log (2 * X)) * (K * X * (1 + Real.log (2 * X)) ^ A *
              (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ))) := by
  obtain ⟨K, c, A, hK, hc, hmin⟩ := cterm_minor_five D hD
  refine ⟨K, c, A, hK, hc, ?_⟩
  intro X Y0 R γ dd hY0 hY0X hR hRY0 hγ hRγ Q hQ hgap weight lower upper hup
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
  · -- the initial range
    refine (norm_sum_le _ _).trans ?_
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
  · -- the blocks above `Y0`
    set Nb := Nat.log 2 ⌊X / Y0⌋₊ + 1 with hNb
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
      have hminor : ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
          R < |Q.coeff D - (num : ℝ) / (q : ℝ)| * Y ^ D := by
        intro num q hq1 hqR
        have hg := hgap num q hq1 hqR
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
        have hqd : (q : ℝ) ^ dd ≤ R ^ dd := pow_le_pow_left₀ hq0.le hqR dd
        have hRd : 0 < R ^ dd := by positivity
        have h1 : γ / R ^ dd ≤ |Q.coeff D - (num : ℝ) / (q : ℝ)| :=
          (div_le_div_of_nonneg_left hγ.le (by positivity) hqd).trans hg
        have hYD : Y0 ^ D ≤ Y ^ D := pow_le_pow_left₀ hY00.le hYY0 D
        have h2 : R < γ / R ^ dd * Y0 ^ D := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ hRd, ← pow_succ']
          linarith
        have h3 : γ / R ^ dd * Y0 ^ D ≤ |Q.coeff D - (num : ℝ) / (q : ℝ)| * Y ^ D := by
          have : 0 ≤ γ / R ^ dd := by positivity
          calc γ / R ^ dd * Y0 ^ D ≤ γ / R ^ dd * Y ^ D :=
                mul_le_mul_of_nonneg_left hYD this
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
        linarith
      have hb := hmin (X := Y) (R := R) (by linarith) hR (by linarith) Q hQ hminor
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

/-- The sampling weights are nonnegative. (Copy of `PisotResidues.rc_weight_nonneg`.) -/
theorem rgrid_weight_nonneg (ps : Bool) (n : ℕ) : 0 ≤ (Targets.mainSamplingWeight ps).value n := by
  cases ps <;> simp only [Targets.mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
    Targets.ArithmeticWeight.value] <;> split_ifs <;> simp

/-- The baselines `⌊X⌋` and `π(X)` are `≥ (log 2/6) X/log X`. (Copy of
`PisotResidues.rc_baseline_lower`, `PisotResidues/RankCongruence.lean`.) -/
theorem rgrid_baseline_lower (ps : Bool) {X : ℝ} (hX : 2 ≤ X) :
    (Real.log 2 / 6) * X / Real.log X ≤ (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by
  have hX0 : 0 < X := by linarith
  set N := ⌊X⌋₊ with hN
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hNX2 : X / 2 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one X
    rw [← hN] at this
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hlogX : Real.log (N : ℝ) ≤ Real.log X :=
    Real.log_le_log (by positivity) hNX
  have hlogN0 : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2 hlogN
  have hlogX0 : 0 < Real.log X := lt_of_lt_of_le hlogN0 hlogX
  have hprime := cfprm_primeCount_lower N hN2
  have hstep : (Real.log 2 / 6) * X / Real.log X ≤ (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) := by
    rw [div_le_div_iff₀ hlogX0 hlogN0]
    have h1 : Real.log 2 / 6 * X ≤ Real.log 2 / 3 * N := by nlinarith
    have h2 : 0 ≤ Real.log 2 / 3 * N := by positivity
    calc Real.log 2 / 6 * X * Real.log (N : ℝ) ≤ Real.log 2 / 3 * N * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hlogN0.le
      _ ≤ Real.log 2 / 3 * N * Real.log X := mul_le_mul_of_nonneg_left hlogX h2
  refine hstep.trans ?_
  cases ps
  · simp only [Targets.mainBaseline, Bool.false_eq_true, ite_false]
    rw [div_le_iff₀ hlogN0]
    have : Real.log 2 / 3 ≤ Real.log (N : ℝ) := by linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  · simp only [Targets.mainBaseline, ite_true]
    exact hprime

end GelfondSarnak.LocalLaws
