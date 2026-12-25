import GelfondSarnak.PisotNumeration.CTermMarkB2

/-!
# `c:marker-failure` (2), the reset band and the assembly

Paper, Lemma `c:marker-failure` (2): at fixed `w` the normalized `Λ`-weighted failure sum of
the three low requirements is at most `CH^{−c₀} + η` for `X ≥ X₀(η)`, uniformly in `b ≥ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper: c:marker-failure (2), the reset band. -/
theorem cterm_reset_band_vm (hW : WeakFiniteness) (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    {P : Polynomial ℚ} (hPI : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff) (cF : Fld β) (hc : 0 < (cF : ℝ)) {S : Type} [Fintype S]
    [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) :
    ∃ c0 C : ℝ, 0 < c0 ∧ 0 < C ∧ ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w → ∀ η : ℝ, 0 < η →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ b : ℤ,
      ∑ n ∈ (Icc 1 ⌊2 * X⌋₊).filter (fun n => 0 ≤ intEval P n + b ∧
          ¬ ∃ j ∈ cTermResetBand β (cTermRho Fr).length P.natDegree w,
            cTermResetAt β (cTermRho Fr) (((intEval P n + b : ℤ) : ℝ) / (cF : ℝ)) j),
        ArithmeticFunction.vonMangoldt n ≤ (C * (β ^ w : ℝ) ^ (-c0) + η) * X := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨K, J₀, p, ε, hε, hres⟩ := cterm_reset_trial hW hP Fr
  set A := cTermA3 β P.natDegree with hA
  have hA1 : 1 ≤ A := cterm_one_le_A3 _
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨G, h1, q, hG1, hq0, hq1, hvm⟩ :=
    cterm_band_vm hP hint hPI hdeg hlc cF hc hε'0 (min_le_right _ _) p
  obtain ⟨c01, C01, hc01, hC01, hqT⟩ := cterm_qT_le hβ hq0 hq1 G hG1
  set n := (cTermRho Fr).length with hn
  refine ⟨c01, 2 * (Real.log 4 + 4) * C01, hc01, by positivity,
    max h1 (60 * (K + n + J₀) + 60), fun w hw η hη => ?_⟩
  have hwh : h1 ≤ w := le_of_max_le_left hw
  have hwJ : 60 * (K + n + J₀) + 60 ≤ w := le_of_max_le_right hw
  set T := w / (6 * G) with hT
  obtain ⟨hT1, hT2⟩ := cterm_div_facts w 6 G (by norm_num) hG1
  rw [← hT] at hT1 hT2
  have hL : cTermL β P.natDegree w = A * w + w / 3 := rfl
  have hAw : w ≤ A * w := Nat.le_mul_of_pos_left w hA1
  have h3T : (0 : ℝ) < 3 ^ T := by positivity
  obtain ⟨X0, hX01, hX0⟩ := cterm_floor_eventually
    (hvm G le_rfl (A * w + w / 3 + K + n + J₀) (by omega) T (η / (4 * 3 ^ T)) (by positivity))
  refine ⟨X0, fun X hX b => ?_⟩
  have hX1 : 1 ≤ X := le_trans hX01 hX
  obtain ⟨-, -, hN2⟩ := cterm_floor_two_mul hX1
  have key := hX0 X hX b
  have hsub : (Icc 1 ⌊2 * X⌋₊).filter (fun m => 0 ≤ intEval P m + b ∧
          ¬ ∃ j ∈ cTermResetBand β (cTermRho Fr).length P.natDegree w,
            cTermResetAt β (cTermRho Fr) (((intEval P m + b : ℤ) : ℝ) / (cF : ℝ)) j) ⊆
      (Icc 1 ⌊2 * X⌋₊).filter (fun m => ∀ i : Fin T, ¬ ∀ k,
            dZ (ctermY β (((intEval P m + b : ℤ) : ℝ) / (cF : ℝ))
              (ctermLev (A * w + w / 3 + K + n + J₀) G i) k - p k) < ε') := by
    intro m hm
    rw [mem_filter] at hm ⊢
    refine ⟨hm.1, fun i hi => hm.2.2 ⟨A * w + w / 3 + G * i, ?_, ?_⟩⟩
    · have : G * (i : ℕ) ≤ G * T := Nat.mul_le_mul_left G i.2.le
      unfold cTermResetBand
      rw [mem_filter, mem_Icc, hL]
      omega
    · have hx : 0 ≤ (((intEval P m + b : ℤ) : ℝ) / (cF : ℝ)) :=
        div_nonneg (by exact_mod_cast hm.2.1) hc.le
      have hlev : ctermLev (A * w + w / 3 + K + n + J₀) G i =
          A * w + w / 3 + K + n + J₀ + G * i := by
        unfold ctermLev; ring
      have h := hres _ hx (A * w + w / 3 + K + n + J₀ + G * i) (by omega) (fun k => by
        have := hi k
        rw [hlev] at this
        exact lt_of_lt_of_le this (min_le_left _ _))
      have he : A * w + w / 3 + K + n + J₀ + G * i - J₀ - K - n = A * w + w / 3 + G * i := by
        omega
      rwa [he] at h
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans (key.trans ?_)
  have hqw := hqT w T (by
    have : 6 * G * (T + 1) = 6 * (G * (T + 1)) := by ring
    omega)
  have hl4 : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  have hN0 : (0 : ℝ) ≤ ⌊2 * X⌋₊ := Nat.cast_nonneg _
  have hH0 : 0 ≤ (β ^ w : ℝ) ^ (-c01) := Real.rpow_nonneg (pow_nonneg (by linarith) w) _
  have e1 : q ^ T * ((Real.log 4 + 4) * ⌊2 * X⌋₊) ≤
      C01 * (β ^ w : ℝ) ^ (-c01) * ((Real.log 4 + 4) * (2 * X)) :=
    mul_le_mul hqw (mul_le_mul_of_nonneg_left hN2 hl4) (by positivity) (by positivity)
  have e2 : 3 ^ T * (η / (4 * 3 ^ T) * ⌊2 * X⌋₊) ≤ η / 2 * X := by
    have : 3 ^ T * (η / (4 * 3 ^ T) * ⌊2 * X⌋₊) = η / 4 * ⌊2 * X⌋₊ := by field_simp
    rw [this]
    nlinarith
  calc q ^ T * ((Real.log 4 + 4) * ⌊2 * X⌋₊) + 3 ^ T * (η / (4 * 3 ^ T) * ⌊2 * X⌋₊) ≤
      C01 * (β ^ w : ℝ) ^ (-c01) * ((Real.log 4 + 4) * (2 * X)) + η / 2 * X := add_le_add e1 e2
    _ ≤ (2 * (Real.log 4 + 4) * C01 * (β ^ w : ℝ) ^ (-c01) + η) * X := by nlinarith

/-- The `n` with `P(n) + b < 0` lie in a fixed initial segment. -/
theorem cterm_neg_sub {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ n0 : ℕ, ∀ (N : ℕ) (b : ℕ),
      ((Icc 1 N).filter fun n => intEval P n + (b : ℤ) < 0) ⊆ Icc 1 n0 := by
  have hdegP : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hdeg)]
    exact_mod_cast hdeg
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg P hdegP hlc.le).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 0)
  refine ⟨n0, fun N b n hn => ?_⟩
  rw [mem_filter, mem_Icc] at hn
  rw [mem_Icc]
  refine ⟨hn.1.1, ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : 0 ≤ P.eval (n : ℚ) := hn0 n hlt.le
  have h2 : 0 ≤ intEval P n := by unfold intEval; exact Int.floor_nonneg.2 h1
  omega

theorem cterm_sum_union_le {s t : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ s ∪ t, f n ≤ ∑ n ∈ s, f n + ∑ n ∈ t, f n := by
  rw [← sum_union_inter]
  have : 0 ≤ ∑ n ∈ s ∩ t, f n := sum_nonneg fun n _ => hf n
  linarith

open Classical in
/-- Paper: c:marker-failure (2). At fixed `w`, the `Λ`-weighted failure sum of the three low
requirements is at most `(CH^{−c₀} + η)X` for `X ≥ X₀(η)`, uniformly in `b ≥ 0`. -/
theorem cterm_part_b (hW : WeakFiniteness) (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    {P : Polynomial ℚ} (hPI : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff) (cF : Fld β) (hc : 0 < (cF : ℝ)) {S : Type} [Fintype S]
    [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β)
    (B : CTermBox β) (hB : 0 < B.ε) {D : ℕ} (hD : 0 < D) :
    ∃ c0 C : ℝ, 0 < c0 ∧ 0 < C ∧ ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w → ∀ η : ℝ, 0 < η →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ b : ℕ,
      ∑ n ∈ (Icc 1 ⌊2 * X⌋₊).filter (fun n =>
          ¬ cTermLowSuccess β B (cTermRho Fr) (cF : ℝ) D P.natDegree w
            ((intEval P n + b : ℤ) : ℝ)),
        ArithmeticFunction.vonMangoldt n ≤ (C * (β ^ w : ℝ) ^ (-c0) + η) * X := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨c1, C1, hc1, hC1, w1, hlow⟩ :=
    cterm_marker_band_vm hP hint hPI hdeg hlc cF hc B hB hD (fun _ => 0) (fun _ => Nat.zero_le _)
  obtain ⟨c2, C2, hc2, hC2, w2, hup⟩ :=
    cterm_marker_band_vm hP hint hPI hdeg hlc cF hc B hB hD (fun w => 3 * w / 4) (fun _ => le_rfl)
  obtain ⟨c3, C3, hc3, hC3, w3, hres⟩ := cterm_reset_band_vm hW hP hint hPI hdeg hlc cF hc Fr
  obtain ⟨n0, hneg⟩ := cterm_neg_sub hdeg hlc
  set C0 := ∑ n ∈ Icc 1 n0, ArithmeticFunction.vonMangoldt n with hC0
  have hC00 : 0 ≤ C0 := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  set c0 := min (min c1 c2) c3 with hc0
  have hc00 : 0 < c0 := lt_min (lt_min hc1 hc2) hc3
  refine ⟨c0, C1 + C2 + C3, hc00, by positivity, max (max w1 w2) w3, fun w hw η hη => ?_⟩
  have hw1 : w1 ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
  have hw2 : w2 ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw
  have hw3 : w3 ≤ w := le_trans (le_max_right _ _) hw
  obtain ⟨X1, hX1⟩ := hlow w hw1 (η / 4) (by positivity)
  obtain ⟨X2, hX2⟩ := hup w hw2 (η / 4) (by positivity)
  obtain ⟨X3, hX3⟩ := hres w hw3 (η / 4) (by positivity)
  refine ⟨max (max X1 X2) (max X3 (4 * C0 / η + 1)), fun X hX b => ?_⟩
  have hXX1 : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXX2 : X2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXX3 : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXC : 4 * C0 / η + 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  set A := cTermA3 β P.natDegree with hA
  set N := ⌊2 * X⌋₊ with hN
  set F1 := (Icc 1 N).filter fun n =>
    ¬ ∃ l ∈ Icc (A * w + 0) (A * w + 0 + w / 5), l + B.J₀ ≤ A * w + w ∧
      cTermMarkerTest B D (cTermR β P.natDegree w) l
        (cTermPt β (cF : ℝ) D (cTermR β P.natDegree w) ((intEval P n + (b : ℤ) : ℤ) : ℝ)) with hF1
  set F2 := (Icc 1 N).filter fun n =>
    ¬ ∃ l ∈ Icc (A * w + 3 * w / 4) (A * w + 3 * w / 4 + w / 5), l + B.J₀ ≤ A * w + w ∧
      cTermMarkerTest B D (cTermR β P.natDegree w) l
        (cTermPt β (cF : ℝ) D (cTermR β P.natDegree w) ((intEval P n + (b : ℤ) : ℤ) : ℝ)) with hF2
  set F3 := (Icc 1 N).filter fun n => 0 ≤ intEval P n + (b : ℤ) ∧
    ¬ ∃ j ∈ cTermResetBand β (cTermRho Fr).length P.natDegree w,
      cTermResetAt β (cTermRho Fr) (((intEval P n + (b : ℤ) : ℤ) : ℝ) / (cF : ℝ)) j with hF3
  set F4 := (Icc 1 N).filter fun n => intEval P n + (b : ℤ) < 0 with hF4
  have hsub : ((Icc 1 N).filter fun n => ¬ cTermLowSuccess β B (cTermRho Fr) (cF : ℝ) D
      P.natDegree w ((intEval P n + b : ℤ) : ℝ)) ⊆ F1 ∪ F2 ∪ F3 ∪ F4 := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hn1, hn2⟩ := hn
    simp only [mem_union, hF1, hF2, hF3, hF4, mem_filter]
    by_cases hneg' : intEval P n + (b : ℤ) < 0
    · exact Or.inr ⟨hn1, hneg'⟩
    · push Not at hneg'
      unfold cTermLowSuccess at hn2
      by_cases hL : ∃ l ∈ cTermLowerBand β P.natDegree w,
          cTermMarkerTest B D (cTermR β P.natDegree w) l
            (cTermPt β (cF : ℝ) D (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))
      · by_cases hR : ∃ j ∈ cTermResetBand β (cTermRho Fr).length P.natDegree w,
            cTermResetAt β (cTermRho Fr) (((intEval P n + b : ℤ) : ℝ) / (cF : ℝ)) j
        · refine Or.inl (Or.inl (Or.inr ⟨hn1, fun ⟨l, hl, hlJ, ht⟩ => hn2 ⟨hL, hR, l, ?_, ht⟩⟩))
          unfold cTermUpperBand
          rw [mem_filter, mem_Icc]
          rw [mem_Icc] at hl
          have : 3 * w / 4 + w / 5 ≤ w := by omega
          have hAw : A * w = cTermA3 β P.natDegree * w := by rw [hA]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact Or.inl (Or.inr ⟨hn1, hneg', hR⟩)
      · refine Or.inl (Or.inl (Or.inl ⟨hn1, fun ⟨l, hl, _, ht⟩ => hL ⟨l, ?_, ht⟩⟩))
        unfold cTermLowerBand
        simpa using hl
  set f : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => ArithmeticFunction.vonMangoldt_nonneg
  have hs1 := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf0 n)
  have hu : ∑ n ∈ F1 ∪ F2 ∪ F3 ∪ F4, f n ≤
      ∑ n ∈ F1, f n + ∑ n ∈ F2, f n + ∑ n ∈ F3, f n + ∑ n ∈ F4, f n := by
    refine (cterm_sum_union_le f hf0).trans (add_le_add ?_ le_rfl)
    refine (cterm_sum_union_le f hf0).trans (add_le_add ?_ le_rfl)
    exact cterm_sum_union_le f hf0
  have h1 : ∑ n ∈ F1, f n ≤ (C1 * (β ^ w : ℝ) ^ (-c1) + η / 4) * X := by
    simpa [hF1, hf] using hX1 X hXX1 (b : ℤ)
  have h2 : ∑ n ∈ F2, f n ≤ (C2 * (β ^ w : ℝ) ^ (-c2) + η / 4) * X := hX2 X hXX2 (b : ℤ)
  have h3 : ∑ n ∈ F3, f n ≤ (C3 * (β ^ w : ℝ) ^ (-c3) + η / 4) * X := hX3 X hXX3 (b : ℤ)
  have h4 : ∑ n ∈ F4, f n ≤ C0 :=
    sum_le_sum_of_subset_of_nonneg (hneg N b) (fun n _ _ => hf0 n)
  have hX0 : 0 ≤ X := by
    have : 0 ≤ 4 * C0 / η := by positivity
    linarith
  have hC0X : C0 ≤ η / 4 * X := by
    have h := hXC
    rw [← sub_nonneg] at h
    have : 4 * C0 / η ≤ X := by linarith
    rw [div_le_iff₀ hη] at this
    linarith
  have e1 : (β ^ w : ℝ) ^ (-c1) ≤ (β ^ w : ℝ) ^ (-c0) :=
    cterm_rpow_mono hβ w (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 : (β ^ w : ℝ) ^ (-c2) ≤ (β ^ w : ℝ) ^ (-c0) :=
    cterm_rpow_mono hβ w (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 : (β ^ w : ℝ) ^ (-c3) ≤ (β ^ w : ℝ) ^ (-c0) := cterm_rpow_mono hβ w (min_le_right _ _)
  have k1 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hC1.le hX0)
  have k2 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hC2.le hX0)
  have k3 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC3.le hX0)
  calc ∑ n ∈ (Icc 1 N).filter (fun n => ¬ cTermLowSuccess β B (cTermRho Fr) (cF : ℝ) D
        P.natDegree w ((intEval P n + b : ℤ) : ℝ)), ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ F1, f n + ∑ n ∈ F2, f n + ∑ n ∈ F3, f n + ∑ n ∈ F4, f n := hs1.trans hu
    _ ≤ (C1 + C2 + C3) * (β ^ w : ℝ) ^ (-c0) * X + η * X := by nlinarith
    _ = ((C1 + C2 + C3) * (β ^ w : ℝ) ^ (-c0) + η) * X := by ring

end GelfondSarnak.PisotNumeration
