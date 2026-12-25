import GelfondSarnak.PisotNumeration.CTermMarkA

/-!
# The failure count of the low requirements (`c:marker-failure` (1))

Paper, Lemma `c:marker-failure` (1): the reset band (trials of the reset box of
`cterm_reset_trial` at the levels `L + K + |ρ| + J₀' + Gi`), the finitely many `n` with
`P(n) + b < 0`, and the assembly of the three bands.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper: c:marker-failure (1), the reset band. -/
theorem cterm_reset_band (hW : WeakFiniteness) (hP : IsPisot β) {P : Polynomial ℚ}
    (hPI : IntegerValued P) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {c : ℝ}
    (hc : 0 < c) {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}
    (Fr : PisotFrame (lowFirst M) β) :
    ∃ c0 C : ℝ, 0 < c0 ∧ 0 < C ∧ ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w → ∀ X : ℝ, 1 ≤ X →
      β ^ w ≤ X ^ ((1 : ℝ) / (100 * ((cTermA3 β P.natDegree : ℝ) + 1))) → ∀ b : ℤ,
      ((((Icc 1 ⌊2 * X⌋₊).filter fun n => 0 ≤ intEval P n + b ∧
          ¬ ∃ j ∈ cTermResetBand β (cTermRho Fr).length P.natDegree w,
            cTermResetAt β (cTermRho Fr) (((intEval P n + b : ℤ) : ℝ) / c) j).card : ℕ) : ℝ) ≤
        C * X * (β ^ w : ℝ) ^ (-c0) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨K, J₀, p, ε, hε, hres⟩ := cterm_reset_trial hW hP Fr
  set A := cTermA3 β P.natDegree with hA
  have hA1 : 1 ≤ A := cterm_one_le_A3 _
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨G, c0, C, w0, hG1, hc0, hC, hband⟩ :=
    cterm_band_H hβ hPI hdeg hlc hc hε'0 (min_le_right _ _) p A hA1
  set n := (cTermRho Fr).length with hn
  refine ⟨c0, C, hc0, hC, max w0 (60 * (K + n + J₀) + 60), fun w hw X hX hHX b => ?_⟩
  have hw0 : w0 ≤ w := le_of_max_le_left hw
  have hwJ : 60 * (K + n + J₀) + 60 ≤ w := le_of_max_le_right hw
  set T := w / (6 * G) with hT
  obtain ⟨hT1, hT2⟩ := cterm_div_facts w 6 G (by norm_num) hG1
  rw [← hT] at hT1 hT2
  have hL : cTermL β P.natDegree w = A * w + w / 3 := rfl
  have e1 : G * (T + 1) = G * T + G := by ring
  have e2 : 6 * G * (T + 1) = 6 * (G * T) + 6 * G := by ring
  have e3 : (A + 1) * w = A * w + w := by ring
  have key := hband w hw0 X hX hHX (A * w + w / 3 + K + n + J₀) T (by omega) (by omega)
    (by omega) b
  refine le_trans ?_ key
  apply Nat.cast_le.2
  apply card_le_card
  intro m hm
  rw [mem_filter] at hm ⊢
  refine ⟨hm.1, fun i hi => hm.2.2 ⟨A * w + w / 3 + G * i, ?_, ?_⟩⟩
  · have : G * (i : ℕ) ≤ G * T := Nat.mul_le_mul_left G i.2.le
    unfold cTermResetBand
    rw [mem_filter, mem_Icc, hL]
    omega
  · have hx : 0 ≤ (((intEval P m + b : ℤ) : ℝ) / c) :=
      div_nonneg (by exact_mod_cast hm.2.1) hc.le
    have hlev : ctermLev (A * w + w / 3 + K + n + J₀) G i = A * w + w / 3 + K + n + J₀ + G * i := by
      unfold ctermLev; ring
    have h := hres _ hx (A * w + w / 3 + K + n + J₀ + G * i) (by omega) (fun k => by
      have := hi k
      rw [hlev] at this
      exact lt_of_lt_of_le this (min_le_left _ _))
    have he : A * w + w / 3 + K + n + J₀ + G * i - J₀ - K - n = A * w + w / 3 + G * i := by omega
    rwa [he] at h

/-- Only finitely many `n` have `P(n) + b < 0` (`b ≥ 0`). -/
theorem cterm_neg_count {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ n0 : ℕ, ∀ (N : ℕ) (b : ℕ),
      ((Icc 1 N).filter fun n => intEval P n + (b : ℤ) < 0).card ≤ n0 := by
  have hdegP : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hdeg)]
    exact_mod_cast hdeg
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg P hdegP hlc.le).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 0)
  refine ⟨n0, fun N b => ?_⟩
  calc ((Icc 1 N).filter fun n => intEval P n + (b : ℤ) < 0).card ≤ (Icc 1 n0).card := by
        apply card_le_card
        intro n hn
        rw [mem_filter, mem_Icc] at hn
        rw [mem_Icc]
        refine ⟨hn.1.1, ?_⟩
        by_contra hlt
        push Not at hlt
        have h1 : 0 ≤ P.eval (n : ℚ) := hn0 n hlt.le
        have h2 : 0 ≤ intEval P n := by unfold intEval; exact Int.floor_nonneg.2 h1
        omega
    _ = n0 := by simp

/-- `1 ≤ XH^{−c₀}` for `H ≤ X^{1/(100(A+1))}`, `0 < c₀ ≤ 1`. -/
theorem cterm_one_le_XH (hβ : 1 < β) {w : ℕ} {X c0 : ℝ} (A : ℕ) (hX : 1 ≤ X)
    (hHX : β ^ w ≤ X ^ ((1 : ℝ) / (100 * ((A : ℝ) + 1)))) (hc0 : 0 < c0) (hc1 : c0 ≤ 1) :
    1 ≤ X * (β ^ w : ℝ) ^ (-c0) := by
  have hH1 : (1 : ℝ) ≤ β ^ w := one_le_pow₀ hβ.le
  have h1 : (β ^ w : ℝ) ^ c0 ≤ β ^ w := by
    calc (β ^ w : ℝ) ^ c0 ≤ (β ^ w : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 hc1
      _ = β ^ w := Real.rpow_one _
  have h2 : X ^ ((1 : ℝ) / (100 * ((A : ℝ) + 1))) ≤ X := by
    calc X ^ ((1 : ℝ) / (100 * ((A : ℝ) + 1))) ≤ X ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hX
          rw [div_le_one (by positivity)]
          have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
          linarith
      _ = X := Real.rpow_one X
  have hpos : 0 < (β ^ w : ℝ) ^ c0 := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
  linarith

theorem cterm_rpow_mono (hβ : 1 < β) (w : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (β ^ w : ℝ) ^ (-b) ≤ (β ^ w : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hβ.le) (neg_le_neg hab)

open Classical in
/-- Paper: c:marker-failure (1). The failures of the three low requirements along `P(n) + b`
number `O(XH^{−c₀})`, uniformly in `b ≥ 0`. -/
theorem cterm_part_a (hW : WeakFiniteness) (hP : IsPisot β) {P : Polynomial ℚ}
    (hPI : IntegerValued P) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {c : ℝ}
    (hc : 0 < c) {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}
    (Fr : PisotFrame (lowFirst M) β) (B : CTermBox β) (hB : 0 < B.ε) {D : ℕ} (hD : 0 < D) :
    ∃ c0 C : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧ 0 < C ∧ ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w → ∀ X : ℝ, 1 ≤ X →
      β ^ w ≤ X ^ ((1 : ℝ) / (100 * ((cTermA3 β P.natDegree : ℝ) + 1))) → ∀ b : ℕ,
      ((((Icc 1 ⌊2 * X⌋₊).filter fun n =>
          ¬ cTermLowSuccess β B (cTermRho Fr) c D P.natDegree w
            ((intEval P n + b : ℤ) : ℝ)).card : ℕ) : ℝ) ≤ C * X * (β ^ w : ℝ) ^ (-c0) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨c1, C1, hc1, hC1, w1, hlow⟩ :=
    cterm_marker_band hβ hPI hdeg hlc hc B hB hD (fun _ => 0) (fun _ => Nat.zero_le _)
  obtain ⟨c2, C2, hc2, hC2, w2, hup⟩ :=
    cterm_marker_band hβ hPI hdeg hlc hc B hB hD (fun w => 3 * w / 4) (fun _ => le_rfl)
  obtain ⟨c3, C3, hc3, hC3, w3, hres⟩ := cterm_reset_band hW hP hPI hdeg hlc hc Fr
  obtain ⟨n0, hneg⟩ := cterm_neg_count hdeg hlc
  set c0 := min (min c1 c2) (min c3 1) with hc0
  have hc00 : 0 < c0 := lt_min (lt_min hc1 hc2) (lt_min hc3 one_pos)
  have hc01 : c0 ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨c0, C1 + C2 + C3 + n0, hc00, hc01, by positivity, max (max w1 w2) w3,
    fun w hw X hX hHX b => ?_⟩
  have hw1 : w1 ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
  have hw2 : w2 ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw
  have hw3 : w3 ≤ w := le_trans (le_max_right _ _) hw
  set A := cTermA3 β P.natDegree with hA
  set N := ⌊2 * X⌋₊ with hN
  set F1 := (Icc 1 N).filter fun n =>
    ¬ ∃ l ∈ Icc (A * w + 0) (A * w + 0 + w / 5), l + B.J₀ ≤ A * w + w ∧
      cTermMarkerTest B D (cTermR β P.natDegree w) l
        (cTermPt β c D (cTermR β P.natDegree w) ((intEval P n + (b : ℤ) : ℤ) : ℝ)) with hF1
  set F2 := (Icc 1 N).filter fun n =>
    ¬ ∃ l ∈ Icc (A * w + 3 * w / 4) (A * w + 3 * w / 4 + w / 5), l + B.J₀ ≤ A * w + w ∧
      cTermMarkerTest B D (cTermR β P.natDegree w) l
        (cTermPt β c D (cTermR β P.natDegree w) ((intEval P n + (b : ℤ) : ℤ) : ℝ)) with hF2
  set F3 := (Icc 1 N).filter fun n => 0 ≤ intEval P n + (b : ℤ) ∧
    ¬ ∃ j ∈ cTermResetBand β (cTermRho Fr).length P.natDegree w,
      cTermResetAt β (cTermRho Fr) (((intEval P n + (b : ℤ) : ℤ) : ℝ) / c) j with hF3
  set F4 := (Icc 1 N).filter fun n => intEval P n + (b : ℤ) < 0 with hF4
  have hsub : ((Icc 1 N).filter fun n => ¬ cTermLowSuccess β B (cTermRho Fr) c D P.natDegree w
      ((intEval P n + b : ℤ) : ℝ)) ⊆ F1 ∪ F2 ∪ F3 ∪ F4 := by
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
            (cTermPt β c D (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))
      · by_cases hR : ∃ j ∈ cTermResetBand β (cTermRho Fr).length P.natDegree w,
            cTermResetAt β (cTermRho Fr) (((intEval P n + b : ℤ) : ℝ) / c) j
        · -- the upper band fails
          refine Or.inl (Or.inl (Or.inr ⟨hn1, fun ⟨l, hl, hlJ, ht⟩ => hn2 ⟨hL, hR, l, ?_, ht⟩⟩))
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
  have hcard := card_le_card hsub
  have hu : (F1 ∪ F2 ∪ F3 ∪ F4).card ≤ F1.card + F2.card + F3.card + F4.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have h1 := hlow w hw1 X hX hHX (b : ℤ)
  have h2 := hup w hw2 X hX hHX (b : ℤ)
  have h3 := hres w hw3 X hX hHX (b : ℤ)
  have h4 : (F4.card : ℝ) ≤ n0 := by exact_mod_cast hneg N b
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have e1 : (β ^ w : ℝ) ^ (-c1) ≤ (β ^ w : ℝ) ^ (-c0) :=
    cterm_rpow_mono hβ w (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 : (β ^ w : ℝ) ^ (-c2) ≤ (β ^ w : ℝ) ^ (-c0) :=
    cterm_rpow_mono hβ w (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 : (β ^ w : ℝ) ^ (-c3) ≤ (β ^ w : ℝ) ^ (-c0) :=
    cterm_rpow_mono hβ w (le_trans (min_le_right _ _) (min_le_left _ _))
  have hone := cterm_one_le_XH hβ A hX hHX hc00 hc01
  have hn0 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg n0
  have k1 : C1 * X * (β ^ w : ℝ) ^ (-c1) ≤ C1 * X * (β ^ w : ℝ) ^ (-c0) :=
    mul_le_mul_of_nonneg_left e1 (by positivity)
  have k2 : C2 * X * (β ^ w : ℝ) ^ (-c2) ≤ C2 * X * (β ^ w : ℝ) ^ (-c0) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  have k3 : C3 * X * (β ^ w : ℝ) ^ (-c3) ≤ C3 * X * (β ^ w : ℝ) ^ (-c0) :=
    mul_le_mul_of_nonneg_left e3 (by positivity)
  have k4 : (n0 : ℝ) ≤ n0 * (X * (β ^ w : ℝ) ^ (-c0)) := by nlinarith
  have hcR := hcard.trans hu
  have hc' : ((((Icc 1 N).filter fun n => ¬ cTermLowSuccess β B (cTermRho Fr) c D P.natDegree w
      ((intEval P n + b : ℤ) : ℝ)).card : ℕ) : ℝ) ≤
      (F1.card : ℝ) + F2.card + F3.card + F4.card := by exact_mod_cast hcR
  have hF1' : (F1.card : ℝ) ≤ C1 * X * (β ^ w : ℝ) ^ (-c1) := by
    simpa [hF1] using h1
  have hF2' : (F2.card : ℝ) ≤ C2 * X * (β ^ w : ℝ) ^ (-c2) := h2
  have hF3' : (F3.card : ℝ) ≤ C3 * X * (β ^ w : ℝ) ^ (-c3) := h3
  calc _ ≤ (F1.card : ℝ) + F2.card + F3.card + F4.card := hc'
    _ ≤ (C1 + C2 + C3 + n0) * X * (β ^ w : ℝ) ^ (-c0) := by nlinarith

end GelfondSarnak.PisotNumeration
