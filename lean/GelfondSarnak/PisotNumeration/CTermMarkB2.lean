import GelfondSarnak.PisotNumeration.CTermMarkB

/-!
# The three low requirements with `Λ` weights at fixed `w`

Paper, Lemma `c:marker-failure` (2): for each requirement, the band of trials of
`cterm_band_vm` gives `∑_{fail} Λ(n) ≤ (CH^{−c₀} + η)X` for `X ≥ X₀(η, w)`, uniformly in `b`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- From a bound for all large `N` to a bound for `N = ⌊2X⌋`, `X` large. -/
theorem cterm_floor_eventually {p : ℕ → Prop} (h : ∀ᶠ N : ℕ in atTop, p N) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → p ⌊2 * X⌋₊ := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 h
  refine ⟨max 1 N1, le_max_left _ _, fun X hX => hN1 _ ?_⟩
  apply Nat.le_floor
  have : (N1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have : (1 : ℝ) ≤ X := le_trans (le_max_left _ _) hX
  linarith

open Classical in
/-- Paper: c:marker-failure (2), a band of marker trials. -/
theorem cterm_marker_band_vm (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    {P : Polynomial ℚ} (hPI : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff) (cF : Fld β) (hc : 0 < (cF : ℝ)) (B : CTermBox β) (hB : 0 < B.ε)
    {D : ℕ} (hD : 0 < D) (a : ℕ → ℕ) (ha : ∀ w, a w ≤ 3 * w / 4) :
    ∃ c0 C : ℝ, 0 < c0 ∧ 0 < C ∧ ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w → ∀ η : ℝ, 0 < η →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ b : ℤ,
      ∑ n ∈ (Icc 1 ⌊2 * X⌋₊).filter (fun n =>
          ¬ ∃ l ∈ Icc (cTermA3 β P.natDegree * w + a w) (cTermA3 β P.natDegree * w + a w + w / 5),
            l + B.J₀ ≤ cTermA3 β P.natDegree * w + w ∧
            cTermMarkerTest B D (cTermR β P.natDegree w) l
              (cTermPt β (cF : ℝ) D (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))),
        ArithmeticFunction.vonMangoldt n ≤ (C * (β ^ w : ℝ) ^ (-c0) + η) * X := by
  have hβ : 1 < β := hP.2.1
  set A := cTermA3 β P.natDegree with hA
  have hA1 : 1 ≤ A := cterm_one_le_A3 _
  set ε' := min B.ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hB (by norm_num)
  obtain ⟨G, h1, q, hG1, hq0, hq1, hvm⟩ :=
    cterm_band_vm hP hint hPI hdeg hlc cF hc hε'0 (min_le_right _ _) B.P
  obtain ⟨c01, C01, hc01, hC01, hqT⟩ := cterm_qT_le hβ hq0 hq1 G hG1
  refine ⟨c01, 2 * (Real.log 4 + 4) * C01, hc01, by positivity, max h1 (20 * B.J₀ + 20),
    fun w hw η hη => ?_⟩
  have hwh : h1 ≤ w := le_of_max_le_left hw
  have hwJ : 20 * B.J₀ + 20 ≤ w := le_of_max_le_right hw
  set T := w / (5 * G) with hT
  obtain ⟨hT1, hT2⟩ := cterm_div_facts w 5 G (by norm_num) hG1
  rw [← hT] at hT1 hT2
  have haw := ha w
  have hGT : G * T ≤ w / 5 := by rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith
  have hw5 : w / 5 * 5 ≤ w := Nat.div_mul_le_self w 5
  have hw34 : 3 * w / 4 * 4 ≤ 3 * w := Nat.div_mul_le_self (3 * w) 4
  have hAw : w ≤ A * w := Nat.le_mul_of_pos_left w hA1
  have h3T : (0 : ℝ) < 3 ^ T := by positivity
  obtain ⟨X0, hX01, hX0⟩ := cterm_floor_eventually
    (hvm G le_rfl (A * w + a w + B.J₀) (by omega) T (η / (4 * 3 ^ T)) (by positivity))
  refine ⟨X0, fun X hX b => ?_⟩
  have hX1 : 1 ≤ X := le_trans hX01 hX
  obtain ⟨-, -, hN2⟩ := cterm_floor_two_mul hX1
  have key := hX0 X hX b
  have hsub : (Icc 1 ⌊2 * X⌋₊).filter (fun n =>
          ¬ ∃ l ∈ Icc (A * w + a w) (A * w + a w + w / 5), l + B.J₀ ≤ A * w + w ∧
            cTermMarkerTest B D (cTermR β P.natDegree w) l
              (cTermPt β (cF : ℝ) D (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))) ⊆
      (Icc 1 ⌊2 * X⌋₊).filter (fun n => ∀ i : Fin T, ¬ ∀ k,
            dZ (ctermY β (((intEval P n + b : ℤ) : ℝ) / (cF : ℝ))
              (ctermLev (A * w + a w + B.J₀) G i) k - B.P k) < ε') := by
    intro n hn
    rw [mem_filter] at hn ⊢
    refine ⟨hn.1, fun i hi => hn.2 ⟨A * w + a w + G * i, ?_, ?_, ?_⟩⟩
    · have : G * (i : ℕ) ≤ G * T := Nat.mul_le_mul_left G i.2.le
      rw [mem_Icc]; omega
    · have : G * (i : ℕ) ≤ G * T := Nat.mul_le_mul_left G i.2.le
      omega
    · have hR : A * w + a w + G * i + B.J₀ ≤ cTermR β P.natDegree w := by
        have : G * (i : ℕ) ≤ G * T := Nat.mul_le_mul_left G i.2.le
        unfold cTermR; rw [← hA]
        have : (A + 1) * w = A * w + w := by ring
        omega
      rw [cterm_marker_iff hβ B hD hR]
      intro k
      have := hi k
      have hlev : ctermLev (A * w + a w + B.J₀) G i = A * w + a w + G * i + B.J₀ := by
        unfold ctermLev; ring
      rw [hlev] at this
      exact lt_of_lt_of_le this (min_le_left _ _)
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans (key.trans ?_)
  have hqw := hqT w T (by
    have : 6 * G * (T + 1) = 6 * (G * T) + 6 * G := by ring
    have : 5 * (G * (T + 1)) = 5 * (G * T) + 5 * G := by ring
    omega)
  have hH0 : 0 ≤ (β ^ w : ℝ) ^ (-c01) := Real.rpow_nonneg (pow_nonneg (by linarith) w) _
  have hl4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  have hN0 : (0 : ℝ) ≤ ⌊2 * X⌋₊ := Nat.cast_nonneg _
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

end GelfondSarnak.PisotNumeration
