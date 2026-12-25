import GelfondSarnak.PisotNumeration.CTermMarkReset

/-!
# The failure counts of the three low requirements

Paper, Lemma `c:marker-failure` (1).  For each requirement (a marker of the box `B` in the
lower band, the reset `ρ` in `[L, L + w/5)`, a marker in the upper band) we place `T ≍ w/G`
separated trials in its band and apply `cterm_band_H`: the number of `n ≤ 2X` whose input
`(P(n) + b)/c` fails the requirement is `O(XH^{−c₀})`, uniformly in `b`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cterm_one_le_A3 (s : ℕ) : 1 ≤ cTermA3 β s := by
  unfold cTermA3
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- The trial division `T = ⌊w/(kG)⌋`: `kGT ≤ w < kG(T + 1)`. -/
theorem cterm_div_facts (w k G : ℕ) (hk : 0 < k) (hG : 1 ≤ G) :
    k * (G * (w / (k * G))) ≤ w ∧ w < k * (G * (w / (k * G) + 1)) := by
  have h0 : 0 < k * G := Nat.mul_pos hk hG
  constructor
  · rw [← mul_assoc]; exact Nat.mul_div_le w (k * G)
  · rw [← mul_assoc]; exact Nat.lt_mul_div_succ w h0

open Classical in
/-- Paper: c:marker-failure (1), a band of marker trials: for every `a, e` with
`a + e ≤ 1` (fractions of `w`, `e ≥ 1/6`) the trials at the levels `Aw + ⌊aw⌋ + Gi`. -/
theorem cterm_marker_band (hβ : 1 < β) {P : Polynomial ℚ} (hPI : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {c : ℝ} (hc : 0 < c)
    (B : CTermBox β) (hB : 0 < B.ε) {D : ℕ} (hD : 0 < D) (a : ℕ → ℕ) (ha : ∀ w, a w ≤ 3 * w / 4) :
    ∃ c0 C : ℝ, 0 < c0 ∧ 0 < C ∧ ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w → ∀ X : ℝ, 1 ≤ X →
      β ^ w ≤ X ^ ((1 : ℝ) / (100 * ((cTermA3 β P.natDegree : ℝ) + 1))) → ∀ b : ℤ,
      ((((Icc 1 ⌊2 * X⌋₊).filter fun n =>
          ¬ ∃ l ∈ Icc (cTermA3 β P.natDegree * w + a w) (cTermA3 β P.natDegree * w + a w + w / 5),
            l + B.J₀ ≤ cTermA3 β P.natDegree * w + w ∧
            cTermMarkerTest B D (cTermR β P.natDegree w) l
              (cTermPt β c D (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))).card : ℕ) : ℝ) ≤
        C * X * (β ^ w : ℝ) ^ (-c0) := by
  set A := cTermA3 β P.natDegree with hA
  have hA1 : 1 ≤ A := cterm_one_le_A3 _
  set ε' := min B.ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hB (by norm_num)
  obtain ⟨G, c0, C, w0, hG1, hc0, hC, hband⟩ :=
    cterm_band_H hβ hPI hdeg hlc hc hε'0 (min_le_right _ _) B.P A hA1
  refine ⟨c0, C, hc0, hC, max w0 (20 * B.J₀ + 20), fun w hw X hX hHX b => ?_⟩
  have hw0 : w0 ≤ w := le_of_max_le_left hw
  have hwJ : 20 * B.J₀ + 20 ≤ w := le_of_max_le_right hw
  set T := w / (5 * G) with hT
  obtain ⟨hT1, hT2⟩ := cterm_div_facts w 5 G (by norm_num) hG1
  rw [← hT] at hT1 hT2
  have haw := ha w
  have hGT : G * T ≤ w / 5 := by rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith
  have hw5 : w / 5 * 5 ≤ w := Nat.div_mul_le_self w 5
  have hw34 : 3 * w / 4 * 4 ≤ 3 * w := Nat.div_mul_le_self (3 * w) 4
  have key := hband w hw0 X hX hHX (A * w + a w + B.J₀) T (by omega) (by
    have : (A + 1) * w = A * w + w := by ring
    omega) (by
    have : 6 * G * (T + 1) = 6 * (G * (T + 1)) := by ring
    have : 5 * (G * (T + 1)) ≤ 6 * (G * (T + 1)) := by omega
    omega) b
  refine le_trans ?_ key
  apply Nat.cast_le.2
  apply card_le_card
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

end GelfondSarnak.PisotNumeration
