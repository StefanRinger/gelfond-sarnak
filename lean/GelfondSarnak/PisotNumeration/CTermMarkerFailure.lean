import GelfondSarnak.PisotNumeration.CTermMarkC7

/-!
# Lemma `c:marker-failure`

Paper, Lemma `c:marker-failure`: the three assertions, assembled from `cterm_part_a`
(unweighted low failures), `cterm_part_b` (the `Λ`-weighted upper limit at fixed `w`) and
`cterm_part_c` (the upper image on `O(H)` intervals).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

/-- Paper: c:marker-failure. -/
theorem cTermMarkerFailure_holds : CTermMarkerFailure := by
  intro hW β _ hP hint c hcF hc P hPI hdeg hlc S _ _ M Fr B hB D hD
  obtain ⟨cF, rfl⟩ := hcF
  have hβ : 1 < β := hP.2.1
  obtain ⟨c0a, Ca, hc0a, -, hCa, w0a, hA⟩ := cterm_part_a hW hP hPI hdeg hlc hc Fr B hB hD
  obtain ⟨c0b, Cb, hc0b, hCb, w0b, hBb⟩ :=
    cterm_part_b hW hP (fun n h => hint n h.symm) hPI hdeg hlc cF hc Fr B hB hD
  obtain ⟨c1, Cc, hc1, hCc, w0c, hCp⟩ := cterm_part_c hW hP hPI hdeg hlc hc Fr B hB hD
  refine ⟨min c0a c0b, c1, Ca + Cb + Cc, lt_min hc0a hc0b, hc1,
    max (max w0a w0b) w0c, fun w hw => ⟨?_, ?_, ?_⟩⟩
  · intro X hX1 hXH b
    have hH1 : (1 : ℝ) ≤ β ^ w := one_le_pow₀ hβ.le
    have h1 := hA w (le_trans (le_max_left _ _) (le_of_max_le_left hw)) X hX1 hXH b
    refine h1.trans ?_
    have hm : (β ^ w : ℝ) ^ (-c0a) ≤ (β ^ w : ℝ) ^ (-min c0a c0b) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (neg_le_neg (min_le_left _ _))
    have hX0 : 0 ≤ X := by linarith
    have h2 : Ca * X * (β ^ w : ℝ) ^ (-c0a) ≤ Ca * X * (β ^ w : ℝ) ^ (-min c0a c0b) := by
      gcongr
    have h3 : 0 ≤ (Cb + Cc) * X * (β ^ w : ℝ) ^ (-min c0a c0b) := by positivity
    have e : (Ca + Cb + Cc) * X * (β ^ w : ℝ) ^ (-min c0a c0b) =
        Ca * X * (β ^ w : ℝ) ^ (-min c0a c0b) + (Cb + Cc) * X * (β ^ w : ℝ) ^ (-min c0a c0b) := by
      ring
    rw [e]
    linarith
  · intro η hη
    obtain ⟨X0, hX0⟩ := hBb w (le_trans (le_max_right _ _) (le_of_max_le_left hw)) η hη
    refine ⟨max X0 0, fun X hX b => ?_⟩
    have hXX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
    have hX0' : 0 ≤ X := le_trans (le_max_right _ _) hX
    refine (hX0 X hXX0 b).trans ?_
    have hH1 : (1 : ℝ) ≤ β ^ w := one_le_pow₀ hβ.le
    have hm : (β ^ w : ℝ) ^ (-c0b) ≤ (β ^ w : ℝ) ^ (-min c0a c0b) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (neg_le_neg (min_le_right _ _))
    have h2 : Cb * (β ^ w : ℝ) ^ (-c0b) + η ≤ (Ca + Cb + Cc) * (β ^ w : ℝ) ^ (-min c0a c0b) + η := by
      have h3 : 0 ≤ (Ca + Cc) * (β ^ w : ℝ) ^ (-min c0a c0b) := by positivity
      have h4 : Cb * (β ^ w : ℝ) ^ (-c0b) ≤ Cb * (β ^ w : ℝ) ^ (-min c0a c0b) := by gcongr
      have e : (Ca + Cb + Cc) * (β ^ w : ℝ) ^ (-min c0a c0b) =
          Cb * (β ^ w : ℝ) ^ (-min c0a c0b) + (Ca + Cc) * (β ^ w : ℝ) ^ (-min c0a c0b) := by ring
      rw [e]
      linarith
    exact mul_le_mul_of_nonneg_right h2 hX0'
  · intro X hX1 hXH b W₁ htop
    obtain ⟨m, a, E, hm, ha, ha0, ham, hE, hU⟩ :=
      hCp w (le_of_max_le_right hw) X hX1 hXH b W₁ htop
    have hH0 : (0 : ℝ) ≤ β ^ w := by positivity
    refine ⟨m, a, E, ?_, ha, ha0, ham, ?_, hU⟩
    · refine hm.trans ?_
      have : 0 ≤ (Ca + Cb) * β ^ w := by positivity
      have e : (Ca + Cb + Cc) * β ^ w = (Ca + Cb) * β ^ w + Cc * β ^ w := by ring
      rw [e]
      linarith
    · refine hE.trans ?_
      have h0 : 0 ≤ X * (β ^ w : ℝ) ^ (-c1) + β ^ w := by
        have : 0 ≤ X * (β ^ w : ℝ) ^ (-c1) := by
          have : 0 ≤ X := by linarith
          positivity
        linarith
      have : 0 ≤ (Ca + Cb) * (X * (β ^ w : ℝ) ^ (-c1) + β ^ w) := by positivity
      have e : (Ca + Cb + Cc) * (X * (β ^ w : ℝ) ^ (-c1) + β ^ w) =
          (Ca + Cb) * (X * (β ^ w : ℝ) ^ (-c1) + β ^ w) +
            Cc * (X * (β ^ w : ℝ) ^ (-c1) + β ^ w) := by ring
      rw [e]
      linarith

end GelfondSarnak.PisotNumeration
