import GelfondSarnak.LocalLaws.RankPlltInvert
import GelfondSarnak.PisotNumeration.MasterCRowAssembly
import GelfondSarnak.PisotNumeration.CAperPhase
import GelfondSarnak.Barge.Main

/-!
# The full-torus bound for the off-centre hypothesis (`cllt:pllt`)

Paper, Section "The common local inversion": "For both samples the corresponding one-input
character theorem, `c:pisot-character` or `c:rank-character`, gives the full-torus bound
`O(L⁷exp(−cL‖Dx‖²))`, since `L = s log_β X`."

`pllt_offCentre_of_char` turns the one-input character bound (`S = {0}`, `Q = 0`, the full
progression, both weights) into `|E_X e(θz(P(n)+b))| ≤ A L⁷ exp(−cL‖Dθ‖²_𝕋)`, uniformly in the
shift `b`; `pllt_offCentre` provides it for both scores of `cllt:pllt`
(`masterCRowOne_holds`, `rankCharacter_holds`, with Barge's weak finiteness).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory

/-- `distZ = circleNorm` (a copy of `ost_distZ_eq_circleNorm`, `LocalLaws/OstLocalLawA.lean`). -/
theorem rank_distZ_eq_circleNorm (t : ℝ) : distZ t = GelfondSarnak.circleNorm t := by
  rw [distZ, GelfondSarnak.circleNorm_eq_abs_sub_round]

/-- From the one-input character bound to the full-torus bound on the normalized samples. -/
theorem pllt_offCentre_of_char {β : ℝ} (hβ : 1 < β) (z : ℤ → ℤ) (D : ℕ) (P : Polynomial ℚ)
    (hs : 1 ≤ P.natDegree) (hz : CCharScoreBound z D P {0} 0) :
    ∃ Aoff coff : ℝ, 0 < Aoff ∧ 0 < coff ∧ ∀ X : ℝ, 2 ≤ X → ∀ (ps : Bool) (b : ℕ) (θ : ℝ),
      ‖plawExpect ps X (fun n => e (θ * z (intEval P n + b)))‖ ≤
        Aoff * plawL β P.natDegree X ^ 7 *
          Real.exp (-coff * plawL β P.natDegree X * GelfondSarnak.circleNorm (D * θ) ^ 2) := by
  obtain ⟨c₂, hc₂, C, hC, hb⟩ := hz
  set s := P.natDegree with hsdef
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A₀ : ℝ := 6 * C / Real.log 2 * 64 * (Real.log β / s) ^ 7 with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  refine ⟨A₀ + 1, c₂ * Real.log β / s, by positivity, by positivity, ?_⟩
  intro X hX ps b θ
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hBl := PisotResidues.rc_baseline_lower ps hX
  have hBpos := baseline_pos ps hX
  have hch := hb X hX (mainSamplingWeight ps) (fullProgressionCut ⌊X⌋₊) (le_refl _)
    (Nat.floor_le hX0.le) (fun _ => b) (fun _ => θ) 0 (by simp) 0 (Finset.mem_singleton_self 0)
  simp only [fullProgressionCut_indices, Polynomial.eval_zero, zero_add, Finset.sum_singleton,
    add_zero, eR_eq_e] at hch
  set d : ℝ := distZ ((D : ℝ) * θ) with hd
  set Y : ℝ := X ^ (-(c₂ * d ^ 2)) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hX0.le _
  -- the normalized mean
  have h1 : ‖plawExpect ps X (fun n => e (θ * z (intEval P n + b)))‖ ≤
      C * X * Real.log (2 * X) ^ 6 * Y / (mainBaseline ⌊X⌋₊ ps : ℝ) := by
    unfold plawExpect
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hch hBpos.le
  have h2 : C * X * Real.log (2 * X) ^ 6 * Y / (mainBaseline ⌊X⌋₊ ps : ℝ) ≤
      6 * C / Real.log 2 * (Real.log (2 * X) ^ 6 * Real.log X) * Y := by
    have hnum : 0 ≤ C * X * Real.log (2 * X) ^ 6 * Y := by
      have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
      positivity
    have hlow : 0 < Real.log 2 / 6 * X / Real.log X := by positivity
    calc C * X * Real.log (2 * X) ^ 6 * Y / (mainBaseline ⌊X⌋₊ ps : ℝ)
        ≤ C * X * Real.log (2 * X) ^ 6 * Y / (Real.log 2 / 6 * X / Real.log X) :=
          div_le_div_of_nonneg_left hnum hlow hBl
      _ = 6 * C / Real.log 2 * (Real.log (2 * X) ^ 6 * Real.log X) * Y := by
          field_simp
  have h3 : Real.log (2 * X) ^ 6 * Real.log X ≤ 64 * Real.log X ^ 7 := by
    have e1 : Real.log (2 * X) = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
    have e2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have e3 : Real.log (2 * X) ≤ 2 * Real.log X := by rw [e1]; linarith
    have e4 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have e5 : Real.log (2 * X) ^ 6 ≤ (2 * Real.log X) ^ 6 := pow_le_pow_left₀ e4 e3 6
    calc Real.log (2 * X) ^ 6 * Real.log X ≤ (2 * Real.log X) ^ 6 * Real.log X :=
          mul_le_mul_of_nonneg_right e5 hlX.le
      _ = 64 * Real.log X ^ 7 := by ring
  have hLX : Real.log X = Real.log β / s * plawL β s X := by
    unfold plawL
    rw [Real.logb]
    field_simp
  have h4 : 6 * C / Real.log 2 * (Real.log (2 * X) ^ 6 * Real.log X) * Y ≤
      A₀ * plawL β s X ^ 7 * Y := by
    have hc0 : 0 ≤ 6 * C / Real.log 2 := by positivity
    calc 6 * C / Real.log 2 * (Real.log (2 * X) ^ 6 * Real.log X) * Y
        ≤ 6 * C / Real.log 2 * (64 * Real.log X ^ 7) * Y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc0) hY0
      _ = A₀ * plawL β s X ^ 7 * Y := by rw [hLX, hA₀]; ring
  have hYeq : Y = Real.exp (-(c₂ * Real.log β / s) * plawL β s X *
      GelfondSarnak.circleNorm ((D : ℝ) * θ) ^ 2) := by
    rw [hY, Real.rpow_def_of_pos hX0, ← rank_distZ_eq_circleNorm, ← hd, hLX]
    congr 1
    field_simp
  have hL0 : 0 ≤ plawL β s X := by
    unfold plawL
    exact mul_nonneg hs0.le (Real.logb_nonneg hβ (by linarith))
  have h5 : A₀ * plawL β s X ^ 7 * Y ≤ (A₀ + 1) * plawL β s X ^ 7 * Y := by
    have : 0 ≤ plawL β s X ^ 7 * Y := by positivity
    nlinarith
  rw [← hYeq]
  exact h1.trans (h2.trans (h4.trans h5))

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- The one-input character bound for both scores of `cllt:pllt` (`c:pisot-character`, case (P)
with `c = 1`, and `c:rank-character`), from Barge's weak finiteness. -/
theorem pllt_scoreCharBound (hP : IsPisot β) (hnon : ∀ n : ℤ, (n : ℝ) ≠ β) (z : ℤ → ℤ)
    (hz : PlltScore β z) (P : Polynomial ℚ) (hint : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) : CCharScoreBound z (resonanceD β) P {0} 0 := by
  rcases hz with hz | ⟨m, bstar, c, hm, hc, htr, hz⟩
  · subst hz
    have h := masterCRowOne_holds GelfondSarnak.Barge.weakFiniteness_holds
      ⟨β, hP, fun m hm => hnon m hm.symm, 1, ⟨1, by simp⟩, one_pos, P, hint, hdeg, hlead, {0},
        Finset.singleton_nonempty 0, fun _ => Finset.card_singleton 0⟩ 0
    exact (cchar_pisotCharacterBound_iff β 1 P {0} 0).1 h
  · subst hz
    exact rankCharacter_holds GelfondSarnak.Barge.weakFiniteness_holds β hP hnon m hm bstar c hc
      htr P hint hdeg hlead {0} (Finset.singleton_nonempty 0) (fun _ => Finset.card_singleton 0) 0

/-- The full-torus hypothesis of `pllt_inversion_core` for both scores, uniform in the shift
`b` and the sample. -/
theorem pllt_offCentre (hP : IsPisot β) (hnon : ∀ n : ℤ, (n : ℝ) ≠ β) (z : ℤ → ℤ)
    (hz : PlltScore β z) (P : Polynomial ℚ) (hint : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ Aoff coff : ℝ, 0 < Aoff ∧ 0 < coff ∧ ∀ X : ℝ, 2 ≤ X → ∀ (ps : Bool) (b : ℕ) (θ : ℝ),
      ‖plawExpect ps X (fun n => e (θ * z (intEval P n + b)))‖ ≤
        Aoff * plawL β P.natDegree X ^ 7 * Real.exp (-coff * plawL β P.natDegree X *
          GelfondSarnak.circleNorm ((resonanceD β : ℕ) * θ) ^ 2) :=
  pllt_offCentre_of_char hP.2.1 z (resonanceD β) P hdeg
    (pllt_scoreCharBound β hP hnon z hz P hint hdeg hlead)

end GelfondSarnak.LocalLaws
