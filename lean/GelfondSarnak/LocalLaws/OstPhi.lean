import GelfondSarnak.LocalLaws.OstSample
import GelfondSarnak.PisotNumeration.COstXMain

/-!
# The bound (cllt:o-phibound)

Paper, Appendix `pisot-laws.tex`, Theorem `cllt:o-llt`, (cllt:o-phibound):
"`|φ_X(t)| ≪ L^7 X^{−c‖dt‖²}` uniformly for real `t`", from Theorem `c:ostrowski-character`
with `S = {0}`, no twist and the weight `1` resp. `1_prime`, divided by `⌊X⌋` resp. `π(X)`.

* `ostPhiBound_holds : OstPhiBoundStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Targets

/-- `log(2X) ≤ (2/c) L` once `c log X ≤ L`, `X ≥ 2`. -/
theorem ost_log_two_le {c X L : ℝ} (hc : 0 < c) (hX : 2 ≤ X) (hL : c * Real.log X ≤ L) :
    Real.log (2 * X) ≤ 2 / c * L := by
  have hX0 : 0 < X := by linarith
  have h1 : Real.log (2 * X) = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
  have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have h3 : Real.log X ≤ L / c := by rw [le_div_iff₀ hc]; linarith
  have h4 : 2 / c * L = 2 * (L / c) := by ring
  rw [h1, h4]; linarith

/-- Paper: `cllt:o-llt`, (cllt:o-phibound). -/
theorem ostPhiBound_holds : OstPhiBoundStatement := by
  intro a A hb hdens P hPint hP1 hlead
  obtain ⟨c₂, hc₂, C, hC0, hchar⟩ :=
    ostrowskiCharacter_holds a A hb hdens P hPint hP1 hlead {0} (by simp) (fun _ => by simp) 0
  obtain ⟨c₁, C₁, X₁, hc₁, hcut⟩ := ostCutOrder_holds a A hb P.natDegree hP1
  refine ⟨c₂, 9 * C * (2 / c₁) ^ 7, max 3 X₁, hc₂, fun prime X hX b t => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX3
  obtain ⟨-, -, hLlow, -⟩ := hcut X (le_trans (le_max_right _ _) hX)
  set L := ostCut a P.natDegree X
  have hbnd := hchar X (by linarith) (ostWeight prime) (ostFullCut X) le_rfl le_rfl
    (fun _ => b) (fun _ => t) 0 (by simp) 0 (by simp)
  simp only [Polynomial.eval_zero, zero_add, Finset.sum_singleton, add_zero] at hbnd
  rw [ost_sample_sum prime hX0.le] at hbnd
  have hcard := ostSample_card_pos prime (by linarith : (2 : ℝ) ≤ X)
  have hcardR : (0 : ℝ) < (ostSample prime X).card := by exact_mod_cast hcard
  have hlow := ost_card_lower prime hX3
  -- rewrite `φ`
  have hphi : ‖ostPhi a P b prime X t‖ =
      ‖∑ n ∈ ostSample prime X, eR (t * (costxScore a (intEval P n + b) : ℝ))‖ /
        (ostSample prime X).card := by
    unfold ostPhi ostMeanC
    rw [norm_div, Complex.norm_natCast]
    congr 2
  rw [hphi, div_le_iff₀ hcardR]
  set E := X ^ (-(c₂ * distZ ((dAlpha a A : ℝ) * t) ^ 2))
  have hE : 0 ≤ E := by positivity
  have hlog2X := ost_log_two_le hc₁ (by linarith) hLlow
  have hlog2X1 : 1 ≤ Real.log (2 * X) := by
    have : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX0 (by linarith)
    linarith
  have hL0 : 0 ≤ 2 / c₁ * (L : ℝ) := by positivity
  have h7 : Real.log X * Real.log (2 * X) ^ 6 ≤ (2 / c₁ * L) ^ 7 := by
    have hlX : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX0 (by linarith)
    calc Real.log X * Real.log (2 * X) ^ 6 ≤ Real.log (2 * X) * Real.log (2 * X) ^ 6 :=
          mul_le_mul_of_nonneg_right hlX (by positivity)
      _ = Real.log (2 * X) ^ 7 := by ring
      _ ≤ (2 / c₁ * L) ^ 7 := pow_le_pow_left₀ (by linarith) hlog2X 7
  calc ‖∑ n ∈ ostSample prime X, eR (t * (costxScore a (intEval P n + b) : ℝ))‖
      ≤ C * X * Real.log (2 * X) ^ 6 * E := hbnd
    _ ≤ C * (9 * Real.log X * (ostSample prime X).card) * Real.log (2 * X) ^ 6 * E := by
        gcongr
    _ = 9 * C * (Real.log X * Real.log (2 * X) ^ 6) * E * (ostSample prime X).card := by ring
    _ ≤ 9 * C * (2 / c₁ * L) ^ 7 * E * (ostSample prime X).card := by gcongr
    _ = 9 * C * (2 / c₁) ^ 7 * (L : ℝ) ^ 7 * E * (ostSample prime X).card := by ring

end GelfondSarnak.LocalLaws
