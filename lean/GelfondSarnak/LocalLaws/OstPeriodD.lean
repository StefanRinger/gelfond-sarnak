import GelfondSarnak.LocalLaws.OstPeriodC

/-!
# Period constants, part D (the bounds for one residue class)

For `l₀ = k + 2` in the periodic tail and a fixed remainder `r`, uniformly in `n`:
`|log q_{k+np+r} − n log λ(0)|`, `|M_{k+np+r} − n(log λ)'(0)|` and
`|V_{k+np+r} − n(log λ)''(0)|` are bounded (`ost_period_core`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Matrix Filter Topology
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_period_core (hb : Bounded a A) {p N : ℕ} (hper : OstEventuallyPeriodic a p N)
    {k : ℕ} (hk : N ≤ k + 2) (r : ℕ) :
    ∃ K : ℝ, ∀ n : ℕ,
      |Real.log (q a (k + n * p + r)) - n * Real.log (ostPerron a (k + 2) p 0)| ≤ K ∧
      |ostWordMean a (k + n * p + r) - n * ostPerMu a (k + 2) p| ≤ K ∧
      |ostWordVar a (k + n * p + r) - n * ostPerSigma2 a (k + 2) p| ≤ K := by
  have hp : 1 ≤ p := hper.1
  obtain ⟨htr, hdet, hdisc, hdet0⟩ := ost_mat0_facts hb (by omega : 1 ≤ k + 2) hp
  obtain ⟨hΛ1, hΛ₂1, hΛneg, hΛlt, hΛ₂0, -, -⟩ := ost_roots_facts htr hdet hdisc hdet0
  set Λ := ostPerron a (k + 2) p with hΛdef
  set Λ₂ := ostPerron2 a (k + 2) p with hΛ₂def
  have hL0 : 1 < Λ 0 := hΛ1
  have hL20 : Λ₂ 0 < 1 := hΛ₂1
  have hneg : -(Λ 0) < Λ₂ 0 := hΛneg
  have hlt : Λ₂ 0 < Λ 0 := hΛlt
  have hne0 : Λ₂ 0 ≠ 0 := hΛ₂0
  have hL0pos : 0 < Λ 0 := by linarith
  have hΛa : AnalyticAt ℝ Λ 0 := ost_perron_analytic a (k + 2) p hdisc
  have hΛ₂a : AnalyticAt ℝ Λ₂ 0 := ost_perron2_analytic a (k + 2) p hdisc
  have hden : Λ 0 - Λ₂ 0 ≠ 0 := by linarith
  have hca : AnalyticAt ℝ (ostCr a k p r) 0 := by
    have : ostCr a k p r = fun t => (ostAr a (k + p + r) t - Λ₂ t * ostAr a (k + r) t) /
        (Λ t - Λ₂ t) := rfl
    rw [this]
    exact ((ostAr_analytic a _ 0).sub (hΛ₂a.mul (ostAr_analytic a _ 0))).div
      (hΛa.sub hΛ₂a) hden
  have hda : AnalyticAt ℝ (ostDr a k p r) 0 := by
    have : ostDr a k p r = fun t => (Λ t * ostAr a (k + r) t - ostAr a (k + p + r) t) /
        (Λ t - Λ₂ t) := rfl
    rw [this]
    exact ((hΛa.mul (ostAr_analytic a _ 0)).sub (ostAr_analytic a _ 0)).div
      (hΛa.sub hΛ₂a) hden
  have hρa : AnalyticAt ℝ (fun t => Λ₂ t / Λ t) 0 := hΛ₂a.div hΛa hL0pos.ne'
  set c := ostCr a k p r with hcdef
  set d := ostDr a k p r with hddef
  set ρ : ℝ → ℝ := fun t => Λ₂ t / Λ t with hρdef
  have hga : ∀ n : ℕ, AnalyticAt ℝ (fun t => c t + ρ t ^ n * d t) 0 :=
    fun n => hca.add ((hρa.pow n).mul hda)
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ostPerDisc a (k + 2) p t ∧ 0 < Λ t :=
    ((ost_perDisc_analytic a (k + 2) p 0).continuousAt.eventually (lt_mem_nhds hdisc)).and
      (hΛa.continuousAt.eventually (lt_mem_nhds hL0pos))
  have hdec : ∀ n : ℕ, ostAr a (k + n * p + r) =ᶠ[𝓝 0]
      fun t => Λ t ^ n * (c t + ρ t ^ n * d t) := by
    intro n
    filter_upwards [hnhds] with t ht
    rw [ost_decomp hb hper hk r ht.1 n]
    simp only [hρdef, div_pow]
    have : Λ t ^ n ≠ 0 := pow_ne_zero _ ht.2.ne'
    field_simp
    rfl
  -- values at zero
  set ρ0 := ρ 0 with hρ0def
  have hρ : |ρ0| < 1 := by
    simp only [hρ0def, hρdef]
    rw [abs_div, abs_of_pos hL0pos, div_lt_one hL0pos]
    exact abs_lt.mpr ⟨hneg, hlt⟩
  have hρne : ρ0 ≠ 0 := div_ne_zero hne0 hL0pos.ne'
  obtain ⟨B, hB0, hB⟩ := ost_pow_bounds hρ hρne
  have hq0 : ∀ n : ℕ, (q a (k + n * p + r) : ℝ) = Λ 0 ^ n * (c 0 + ρ0 ^ n * d 0) := by
    intro n
    rw [← ostAr_at_zero]
    exact (hdec n).eq_of_nhds
  have hc0 : 0 < c 0 := by
    simp only [hcdef, ostCr, ostAr_at_zero]
    apply div_pos _ (by linarith)
    have hq1 : (1 : ℝ) ≤ q a (k + r) := by exact_mod_cast cost_q_pos hb _
    have hq2 : (q a (k + r) : ℝ) ≤ q a (k + p + r) := by
      exact_mod_cast cost_q_mono hb (by omega)
    rcases le_or_gt (Λ₂ 0) 0 with h | h
    · nlinarith
    · nlinarith
  have hlow : ∀ n : ℕ, 1 / Λ 0 ^ n ≤ c 0 + ρ0 ^ n * d 0 := by
    intro n
    have h1 : (1 : ℝ) ≤ q a (k + n * p + r) := by exact_mod_cast cost_q_pos hb _
    have hP : 0 < Λ 0 ^ n := pow_pos hL0pos n
    rw [div_le_iff₀ hP]
    linarith [hq0 n]
  obtain ⟨gmin, hgmin0, hgmin⟩ := ost_gmin hc0 hρ hL0 hlow
  have hgmax : ∀ n : ℕ, c 0 + ρ0 ^ n * d 0 ≤ c 0 + |d 0| := by
    intro n
    have h1 : |ρ0 ^ n * d 0| ≤ |d 0| := by
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hρ.le)
    linarith [le_abs_self (ρ0 ^ n * d 0)]
  set K1 := |deriv c 0| + B * (|deriv ρ 0| * |d 0| + |deriv d 0|) with hK1
  set K2 := |deriv (deriv c) 0| + B * (|deriv ρ 0| ^ 2 * |d 0| + |deriv (deriv ρ) 0| * |d 0| +
    2 * |deriv ρ 0| * |deriv d 0| + |deriv (deriv d) 0|) with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨(|Real.log gmin| + |Real.log (c 0 + |d 0|)|) + K1 / gmin + (K2 / gmin + (K1 / gmin) ^ 2),
    fun n => ?_⟩
  set G0 := c 0 + ρ0 ^ n * d 0 with hG0
  have hG0pos : 0 < G0 := lt_of_lt_of_le hgmin0 (hgmin n)
  obtain ⟨hG1, hG2⟩ := ost_g_derivs hca hρa hda n
  obtain ⟨bG1, bG2⟩ := ost_G_bounds hB (deriv c 0) (deriv (deriv c) 0) (deriv ρ 0)
    (deriv (deriv ρ) 0) (d 0) (deriv d 0) (deriv (deriv d) 0) n
  set G1 := deriv (fun t => c t + ρ t ^ n * d t) 0 with hG1def
  set G2 := deriv (deriv (fun t => c t + ρ t ^ n * d t)) 0 with hG2def
  have aG1 : |G1| ≤ K1 := by rw [hG1]; exact bG1
  have aG2 : |G2| ≤ K2 := by rw [hG2]; exact bG2
  -- the relations for `A_L`
  have hq := hq0 n
  have hM : (q a (k + n * p + r) : ℝ) * ostWordMean a (k + n * p + r) =
      n * Λ 0 ^ (n - 1) * deriv Λ 0 * G0 + Λ 0 ^ n * G1 := by
    rw [← ostAr_deriv_zero hb, (hdec n).deriv_eq, ost_deriv_pow_mul hΛa (hga n) n]
  have hV : (q a (k + n * p + r) : ℝ) *
      (ostWordVar a (k + n * p + r) + ostWordMean a (k + n * p + r) ^ 2) =
      n * ((n - 1 : ℕ) : ℝ) * Λ 0 ^ (n - 2) * deriv Λ 0 ^ 2 * G0 +
        n * Λ 0 ^ (n - 1) * deriv (deriv Λ) 0 * G0 + 2 * n * Λ 0 ^ (n - 1) * deriv Λ 0 * G1 +
        Λ 0 ^ n * G2 := by
    rw [← ostAr_deriv2_zero hb, (hdec n).deriv.deriv_eq, ost_deriv2_pow_mul hΛa (hga n) n]
  obtain ⟨hm, hv⟩ := ost_period_alg n hL0pos hG0pos hq hM hV
  rw [ost_perMu_eq a (k + 2) p hdisc hL0pos]
  rw [ost_perSigma2_eq a (k + 2) p hdisc hL0pos]
  refine ⟨?_, ?_, ?_⟩
  · -- the logarithm
    have hlog : Real.log (q a (k + n * p + r)) = n * Real.log (Λ 0) + Real.log G0 := by
      rw [hq, Real.log_mul (pow_pos hL0pos n).ne' hG0pos.ne', Real.log_pow]
    rw [hlog, add_sub_cancel_left]
    have h1 : Real.log gmin ≤ Real.log G0 := Real.log_le_log hgmin0 (hgmin n)
    have h2 : Real.log G0 ≤ Real.log (c 0 + |d 0|) := Real.log_le_log hG0pos (hgmax n)
    have h3 := neg_abs_le (Real.log gmin)
    have h4 := le_abs_self (Real.log (c 0 + |d 0|))
    have h5 : 0 ≤ K1 / gmin := by positivity
    have h6 : 0 ≤ K2 / gmin + (K1 / gmin) ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (Real.log gmin), abs_nonneg (Real.log (c 0 + |d 0|))]
  · have hr : |G1 / G0| ≤ K1 / gmin := by
      rw [abs_div, abs_of_pos hG0pos]
      exact div_le_div₀ hK10 aG1 hgmin0 (hgmin n)
    rw [hm]
    have h5 : 0 ≤ |Real.log gmin| + |Real.log (c 0 + |d 0|)| := by positivity
    have h6 : 0 ≤ K2 / gmin + (K1 / gmin) ^ 2 := by positivity
    linarith
  · have hr1 : |G1 / G0| ≤ K1 / gmin := by
      rw [abs_div, abs_of_pos hG0pos]
      exact div_le_div₀ hK10 aG1 hgmin0 (hgmin n)
    have hr2 : |G2 / G0| ≤ K2 / gmin := by
      rw [abs_div, abs_of_pos hG0pos]
      exact div_le_div₀ hK20 aG2 hgmin0 (hgmin n)
    have hsq : (G1 / G0) ^ 2 ≤ (K1 / gmin) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hr1 2
    rw [hv]
    have h7 : |G2 / G0 - (G1 / G0) ^ 2| ≤ K2 / gmin + (K1 / gmin) ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg (G1 / G0))]
      linarith
    have h5 : 0 ≤ |Real.log gmin| + |Real.log (c 0 + |d 0|)| := by positivity
    have h6 : 0 ≤ K1 / gmin := by positivity
    linarith

end GelfondSarnak.LocalLaws
