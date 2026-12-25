import GelfondSarnak.LocalLaws.OstCompareI
import GelfondSarnak.LocalLaws.OstCompareAsymp
import GelfondSarnak.LocalLaws.OstMomPhase

/-!
# (cllt:o-compare)

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions", display (cllt:o-compare):
for `0 ≤ r ≤ D`, `i_1, …, i_r ∈ 𝓘` and `j ∈ [d]`,
`E[e(jz(V)/d) ∏_l d_{i_l}(V)] = ρ̂_X(j) E ∏_l d_{i_l}(U) + O(exp(−c₂(log L)^4))`.

The proof follows the paper: the digit and arc readouts (`OstReadout.lean`) are smoothed
with Lemma `a:readout-smoothing` (`readoutSmoothing_holds`), the smoothed products
are multiplied out, the exact zeros `k = 0`, `λ = 0` agree on both sides (`T₀`), the other
frequencies are bounded by (cllt:o-momphase) on the `V` side and by geometric sums with
(cllt:o-gap) on the `U` side. Finally `D log K = O((log L)^6) = o(w)` and
`D log A = o(log K)`; the constants are `c₂ = 1/16`, `C = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix UnitAddTorus
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

theorem OstMomAt.mono {a : ℕ → ℕ} {A : ℕ} {P : Polynomial ℚ} {b : ℕ} {prime : Bool} {X : ℝ}
    {L : ℕ} {η η' : ℝ} (h : OstMomAt a A P b prime X L η) (hη : η ≤ η') :
    OstMomAt a A P b prime X L η' :=
  fun r hr i hi kk hkk k hk hne aa => (h r hr i hi kk hkk k hk hne aa).trans hη

/-- The eventual inequalities of (cllt:o-compare). -/
theorem ost_cmp_eventually {A : ℕ} (hA : 1 ≤ A) {G c C : ℝ} (hG : 0 < G) (hc : 0 < c)
    (hC : 0 < C) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      2 ≤ Real.log L ∧ 16 ≤ ostW L ∧
      (A : ℝ) ^ ostDm L * G * ostDm L * (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        Real.exp (-(Real.log L ^ 4 / 16)) / 3 ∧
      (A : ℝ) ^ ostDm L * G * ostDm L * (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) *
        Real.exp (-(c * ostW L)) ≤ Real.exp (-(Real.log L ^ 4 / 16)) / 3 ∧
      (A : ℝ) ^ ostDm L * G * Real.exp (-(L / C)) ≤ Real.exp (-(Real.log L ^ 4 / 16)) / 3 := by
  set M₁ := (|Real.log (3 * G)| + 4 * (1 + Real.log A)) * 16
  set M₂ := (4 * Real.log A + 49 + |Real.log (3 * G)|) / c
  set M₃ := 120 * C * (4 * Real.log A + 1 + |Real.log (3 * G)|)
  set y₀ := max 2 (max M₁ (max M₂ M₃))
  refine ⟨⌈Real.exp y₀⌉₊ + 1, fun L hL => ?_⟩
  have hLe : Real.exp y₀ ≤ L := by
    have := Nat.le_ceil (Real.exp y₀)
    have h2 : ((⌈Real.exp y₀⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈Real.exp y₀⌉₊ ≤ L)
    linarith
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hy : y₀ ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have hy2 : 2 ≤ Real.log L := le_trans (le_max_left _ _) hy
  have hy1 : 1 ≤ Real.log L := by linarith
  have hyy : Real.log L ≤ Real.log L ^ 2 := by nlinarith
  have hM₁ : M₁ ≤ Real.log L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hM₂ : M₂ ≤ Real.log L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hy
  have hM₃ : M₃ ≤ Real.log L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hy
  refine ⟨hy2, ?_, ost_cmp_a hA hG hy1 (hM₁.trans hyy), ost_cmp_b hA hG hc hy1 (hM₂.trans hyy),
    ost_cmp_c hA hG hC hL0 hy1 hM₃⟩
  have h8 : (2 : ℝ) ^ 8 ≤ Real.log L ^ 8 := pow_le_pow_left₀ (by norm_num) hy2 8
  have : (16 : ℝ) ≤ ostW L := le_trans (by norm_num) (h8.trans (ost_w_ge L))
  exact_mod_cast this

theorem ost_pw_facts {K : ℝ} (hK : 1 ≤ K) {r D : ℕ} (hrD : r ≤ D) :
    K ≤ (2 * K + 1) ^ (2 * D + 3) ∧ K ^ 2 ≤ (2 * K + 1) ^ (2 * D + 3) ∧
      K ^ 3 ≤ (2 * K + 1) ^ (2 * D + 3) ∧
      (2 * K + 1) * ((2 * K + 1) ^ 2) ^ r ≤ (2 * K + 1) ^ (2 * D + 3) ∧
      K * ((2 * K + 1) ^ 2) ^ r ≤ (2 * K + 1) ^ (2 * D + 3) := by
  have hW1 : 1 ≤ 2 * K + 1 := by linarith
  have hKW : K ≤ 2 * K + 1 := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hp : ∀ n, n ≤ 2 * D + 3 → (2 * K + 1) ^ n ≤ (2 * K + 1) ^ (2 * D + 3) :=
    fun n hn => pow_le_pow_right₀ hW1 hn
  have hWr : (2 * K + 1) * ((2 * K + 1) ^ 2) ^ r ≤ (2 * K + 1) ^ (2 * D + 3) := by
    rw [← pow_mul, ← pow_succ']; exact hp _ (by omega)
  refine ⟨?_, ?_, ?_, hWr, ?_⟩
  · exact hKW.trans ((pow_one _).symm.le.trans (hp 1 (by omega)))
  · exact (pow_le_pow_left₀ hK0 hKW 2).trans (hp 2 (by omega))
  · exact (pow_le_pow_left₀ hK0 hKW 3).trans (hp 3 (by omega))
  · exact (mul_le_mul_of_nonneg_right hKW (by positivity)).trans hWr

theorem ost_t_arc {Ar AD D k8 ε m Ca Ba K Pw η Cm : ℝ} (hAr : 0 ≤ Ar) (hArD : Ar ≤ AD)
    (hD1 : 1 ≤ D) (hk8 : 0 ≤ k8) (hm : 0 ≤ m) (hCa : 0 ≤ Ca) (hBa : 0 ≤ Ba)
    (hK0 : 0 ≤ K) (hKP : K ≤ Pw) (hη0 : 0 ≤ η) (hη : η ≤ Cm * ε) :
    Ar * (m * (Ca * (Ba * k8 + K * η))) ≤ AD * (m * Ca * Ba) * D * k8 + AD * (m * Ca * Cm) * D * Pw * ε := by
  have hPw0 : 0 ≤ Pw := hK0.trans hKP
  have hCmε : 0 ≤ Cm * ε := hη0.trans hη
  have e1 : Ba * k8 ≤ Ba * k8 * D := le_mul_of_one_le_right (mul_nonneg hBa hk8) hD1
  have e2 : K * η ≤ Pw * (Cm * ε) * D :=
    (mul_le_mul hKP hη hη0 hPw0).trans (le_mul_of_one_le_right (mul_nonneg hPw0 hCmε) hD1)
  have hin : m * (Ca * (Ba * k8 + K * η)) ≤ m * (Ca * (Ba * k8 * D + Pw * (Cm * ε) * D)) := by
    gcongr
  have hin0 : 0 ≤ m * (Ca * (Ba * k8 + K * η)) := by positivity
  calc Ar * (m * (Ca * (Ba * k8 + K * η))) ≤ AD * (m * (Ca * (Ba * k8 * D + Pw * (Cm * ε) * D))) :=
        mul_le_mul hArD hin hin0 (hAr.trans hArD)
    _ = _ := by ring

theorem ost_t_dig {Ar AD rr D k8 ε Cd Bd K Pw η ηU Cm Cdu : ℝ} (hAr : 0 ≤ Ar) (hArD : Ar ≤ AD)
    (hr0 : 0 ≤ rr) (hrD : rr ≤ D) (hk8 : 0 ≤ k8) (hε : 0 ≤ ε) (hCd : 0 ≤ Cd) (hBd : 0 ≤ Bd)
    (hK2 : K ^ 2 ≤ Pw) (hK3 : K ^ 3 ≤ Pw) (hη0 : 0 ≤ η) (hη : η ≤ Cm * ε)
    (hηU0 : 0 ≤ ηU) (hηU : ηU ≤ K * ε / (2 * Cdu)) (hCdu : 0 < Cdu) :
    Ar * (rr * (Cd * (Bd * k8 + K ^ 2 * (η + ηU)))) ≤
      AD * (Cd * Bd) * D * k8 + AD * (Cd * (Cm + 1 / (2 * Cdu))) * D * Pw * ε := by
  have hCmε : 0 ≤ Cm * ε := hη0.trans hη
  have e1 : K ^ 2 * η ≤ Pw * (Cm * ε) := mul_le_mul hK2 hη hη0 ((sq_nonneg K).trans hK2)
  have e2 : K ^ 2 * ηU ≤ Pw * (ε / (2 * Cdu)) := by
    calc K ^ 2 * ηU ≤ K ^ 2 * (K * ε / (2 * Cdu)) := mul_le_mul_of_nonneg_left hηU (sq_nonneg K)
      _ = K ^ 3 * (ε / (2 * Cdu)) := by ring
      _ ≤ Pw * (ε / (2 * Cdu)) := mul_le_mul_of_nonneg_right hK3 (by positivity)
  have hin : Bd * k8 + K ^ 2 * (η + ηU) ≤ Bd * k8 + (Pw * (Cm * ε) + Pw * (ε / (2 * Cdu))) := by
    rw [mul_add]; linarith
  have hin0 : 0 ≤ Cd * (Bd * k8 + K ^ 2 * (η + ηU)) := by positivity
  have h1 : rr * (Cd * (Bd * k8 + K ^ 2 * (η + ηU))) ≤
      D * (Cd * (Bd * k8 + (Pw * (Cm * ε) + Pw * (ε / (2 * Cdu))))) :=
    mul_le_mul hrD (mul_le_mul_of_nonneg_left hin hCd) hin0 (hr0.trans hrD)
  calc Ar * (rr * (Cd * (Bd * k8 + K ^ 2 * (η + ηU))))
      ≤ AD * (D * (Cd * (Bd * k8 + (Pw * (Cm * ε) + Pw * (ε / (2 * Cdu)))))) :=
        mul_le_mul hArD h1 (by positivity) (hAr.trans hArD)
    _ = _ := by field_simp

theorem ost_t_theta {Ar AD D ε m W Pw ηθ Cm : ℝ} (hAr : 0 ≤ Ar) (hArD : Ar ≤ AD)
    (hD1 : 1 ≤ D) (hm : 0 ≤ m) (hW0 : 0 ≤ W) (hWP : W ≤ Pw) (hθ0 : 0 ≤ ηθ) (hθ : ηθ ≤ Cm * ε) :
    Ar * (m * (ηθ * W)) ≤ AD * (m * Cm) * D * Pw * ε := by
  have hCmε : 0 ≤ Cm * ε := hθ0.trans hθ
  have hPw0 : 0 ≤ Pw := hW0.trans hWP
  have e1 : ηθ * W ≤ Cm * ε * Pw * D :=
    (mul_le_mul hθ hWP hW0 hCmε).trans (le_mul_of_one_le_right (mul_nonneg hCmε hPw0) hD1)
  calc Ar * (m * (ηθ * W)) ≤ AD * (m * (Cm * ε * Pw * D)) :=
        mul_le_mul hArD (mul_le_mul_of_nonneg_left e1 hm) (by positivity) (hAr.trans hArD)
    _ = _ := by ring

theorem ost_t_L {Ar AD rr D ε K W Pw ηL A4 : ℝ} (hAr : 0 ≤ Ar) (hArD : Ar ≤ AD)
    (hr0 : 0 ≤ rr) (hrD : rr ≤ D) (hε : 0 ≤ ε) (hA4 : 0 ≤ A4) (hK0 : 0 ≤ K) (hW0 : 0 ≤ W)
    (hKW : K * W ≤ Pw) (hL0 : 0 ≤ ηL) (hL : ηL ≤ A4 * rr * K * ε) :
    Ar * (ηL * W) ≤ AD * A4 * D * Pw * ε := by
  have hD0' : 0 ≤ D := hr0.trans hrD
  have e1 : ηL * W ≤ A4 * D * ε * Pw := by
    calc ηL * W ≤ A4 * rr * K * ε * W := mul_le_mul_of_nonneg_right hL hW0
      _ = A4 * rr * ε * (K * W) := by ring
      _ ≤ A4 * D * ε * Pw := by gcongr
  have hD0 : 0 ≤ D := hr0.trans hrD
  calc Ar * (ηL * W) ≤ AD * (A4 * D * ε * Pw) :=
        mul_le_mul hArD e1 (by positivity) (hAr.trans hArD)
    _ = _ := by ring

theorem ost_t_neg {Ar AD n₀ N e : ℝ} (hAr : 0 ≤ Ar) (hArD : Ar ≤ AD) (hn₀ : 0 ≤ n₀) (hN : 0 < N)
    (hNe : 1 / N ≤ 18 * e) : 2 * Ar * n₀ / N ≤ AD * (36 * n₀) * e := by
  have h1 : 2 * Ar * n₀ / N = 2 * Ar * n₀ * (1 / N) := by ring
  rw [h1]
  have hAD : 0 ≤ AD := hAr.trans hArD
  calc 2 * Ar * n₀ * (1 / N) ≤ 2 * AD * n₀ * (18 * e) := by gcongr
    _ = _ := by ring

theorem ost_cmp_4DK {AD G D K Pw ε W E : ℝ} (hAD : 1 ≤ AD) (hG : 4 ≤ G) (hD : 1 ≤ D)
    (hK : 0 ≤ K) (hKP : K ≤ Pw) (hε : 0 < ε) (hW : 0 < W) (hWε : 1 / W ≤ ε)
    (hE : AD * G * D * Pw * ε ≤ E / 3) (hE1 : E ≤ 1) : 4 * D * K < W := by
  have hPw : 0 ≤ Pw := hK.trans hKP
  have h1 : 4 * K ≤ G * Pw := mul_le_mul hG hKP hK (by linarith)
  have h3 : D * (4 * K) ≤ D * (G * Pw) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : D * (G * Pw) ≤ AD * (D * (G * Pw)) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) (mul_nonneg (by linarith) hPw)) hAD
  have h2 : 4 * D * K ≤ AD * G * D * Pw := by linarith only [h3, h4]
  have h5 : 4 * D * K * ε ≤ E / 3 := (mul_le_mul_of_nonneg_right h2 hε.le).trans hE
  have h6 : 1 ≤ ε * W := by rwa [div_le_iff₀ hW] at hWε
  have h0 : 0 ≤ 4 * D * K := by positivity
  have h7 : 4 * D * K ≤ 4 * D * K * ε * W := by
    have := mul_le_mul_of_nonneg_left h6 h0
    linarith only [this]
  have h8 : 4 * D * K * ε * W ≤ E / 3 * W := mul_le_mul_of_nonneg_right h5 hW.le
  have h9 : E / 3 * W < W := by
    have : E / 3 < 1 := by linarith
    have := mul_lt_mul_of_pos_right this hW
    linarith only [this]
  linarith only [h7, h8, h9]

/-- Paper: `cllt:o-llt`, proof, (cllt:o-compare), with `c₂ = 1/16` and `C = 1`. -/
theorem ostCompare_holds : OstCompareStatement := by
  intro a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC
  have hA1 : 1 ≤ A := ost_one_le_A hb
  have hm : 1 ≤ ostB P * dAlpha a A := Nat.mul_pos (Nat.factorial_pos _) (cost_dAlpha_pos hb)
  obtain ⟨c₃, Cm, X₁, hc₃, hmom⟩ := ostMomPhase_holds a A hb hdens P hPint hP1 hlead C₀ hC₀
  obtain ⟨Ca, Ba, hCa, hBa, harc⟩ := ost_arc_smooth readoutSmoothing_holds hb j₀ rS sS
  obtain ⟨Cd, Bd, hCd, hBd, hdig⟩ := ost_digit_smooth readoutSmoothing_holds A
  obtain ⟨Cdu, hCdu, hdual⟩ := ost_dual A
  obtain ⟨n₀, hn₀⟩ := ost_neg_count hPint hP1 hlead
  obtain ⟨c₁, C₁, X₂, hc₁, hcut⟩ := ostCutOrder_holds a A hb P.natDegree hP1
  obtain ⟨Cm', hCm'⟩ : ∃ x : ℝ, x = max Cm 1 := ⟨_, rfl⟩
  have hCm'1 : 1 ≤ Cm' := hCm' ▸ le_max_right _ _
  have hCmCm' : Cm ≤ Cm' := hCm' ▸ le_max_left _ _
  obtain ⟨mR, hmR⟩ : ∃ x : ℝ, x = ((ostB P * dAlpha a A : ℕ) : ℝ) := ⟨_, rfl⟩
  have hmR0 : 0 ≤ mR := hmR ▸ Nat.cast_nonneg _
  obtain ⟨G₁, hG₁⟩ : ∃ x : ℝ, x = mR * Ca * Ba + 2 * (Cd * Bd) := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ x : ℝ,
    x = mR * Ca * Cm' + 2 * (Cd * (Cm' + 1 / (2 * Cdu))) + mR * Cm' + 4 * ((A : ℝ) + 1) :=
    ⟨_, rfl⟩
  have hG₁0 : 0 ≤ G₁ := by rw [hG₁]; have : (0 : ℝ) ≤ Bd := by linarith
                           positivity
  have hG₂0 : 0 ≤ G₂ := by rw [hG₂]; have : (0 : ℝ) ≤ Cm' := by linarith
                           positivity
  have hG₃0 : (0 : ℝ) ≤ 36 * (n₀ : ℝ) := by positivity
  obtain ⟨G, hG⟩ : ∃ x : ℝ, x = G₁ + G₂ + 36 * (n₀ : ℝ) + 4 := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; linarith
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = min c₃ 0.3 := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min hc₃ (by norm_num)
  have hcc₃ : c ≤ c₃ := hc ▸ min_le_left _ _
  have hc03 : c ≤ 0.3 := hc ▸ min_le_right _ _
  obtain ⟨C₁', hC₁'⟩ : ∃ x : ℝ, x = max C₁ 1 := ⟨_, rfl⟩
  have hC₁'1 : 1 ≤ C₁' := hC₁' ▸ le_max_right _ _
  have hC₁C₁' : C₁ ≤ C₁' := hC₁' ▸ le_max_left _ _
  obtain ⟨L₀, hL₀⟩ := ost_cmp_eventually hA1 hG0 hc0 (show (0 : ℝ) < 2 * C₁' by positivity)
  refine ⟨1 / 16, 1, max (max X₁ X₂) (max 3 (Real.exp (L₀ / c₁))), by norm_num, ?_⟩
  intro prime X hX b hbX r hr i hi j hj
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX0 : 0 < X := by linarith
  obtain ⟨-, -, hL1, hL2⟩ := hcut X hXX₂
  have hmomX := hmom prime X hXX₁ b hbX
  clear hmom
  generalize hLdef : ostCut a P.natDegree X = L at hL1 hL2 hr hi hmomX ⊢
  have hLL₀ : L₀ ≤ L := by
    have h1 : L₀ / c₁ ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have h2 : (L₀ : ℝ) ≤ L := by
      rw [div_le_iff₀ hc₁] at h1; linarith
    exact_mod_cast h2
  obtain ⟨hy2, hw16, hEa', hEb', hEc'⟩ := hL₀ L hLL₀
  have hD1r : (1 : ℝ) ≤ ostDm L := by
    have := ost_D_ge (L := L) (by linarith); linarith
  have hD1 : 1 ≤ ostDm L := by exact_mod_cast hD1r
  have hK1r : (1 : ℝ) ≤ ostKc L := ost_K_one L
  have hK2 : 2 ≤ ostKc L := by
    have h1 := ost_K_ge L
    have h2 : (2 : ℝ) ≤ Real.exp (Real.log L ^ 4) := by
      have : (1 : ℝ) ≤ Real.log L ^ 4 := one_le_pow₀ (by linarith)
      have h3 := Real.add_one_le_exp (Real.log L ^ 4)
      linarith
    exact_mod_cast h2.trans h1
  have hK1 : 1 ≤ ostKc L := by omega
  have hNpos : 0 < (ostSample prime X).card := ostSample_card_pos prime (by linarith)
  have hN0 : (0 : ℝ) < (ostSample prime X).card := Nat.cast_pos.mpr hNpos
  have hQ1 : 1 ≤ q a L := cost_q_pos hb L
  have hQ0 : (0 : ℝ) < q a L := by exact_mod_cast hQ1
  -- (cllt:o-momphase) at `X`
  have hM : OstMomAt a A P b prime X L (Cm' * Real.exp (-(c₃ * ostW L))) := by
    refine OstMomAt.mono (fun r' hr' i' hi' kk hkk k hk hne aa =>
      hmomX r' hr' i' hi' kk hkk k hk hne aa) ?_
    exact mul_le_mul_of_nonneg_right hCmCm' (Real.exp_pos _).le
  -- the error scales
  obtain ⟨ε, hε⟩ : ∃ x : ℝ, x = Real.exp (-(c * ostW L)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ Real.exp_pos _
  have hη0 : 0 ≤ Cm' * Real.exp (-(c₃ * ostW L)) := by
    have : (0 : ℝ) ≤ Cm' := by linarith
    positivity
  have hηε : Cm' * Real.exp (-(c₃ * ostW L)) ≤ Cm' * ε := by
    rw [hε]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.exp_le_exp.mpr
    have : c * ostW L ≤ c₃ * ostW L := mul_le_mul_of_nonneg_right hcc₃ (Nat.cast_nonneg _)
    linarith
  have hW0 : (0 : ℝ) < 2 ^ (ostW L / 2) := by positivity
  have hWε : 1 / (2 : ℝ) ^ (ostW L / 2) ≤ ε := by
    have h1 := ost_W2_ge (ostW L)
    have hw16r : (16 : ℝ) ≤ ostW L := by exact_mod_cast hw16
    have h2 : Real.exp (c * ostW L) ≤ 2 ^ (ostW L / 2) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) h1
      have : c * ostW L ≤ 0.3 * ostW L := mul_le_mul_of_nonneg_right hc03 (by linarith)
      linarith
    rw [hε, Real.exp_neg, div_le_iff₀ hW0, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), one_mul]
    exact h2
  have hAr1 : (1 : ℝ) ≤ (A : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hA1)
  have hAD1 : (1 : ℝ) ≤ (A : ℝ) ^ ostDm L := one_le_pow₀ (by exact_mod_cast hA1)
  have hArD : (A : ℝ) ^ r ≤ (A : ℝ) ^ ostDm L := pow_le_pow_right₀ (by exact_mod_cast hA1) hr
  have hrD : (r : ℝ) ≤ ostDm L := by exact_mod_cast hr
  obtain ⟨hPK, hPK2, hPK3, hPW, hPKW⟩ := ost_pw_facts hK1r hr
  have hE1 : Real.exp (-(Real.log L ^ 4 / 16)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ Real.log L ^ 4 := by positivity
    linarith)
  have h4DK : 4 * (ostDm L : ℝ) * ostKc L < 2 ^ (ostW L / 2) :=
    ost_cmp_4DK hAD1 (by linarith) hD1r (by linarith) hPK hε0 hW0 hWε (hε ▸ hEb') hE1
  have hW4 : 4 * (ostKc L : ℝ) < 2 ^ (ostW L / 2) := by
    have : 4 * (ostKc L : ℝ) * 1 ≤ 4 * (ostKc L : ℝ) * ostDm L :=
      mul_le_mul_of_nonneg_left hD1r (by linarith)
    linarith only [this, h4DK]
  have hW4r : 4 * (r : ℝ) * ostKc L < 2 ^ (ostW L / 2) := by
    have : 4 * (ostKc L : ℝ) * r ≤ 4 * (ostKc L : ℝ) * ostDm L :=
      mul_le_mul_of_nonneg_left hrD (by linarith)
    linarith only [this, h4DK]
  -- positions
  have hiw : ∀ l, ostW L ≤ i l ∧ i l < L - ostW L := fun l => Finset.mem_Ico.mp (hi l)
  have hi1 : ∀ l, 1 ≤ i l := fun l => by have := (hiw l).1; omega
  have hq : ∀ l, (ostKc L : ℝ) < q a (i l + 1) := by
    intro l
    have := ost_pow_le_q hb (i l + 1)
    have h2 : 2 ^ (ostW L / 2) ≤ 2 ^ ((i l + 1) / 2) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (by have := (hiw l).1; omega))
    have h3 : (2 : ℝ) ^ (ostW L / 2) ≤ q a (i l + 1) := by exact_mod_cast h2.trans this
    linarith
  -- the frequency errors
  obtain ⟨ηU, hηU⟩ : ∃ x : ℝ, x = (ostKc L : ℝ) / (2 * Cdu * 2 ^ (ostW L / 2)) := ⟨_, rfl⟩
  have hηU0 : 0 ≤ ηU := by rw [hηU]; positivity
  have hηUε : ηU ≤ ostKc L * ε / (2 * Cdu) := by
    rw [hηU, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 ≤ ε * 2 ^ (ostW L / 2) := by rwa [div_le_iff₀ hW0] at hWε
    have h0 : 0 ≤ (ostKc L : ℝ) * (2 * Cdu) := by positivity
    have := mul_le_mul_of_nonneg_left h1 h0
    linarith only [this]
  obtain ⟨ηL, hηL⟩ : ∃ x : ℝ, x = 4 * ((A : ℝ) + 1) * r * ostKc L / 2 ^ (ostW L / 2) :=
    ⟨_, rfl⟩
  have hηL0 : 0 ≤ ηL := by rw [hηL]; positivity
  have hηLε : ηL ≤ 4 * ((A : ℝ) + 1) * r * ostKc L * ε := by
    rw [hηL, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hWε (by positivity)
  have hEa := harc P b j (ostKc L) (ostSample prime X) _ (fun n => (ostV P b n : ℝ))
    (Cm' * Real.exp (-(c₃ * ostW L))) hN0 le_rfl hK2 (ost_eta_arc hM)
  have hEdV : ∀ l, (∑ n ∈ ostSample prime X,
      ‖ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n)) -
        fejerSmooth (ostKc L) (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))‖) /
      ((ostSample prime X).card : ℝ) ≤
      Cd * (Bd * (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) +
        (ostKc L : ℝ) ^ 2 * (Cm' * Real.exp (-(c₃ * ostW L)) + ηU)) := fun l =>
    hdig a hb (i l) (ostKc L) (hi1 l) (ostSample prime X) _ (fun n => (ostV P b n : ℝ))
      _ hN0 le_rfl hK2 (fun κ hκ hκK =>
        (ost_eta_digitV hb hM hD1 (hi l) (hq l) κ hκ hκK).trans (le_add_of_nonneg_right hηU0))
  have hEdU : ∀ l, (∑ v ∈ range (q a L),
      ‖ostDigitRd a A (i l) (ostYD a (i l + 1) v) -
        fejerSmooth (ostKc L) (ostDigitRd a A (i l)) (ostYD a (i l + 1) v)‖) / (q a L : ℝ) ≤
      Cd * (Bd * (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) +
        (ostKc L : ℝ) ^ 2 * (Cm' * Real.exp (-(c₃ * ostW L)) + ηU)) := fun l =>
    hdig a hb (i l) (ostKc L) (hi1 l) (range (q a L)) _ (fun v => (v : ℝ))
      _ hQ0 (by simp) hK2 (fun κ hκ hκK => by
        have := ost_eta_digitU hb hCdu (hdual a hb) (hiw l).1 (hiw l).2 hW4 κ hκ hκK
        rw [← hηU] at this
        exact this.trans (le_add_of_nonneg_left hη0))
  have hθ := ost_eta_theta hM hm hNpos hr i hi
  have hLm := ost_eta_L (a := a) (A := A) hb (L := L) i hiw hW4r
  rw [← hηL] at hLm
  have core := ost_compare_core hb hRC hPint prime X b j hK1 i hi1 hQ1 hNpos (hn₀ _ b)
    hη0 hηL0 hEa hEdV hEdU hθ hLm
  refine le_trans core ?_
  -- the asymptotic bound
  have hk80 : (0 : ℝ) ≤ (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
  have hAr0 : (0 : ℝ) ≤ (A : ℝ) ^ r := by positivity
  have hBa0 : (0 : ℝ) ≤ Ba := by linarith
  have hBd0 : (0 : ℝ) ≤ Bd := by linarith
  have hK0 : (0 : ℝ) ≤ ostKc L := by linarith
  have hmRe : (((ostB P * dAlpha a A : ℕ) : ℝ)) = mR := hmR.symm
  rw [hmRe]
  have tA := ost_t_arc hAr0 hArD hD1r hk80 hmR0 hCa hBa0 hK0 hPK hη0 hηε
  have tD := ost_t_dig hAr0 hArD (Nat.cast_nonneg r) hrD hk80 hε0.le hCd hBd0
    hPK2 hPK3 hη0 hηε hηU0 hηUε hCdu
  have tT := ost_t_theta hAr0 hArD hD1r hmR0 (by positivity) hPW hη0 hηε
  have tL := ost_t_L hAr0 hArD (Nat.cast_nonneg r) hrD hε0.le (by positivity) hK0
    (by positivity) hPKW hηL0 hηLε
  have hNe := ost_N_inv_le prime hX3 (by linarith : (0 : ℝ) < C₁') (L := L)
    (le_trans hL2 (mul_le_mul_of_nonneg_right hC₁C₁' (Real.log_nonneg (by linarith))))
  have tN := ost_t_neg hAr0 hArD (Nat.cast_nonneg n₀) hN0 hNe
  -- collect the three scales
  have hS1 : (A : ℝ) ^ ostDm L * (mR * Ca * Ba) * ostDm L * (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) +
      2 * ((A : ℝ) ^ ostDm L * (Cd * Bd) * ostDm L * (ostKc L : ℝ) ^ (-(1 / 8 : ℝ))) ≤
      (A : ℝ) ^ ostDm L * G * ostDm L * (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h0 : 0 ≤ (A : ℝ) ^ ostDm L * ostDm L * (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
    have hle : G₁ ≤ G := by rw [hG]; linarith
    have := mul_le_mul_of_nonneg_left hle h0
    rw [hG₁] at this
    linarith only [this]
  have hS2 : (A : ℝ) ^ ostDm L * (mR * Ca * Cm') * ostDm L *
        (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) * ε +
      2 * ((A : ℝ) ^ ostDm L * (Cd * (Cm' + 1 / (2 * Cdu))) * ostDm L *
        (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) * ε) +
      (A : ℝ) ^ ostDm L * (mR * Cm') * ostDm L * (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) * ε +
      (A : ℝ) ^ ostDm L * (4 * ((A : ℝ) + 1)) * ostDm L *
        (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) * ε ≤
      (A : ℝ) ^ ostDm L * G * ostDm L * (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) * ε := by
    have h0 : 0 ≤ (A : ℝ) ^ ostDm L * ostDm L * (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) * ε :=
      by positivity
    have hle : G₂ ≤ G := by rw [hG]; linarith
    have := mul_le_mul_of_nonneg_left hle h0
    rw [hG₂] at this
    linarith only [this]
  have hS3 : (A : ℝ) ^ ostDm L * (36 * (n₀ : ℝ)) * Real.exp (-(L / (2 * C₁'))) ≤
      (A : ℝ) ^ ostDm L * G * Real.exp (-(L / (2 * C₁'))) := by
    have h0 : 0 ≤ (A : ℝ) ^ ostDm L * Real.exp (-(L / (2 * C₁'))) := by positivity
    have hle : 36 * (n₀ : ℝ) ≤ G := by rw [hG]; linarith
    have := mul_le_mul_of_nonneg_left hle h0
    linarith only [this]
  have hfin : Real.exp (-(Real.log L ^ 4 / 16)) = 1 * Real.exp (-(1 / 16 * Real.log L ^ 4)) := by
    rw [one_mul]; congr 1; ring
  rw [← hfin]
  rw [← hε] at hEb'
  linarith only [tA, tD, tT, tL, tN, hS1, hS2, hS3, hEa', hEb', hEc']

end GelfondSarnak.LocalLaws
