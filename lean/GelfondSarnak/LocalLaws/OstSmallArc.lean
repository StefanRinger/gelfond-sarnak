import GelfondSarnak.LocalLaws.OstSmallArcD
import GelfondSarnak.LocalLaws.OstPhi

/-!
# (cllt:o-small)

Paper, `cllt:o-llt`, (cllt:o-small): for `j ∈ [d]`, `|t| ≤ 1/(2d)`,
`φ_X(j/d + t) = ρ̂_X(j)e(M_Lt)exp(−2π²V_Lt²) + O(|t|(log L)^8 + 1_{j≠0}exp(−c'(log L)²))`.

Proof as in the paper: on `|t| ≤ K√(log L/L)` restore the dropped digits on both sides
(`ost_restore_V`, `ost_restore_U`), compare `Y(V)` and `Y(U)` with the central comparison
(`ost_central_apply`), and apply Lemma `cllt:o-mgf` at `2πit` (`ost_mgf_gauss`); the constant
error `‖Eχ − ρ̂_X(j)‖` vanishes for `j = 0` and is `O(exp(−(log L)^3))` otherwise
(`ost_moments_compare` at `l = 0`). On the large arc use (cllt:o-phibound)
(`ost_large_arc`). Constants: `c' = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

theorem ost_w_small : ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → 2 * ostW L ≤ L := by
  set F : ℝ := (Nat.factorial 9 : ℝ)
  set y₀ := max 1 (4 * F)
  refine ⟨⌈Real.exp y₀⌉₊ + 1, fun L hL => ?_⟩
  have hLe : Real.exp y₀ ≤ L := by
    have := Nat.le_ceil (Real.exp y₀)
    have h2 : ((⌈Real.exp y₀⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈Real.exp y₀⌉₊ ≤ L)
    linarith
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hy : y₀ ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  set y := Real.log L
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hyF : 4 * F ≤ y := le_trans (le_max_right _ _) hy
  have hw : (ostW L : ℝ) ≤ 2 * y ^ 8 := by
    have := ost_w_le L
    have : 1 ≤ y ^ 8 := one_le_pow₀ hy1
    linarith
  have hexp := Real.pow_div_factorial_le_exp (x := y) (by linarith) 9
  have hF : 0 < F := by positivity
  have hLy : (L : ℝ) = Real.exp y := (Real.exp_log hL0).symm
  have h4 : 4 * y ^ 8 ≤ L := by
    rw [hLy]
    have h1 : 4 * y ^ 8 * F ≤ y ^ 9 := by
      have : y ^ 9 = y * y ^ 8 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hyF (by positivity : (0 : ℝ) ≤ y ^ 8)
      linarith
    have h2 : y ^ 9 / F ≤ Real.exp y := hexp
    rw [div_le_iff₀ hF] at h2
    nlinarith
  have : (2 * ostW L : ℝ) ≤ L := by linarith
  exact_mod_cast this

theorem ost_phi_split (a : ℕ → ℕ) (P : Polynomial ℚ) (b : ℕ) (prime : Bool) (X : ℝ) (d j : ℕ)
    (t : ℝ) :
    ostPhi a P b prime X ((j : ℝ) / d + t) =
      ostMeanC prime X (fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / d) *
        eR (t * (ostScore a (ostV P b n) : ℝ))) := by
  unfold ostPhi
  congr 1
  funext n
  rw [← ost_eR_add]
  congr 1
  ring

/-- The constant error `‖Eχ − ρ̂_X(j)‖`. -/
theorem ost_const_err {a : ℕ → ℕ} {A : ℕ} (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ)
    (rS sS : ℤ) (prime : Bool) (X : ℝ) (hN : 0 < (ostSample prime X).card) (L : ℕ) (j : ℕ)
    {E : ℝ}
    (hmom : ‖ostMeanC prime X (fun n =>
            eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A) *
              (((ostYV a L P b n) ^ 0 : ℝ) : ℂ)) -
          ostRhoHat a A P b j₀ rS sS prime X j *
            ((∑ v ∈ range (q a L), (((ostYU a L v) ^ 0 : ℝ) : ℂ)) / (q a L : ℂ))‖ ≤ E) :
    ‖ostMeanC prime X (fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A)) -
        ostRhoHat a A P b j₀ rS sS prime X j‖ ≤ if j = 0 then 0 else E := by
  have hq : (q a L : ℂ) ≠ 0 := by exact_mod_cast (show q a L ≠ 0 by have := cost_q_pos hb L; omega)
  have hNc : ((ostSample prime X).card : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs with hj
  · subst hj
    rw [ost_rhoHat_zero hb P b j₀ rS sS prime X hN]
    have : ∀ n, eR (((0 : ℕ) : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A) = 1 := by
      intro n; unfold eR; simp
    unfold ostMeanC
    simp_rw [this]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self hNc, sub_self, norm_zero]
  · refine le_trans (le_of_eq ?_) hmom
    simp only [pow_zero, Complex.ofReal_one, mul_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [div_self hq, mul_one]

/-- The small arc `|t| ≤ K√(log L/L)`: the four errors. -/
theorem ost_small_inner {φ A1 B1 ρ UY Uz eM G : ℂ} {E1 E2 E3 E4 : ℝ} (heM : ‖eM‖ = 1)
    (hρ : ‖ρ‖ ≤ 1) (hφ : φ = A1) (h1 : ‖A1 - eM * B1‖ ≤ E1) (h2 : ‖B1 - ρ * UY‖ ≤ E2)
    (h3 : ‖Uz - eM * UY‖ ≤ E3) (h4 : ‖Uz - eM * G‖ ≤ E4) :
    ‖φ - ρ * eM * G‖ ≤ E1 + E2 + E3 + E4 := by
  have key : φ - ρ * eM * G = (A1 - eM * B1) + eM * (B1 - ρ * UY) - ρ * (Uz - eM * UY) +
      ρ * (Uz - eM * G) := by rw [hφ]; ring
  rw [key]
  have hE3 : ‖ρ * (Uz - eM * UY)‖ ≤ E3 := by
    rw [norm_mul]
    calc ‖ρ‖ * ‖Uz - eM * UY‖ ≤ 1 * E3 := mul_le_mul hρ h3 (norm_nonneg _) zero_le_one
      _ = E3 := one_mul _
  have hE4 : ‖ρ * (Uz - eM * G)‖ ≤ E4 := by
    rw [norm_mul]
    calc ‖ρ‖ * ‖Uz - eM * G‖ ≤ 1 * E4 := mul_le_mul hρ h4 (norm_nonneg _) zero_le_one
      _ = E4 := one_mul _
  have hE2 : ‖eM * (B1 - ρ * UY)‖ ≤ E2 := by rw [norm_mul, heM, one_mul]; exact h2
  calc ‖(A1 - eM * B1) + eM * (B1 - ρ * UY) - ρ * (Uz - eM * UY) + ρ * (Uz - eM * G)‖
      ≤ ‖(A1 - eM * B1) + eM * (B1 - ρ * UY) - ρ * (Uz - eM * UY)‖ + ‖ρ * (Uz - eM * G)‖ :=
        norm_add_le _ _
    _ ≤ (‖A1 - eM * B1‖ + ‖eM * (B1 - ρ * UY)‖ + ‖ρ * (Uz - eM * UY)‖) + ‖ρ * (Uz - eM * G)‖ := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (E1 + E2 + E3) + E4 := by gcongr
    _ = E1 + E2 + E3 + E4 := by ring

/-- The choice of the central width `K`. -/
theorem ost_K_choice {C₁' cφ cV : ℝ} (hC₁' : 0 < C₁') (hcφ : 0 < cφ) (hcV : 0 < cV) {d : ℕ}
    (hd : 1 ≤ d) :
    ∃ K : ℝ, 1 ≤ K ∧ 12 * C₁' ≤ cφ * (d : ℝ) ^ 2 * K ^ 2 ∧ 5 ≤ 2 * Real.pi ^ 2 * cV * K ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set u := 12 * C₁' / (cφ * (d : ℝ) ^ 2)
  set v := 5 / (2 * Real.pi ^ 2 * cV)
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  refine ⟨Real.sqrt (u + v + 1), ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ u + v + 1 := by linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (u + v + 1) := Real.sqrt_le_sqrt this
  · rw [Real.sq_sqrt (by positivity)]
    have h0 : 0 < cφ * (d : ℝ) ^ 2 := by positivity
    have : u ≤ u + v + 1 := by linarith
    have h1 : 12 * C₁' = cφ * (d : ℝ) ^ 2 * u := by simp only [u]; field_simp
    rw [h1]; exact mul_le_mul_of_nonneg_left this h0.le
  · rw [Real.sq_sqrt (by positivity)]
    have h0 : 0 < 2 * Real.pi ^ 2 * cV := by positivity
    have : v ≤ u + v + 1 := by linarith
    have h1 : (5 : ℝ) = 2 * Real.pi ^ 2 * cV * v := by simp only [v]; field_simp
    rw [h1]; exact mul_le_mul_of_nonneg_left this h0.le

/-- The final arithmetic on the small arc. -/
theorem ost_small_arith {t y L K CF Acc Aa h₀ w Cφ Ctot E0 I L6 : ℝ} (hy1 : 1 ≤ y)
    (hw2 : w ≤ 2 * y ^ 8) (hh₀ : 0 ≤ h₀) (hA : 0 ≤ Aa) (hCF : 0 ≤ CF)
    (hLt2 : L * t ^ 2 ≤ K ^ 2 * y) (hL6 : L6 ≤ 1) (hL60 : 0 ≤ L6) (hE0 : E0 ≤ I) (hI : 0 ≤ I)
    (hCtot : Ctot = 2 * Real.pi * Aa * (4 + h₀) + |Acc| + 2 * Real.pi * Aa * 4 +
      2 * CF * (2 * Real.pi) ^ 3 * K ^ 2 + |Cφ| + 1 + 1) :
    2 * Real.pi * |t| * (Aa * (2 * w + h₀)) + (E0 + Acc * |t| * L6) +
        2 * Real.pi * |t| * (Aa * (2 * w + 0)) + 2 * (CF * L * (2 * Real.pi * |t|) ^ 3) ≤
      Ctot * (|t| * y ^ 8 + I) := by
  have hy8 : 1 ≤ y ^ 8 := one_le_pow₀ hy1
  have ht0 : 0 ≤ |t| := abs_nonneg _
  have hty : 0 ≤ |t| * y ^ 8 := by positivity
  have hpi : 0 ≤ 2 * Real.pi * |t| * Aa := by positivity
  have hb1 : 2 * Real.pi * |t| * (Aa * (2 * w + h₀)) ≤
      (2 * Real.pi * Aa * (4 + h₀)) * (|t| * y ^ 8) := by
    have h1 : 2 * w + h₀ ≤ (4 + h₀) * y ^ 8 := by
      have : h₀ ≤ h₀ * y ^ 8 := le_mul_of_one_le_right hh₀ hy8
      linarith only [hw2, this]
    calc 2 * Real.pi * |t| * (Aa * (2 * w + h₀)) = (2 * Real.pi * |t| * Aa) * (2 * w + h₀) := by
          ring
      _ ≤ (2 * Real.pi * |t| * Aa) * ((4 + h₀) * y ^ 8) := mul_le_mul_of_nonneg_left h1 hpi
      _ = _ := by ring
  have hb3 : 2 * Real.pi * |t| * (Aa * (2 * w + 0)) ≤ (2 * Real.pi * Aa * 4) * (|t| * y ^ 8) := by
    calc 2 * Real.pi * |t| * (Aa * (2 * w + 0)) = (2 * Real.pi * |t| * Aa) * (2 * w) := by ring
      _ ≤ (2 * Real.pi * |t| * Aa) * (4 * y ^ 8) :=
          mul_le_mul_of_nonneg_left (by linarith only [hw2]) hpi
      _ = _ := by ring
  have hb4 : 2 * (CF * L * (2 * Real.pi * |t|) ^ 3) ≤
      (2 * CF * (2 * Real.pi) ^ 3 * K ^ 2) * (|t| * y ^ 8) := by
    have h1 : (2 * Real.pi * |t|) ^ 3 = (2 * Real.pi) ^ 3 * |t| * t ^ 2 := by
      rw [mul_pow, show |t| ^ 3 = |t| * |t| ^ 2 by ring, sq_abs]; ring
    have hy' : y ≤ y ^ 8 := by
      calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
    have h2 : L * t ^ 2 ≤ K ^ 2 * y ^ 8 :=
      hLt2.trans (mul_le_mul_of_nonneg_left hy' (sq_nonneg K))
    have h3 : 0 ≤ 2 * CF * (2 * Real.pi) ^ 3 * |t| := by positivity
    calc 2 * (CF * L * (2 * Real.pi * |t|) ^ 3)
        = (2 * CF * (2 * Real.pi) ^ 3 * |t|) * (L * t ^ 2) := by rw [h1]; ring
      _ ≤ (2 * CF * (2 * Real.pi) ^ 3 * |t|) * (K ^ 2 * y ^ 8) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring
  have hb2 : Acc * |t| * L6 ≤ |Acc| * (|t| * y ^ 8) := by
    calc Acc * |t| * L6 ≤ |Acc| * |t| * L6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) ht0) hL60
      _ ≤ |Acc| * |t| * 1 := mul_le_mul_of_nonneg_left hL6 (by positivity)
      _ ≤ |Acc| * (|t| * y ^ 8) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht0 hy8)
            (abs_nonneg _)
  have hCsum : 2 * Real.pi * Aa * (4 + h₀) + |Acc| + 2 * Real.pi * Aa * 4 +
      2 * CF * (2 * Real.pi) ^ 3 * K ^ 2 ≤ Ctot := by
    rw [hCtot]; have := abs_nonneg Cφ; linarith only [this]
  have hCtot1 : 1 ≤ Ctot := by
    rw [hCtot]
    have h1 : 0 ≤ 2 * Real.pi * Aa * (4 + h₀) := by positivity
    have h2 : 0 ≤ 2 * Real.pi * Aa * 4 := by positivity
    have h3 : 0 ≤ 2 * CF * (2 * Real.pi) ^ 3 * K ^ 2 := by positivity
    have h4 := abs_nonneg Acc; have h5 := abs_nonneg Cφ
    linarith only [h1, h2, h3, h4, h5]
  have hS1 := mul_le_mul_of_nonneg_right hCsum hty
  have hS2 : I ≤ Ctot * I := le_mul_of_one_le_left hI hCtot1
  rw [mul_add]
  linarith only [hE0, hb1, hb2, hb3, hb4, hS1, hS2]

theorem ost_large_final {t y Ctot Cφ I : ℝ} (hy1 : 1 ≤ y) (hI : 0 ≤ I) (hC1 : |Cφ| + 1 ≤ Ctot) :
    (|Cφ| + 1) * |t| ≤ Ctot * (|t| * y ^ 8 + I) := by
  have hy8 : 1 ≤ y ^ 8 := one_le_pow₀ hy1
  have ht0 : 0 ≤ |t| := abs_nonneg _
  have h0 : 0 ≤ |Cφ| + 1 := by positivity
  have hC0 : 0 ≤ Ctot := h0.trans hC1
  have h1 : (|Cφ| + 1) * |t| ≤ Ctot * (|t| * y ^ 8) :=
    calc (|Cφ| + 1) * |t| ≤ (|Cφ| + 1) * (|t| * y ^ 8) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht0 hy8) h0
      _ ≤ Ctot * (|t| * y ^ 8) := mul_le_mul_of_nonneg_right hC1 (by positivity)
  have h2 : 0 ≤ Ctot * I := mul_nonneg hC0 hI
  rw [mul_add]
  linarith only [h1, h2]

/-- Paper: `cllt:o-llt`, (cllt:o-small), with `c' = 1`. -/
theorem ostSmallArc_holds : OstSmallArcStatement := by
  intro a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC
  have hd1 : 1 ≤ dAlpha a A := cost_dAlpha_pos hb
  obtain ⟨cφ, Cφ, Xφ, hcφ, hφ⟩ := ostPhiBound_holds a A hb hdens P hPint hP1 hlead
  obtain ⟨c₁, C₁, X₁, hc₁, hcut⟩ := ostCutOrder_holds a A hb P.natDegree hP1
  obtain ⟨cV, CV, hcV, LV, hMV⟩ := ostMeanVarOrder_holds a A hb
  obtain ⟨C₁', hC₁'⟩ : ∃ x : ℝ, x = max C₁ 1 := ⟨_, rfl⟩
  have hC₁'1 : 1 ≤ C₁' := hC₁' ▸ le_max_right _ _
  have hC₁C₁' : C₁ ≤ C₁' := hC₁' ▸ le_max_left _ _
  obtain ⟨K, hK1, hK12, hK5⟩ := ost_K_choice (by linarith : (0 : ℝ) < C₁') hcφ hcV hd1
  have hK0 : 0 < K := by linarith
  obtain ⟨Acc, Xc, hXc3, hcen⟩ := ost_central_apply hb hdens hPint hP1 hlead hC₀ hRC hK0
  obtain ⟨Xm, hXm3, hmom⟩ := ost_moments_compare hb hdens hPint hP1 hlead hC₀ hRC
  obtain ⟨h₀, Xv, hXv3, hVlt⟩ := ost_V_lt hb hPint hP1 hC₀
  obtain ⟨τ, CF, hτ, hCF, hmgf⟩ := ost_mgf_gauss hb
  obtain ⟨Lw, hLw⟩ := ost_w_small
  obtain ⟨L₁, hL₁⟩ := ost_small_eventually hK1 hτ hCF hd1 (max LV Lw)
  obtain ⟨X₂, hX₂3, hX₂⟩ := ost_cut_large hb hP1 L₁
  obtain ⟨Ctot, hCtot⟩ : ∃ x : ℝ, x = 2 * Real.pi * A * (4 + h₀) + |Acc| + 2 * Real.pi * A * 4 +
      2 * CF * (2 * Real.pi) ^ 3 * K ^ 2 + |Cφ| + 1 + 1 := ⟨_, rfl⟩
  refine ⟨1, Ctot, max (max (max Xφ X₁) (max Xc Xm)) (max Xv X₂), one_pos, ?_⟩
  intro prime X hX b hbX j hj t ht
  have hXφ : Xφ ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hX
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hX
  have hXXc : Xc ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hX
  have hXXm : Xm ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hX
  have hXXv : Xv ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX3 : 3 ≤ X := le_trans hXm3 hXXm
  have hLL := hX₂ X hXX₂
  obtain ⟨-, -, -, hL2⟩ := hcut X hXX₁
  have hcenX := hcen prime X hXXc b hbX j hj
  have hmomX := hmom prime X hXXm b hbX 0 (Nat.zero_le _) j hj
  have hVltX := hVlt prime X hXXv b hbX
  have hφX := hφ prime X hXφ b ((j : ℝ) / dAlpha a A + t)
  clear hcen hmom hVlt hφ hcut hX₂
  generalize hLdef : ostCut a P.natDegree X = L at hLL hL2 hcenX hmomX hVltX hφX ⊢
  obtain ⟨hL₂, hL2', hy1, -, hTτ, hTCF⟩ := hL₁ L hLL
  have hLV : LV ≤ L := le_trans (le_max_left _ _) hL₂
  have hwL : 2 * ostW L ≤ L := hLw L (le_trans (le_max_right _ _) hL₂)
  have hNpos : 0 < (ostSample prime X).card := ostSample_card_pos prime (by linarith)
  have hρ := ost_rhoHat_norm_le hb P b j₀ rS sS prime X j
  have hLX : (L : ℝ) ≤ C₁' * Real.log X :=
    hL2.trans (mul_le_mul_of_nonneg_right hC₁C₁' (Real.log_nonneg (by linarith)))
  obtain ⟨-, -, hVL, -⟩ := hMV L hLV
  have hite0 : 0 ≤ (if j = 0 then (0 : ℝ) else Real.exp (-(1 * Real.log L ^ 2))) := by
    split_ifs <;> positivity
  rcases le_or_gt |t| (K * Real.sqrt (Real.log L / L)) with hts | htl
  · -- the small arc
    have hE1 := ost_restore_V hb hwL P b prime X hNpos hVltX
      (fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A))
      (fun n => (ost_eR_norm _).le) t
    have hE2 := hcenX t hts
    have hE3 := ost_restore_U hb hwL t
    have hE4 := hmgf L hL2' t (lt_of_le_of_lt (by gcongr) hTτ) (hTCF t hts)
    have hE0 := ost_const_err hb P b j₀ rS sS prime X hNpos L j hmomX
    have hmain := ost_small_inner (ost_eR_norm (ostWordMean a L * t)) hρ
      (ost_phi_split a P b prime X (dAlpha a A) j t) hE1 hE2 hE3 hE4
    refine hmain.trans ?_
    have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hL0 : (0 : ℝ) < L := by linarith
    have hLt2 : (L : ℝ) * t ^ 2 ≤ K ^ 2 * Real.log L := by
      have h0 : 0 ≤ K * Real.sqrt (Real.log L / L) := by positivity
      have := pow_le_pow_left₀ (abs_nonneg t) hts 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hL0.le), sq_abs] at this
      calc (L : ℝ) * t ^ 2 ≤ L * (K ^ 2 * (Real.log L / L)) := mul_le_mul_of_nonneg_left this hL0.le
        _ = K ^ 2 * Real.log L := by field_simp
    have hE0' : ‖(ostMeanC prime X fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) /
          dAlpha a A)) - ostRhoHat a A P b j₀ rS sS prime X j‖ ≤
        (if j = 0 then (0 : ℝ) else Real.exp (-(1 * Real.log L ^ 2))) := by
      refine hE0.trans ?_
      split_ifs
      · exact le_rfl
      · apply Real.exp_le_exp.mpr
        have : Real.log L ^ 2 ≤ Real.log L ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
        linarith
    exact ost_small_arith hy1 (by have := ost_w_le L; have : 1 ≤ Real.log L ^ 8 := one_le_pow₀ hy1
                                  linarith) (Nat.cast_nonneg h₀) (Nat.cast_nonneg A) hCF hLt2
      (Real.rpow_le_one_of_one_le_of_nonpos hL1r (by norm_num)) (by positivity) hE0' hite0 hCtot
  · -- the large arc
    have hlarge := ost_large_arc hX3 hd1 hy1 hLX (by linarith) hcφ hcV hVL hK1 hK12 hK5 htl.le ht j
      hρ (φ := ostPhi a P b prime X ((j : ℝ) / dAlpha a A + t)) (M := ostWordMean a L) hφX
    refine hlarge.trans (ost_large_final hy1 hite0 ?_)
    rw [hCtot]
    have h1 : 0 ≤ 2 * Real.pi * A * (4 + h₀) := by positivity
    have h2 : 0 ≤ 2 * Real.pi * A * 4 := by positivity
    have h3 : 0 ≤ 2 * CF * (2 * Real.pi) ^ 3 * K ^ 2 := by positivity
    have h4 := abs_nonneg Acc
    linarith only [h1, h2, h3, h4]

end GelfondSarnak.LocalLaws
