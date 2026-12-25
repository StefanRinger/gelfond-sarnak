import GelfondSarnak.PisotNumeration.CXFsmPairII
import GelfondSarnak.PisotNumeration.CNegUTypeII

/-!
# The case-(B) Type II statement for window systems

Paper, Proposition `c:arithmetic-sampling`, case (B), Type II, for the window systems of case
(B) of the proof of Theorem `c:full-automata` (`CXFcmSampII`): the analogue of
`cnegU4_typeII`, for an arbitrary test predicate `Hyp` closed under deleting atoms, true for
the empty measure and supplied on the good pairs and long boxes (`CXFsmBoxTestsII`). At each
scale `(M, Y)` the last positive upper window `J_t` (`cnegU4_JtII`) and the deep label `J_-`
(`cnegU4_Jm`) are chosen before the pairs; the window facts `CXFcmWin`, the size bound
`β^{(J_t+1)W} ≤ (MY)^{s − b/200}` and the depth `J_- W ≤ j(P(m_i z) + b)` for `z ≥ Y`
(c:preperiod-entry) are exported.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, case (B), Type II boxes, for window systems of case (B) and
a test predicate `Hyp`, given `c:negative-frequency` (`hF`) for `β`. -/
theorem cxfsm_typeII (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (hwin : CTorWindowStatement β)
    (hF : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Real.exp (η * j) →
        csampRho β ^ j * Real.exp (-(δ * j)) ≤ ‖cnegFreq β k j‖)
    (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (k : ℕ)
    {bexp υ Lstar ζ : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar)
    (hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4) (hζ0 : 0 < ζ)
    (hζb : ζ ≤ bexp * csmp3Zeta1 β P.natDegree)
    (hLsν : 3 * (P.natDegree : ℝ) ≤ Lstar * csampNu β * ζ * bexp)
    (jstar : Fin S.card)
    (Hyp : ℝ → ℝ → CSampLocalData
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) → Prop)
    (hres : ∀ (ε N : ℝ) (data : CSampLocalData
      (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)),
      Hyp ε N data → ∀ (keep : Fin data.count → Prop) [DecidablePred keep],
        Hyp ε N (csmp4Restrict data keep))
    (hemp : ∀ ε N : ℝ, 0 < csampQ β ε N → Hyp ε N (csmp4Empty _))
    (hboxII : CXFsmBoxTestsII P hP1 S jstar hυ hL Hyp ζ) :
    CXFcmSampII (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
      (fun ε N Fl Y G J err => CXFsmRepG (Hyp ε N) ε N k Fl Y G J err) P k (ccharEnum S) bexp
      ζ := by
  unfold CXFcmSampII
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set c : Fld β := 1 with hcdef
  have hc1 : ((c : Fld β) : ℝ) = 1 := by simp [hcdef]
  have hc : 0 < (c : ℝ) := by rw [hc1]; exact one_pos
  obtain ⟨hζ10, hζK5', hζK11', hK02⟩ := csmp4_K0_facts hP hd P.natDegree
  have hτ0 := csmp3Tau_pos P.natDegree
  have hτ1 := csmp3Tau_le hP1
  have hκs0 := csmp3Kappa_pos hP1
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  have hν0 := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  set s := P.natDegree with hs_def
  set ζ₁ := csmp3Zeta1 β s with hζ₁_def
  set τ := csmp3Tau s with hτ_def
  set K0 : ℝ := (csmp3K0 β s : ℝ) with hK0_def
  set d := dimP β with hd_def
  set κs := csmp3Kappa s with hκs_def
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hζ₁τ : ζ₁ ≤ τ := le_trans (le_mul_of_one_le_right hζ10.le (by linarith)) hζK5'
  have hζζ₁ : ζ ≤ ζ₁ := hζb.trans (mul_le_of_le_one_left hζ10.le (by linarith))
  have hζK5 : ζ * (K0 + 5) ≤ τ :=
    le_trans (mul_le_mul_of_nonneg_right hζζ₁ (by positivity)) hζK5'
  have hζK11 : ζ * K0 ^ 11 ≤ bexp / 200 := by
    calc ζ * K0 ^ 11 ≤ (bexp * ζ₁) * K0 ^ 11 := mul_le_mul_of_nonneg_right hζb (by positivity)
      _ = bexp * (ζ₁ * K0 ^ 11) := by ring
      _ ≤ bexp * τ := mul_le_mul_of_nonneg_left hζK11' hb0.le
      _ ≤ bexp * (1 / 200) := mul_le_mul_of_nonneg_left hτ1 hb0.le
      _ = bexp / 200 := by ring
  have hζbexp : ζ ≤ bexp / 100 := by
    calc ζ ≤ bexp * ζ₁ := hζb
      _ ≤ bexp * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hb0.le
      _ = bexp / 100 := by ring
  have hζ1 : ζ ≤ 1 / 100 := by linarith
  have hLs0 : 0 < Lstar := by
    have : 0 < 2 + 1 / csampNu β := by have := one_div_pos.mpr hν0; linarith
    linarith
  -- polynomial data
  have hBp := csmp4Bp_pos P
  have has := csmp4_A_pos hlead
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp has
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le s (csmp4A P) hBp
  set JS : ℝ := (S.max' hS : ℝ) + 1 with hJS_def
  have hJS1 : 1 ≤ JS := by have := Nat.cast_nonneg (α := ℝ) (S.max' hS); linarith
  have hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS := fun j => by
    have h1 := S.le_max' _ (csmp4_ccharEnum_mem S j)
    have : (ccharEnum S j : ℝ) ≤ (S.max' hS : ℝ) := by exact_mod_cast h1
    linarith
  -- constants
  obtain ⟨δsp, hδsp, hsp⟩ := exists_spacing hP
  obtain ⟨cw, Cw, hcw, W₀, hwin'⟩ := csmp4_window hwin
  set η : ℝ := ζ * bexp / 12 with hη_def
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    have : ζ * bexp ≤ 1 := by
      have := mul_le_mul hζ1 hb4 hb0.le (by norm_num)
      linarith only [this]
    linarith
  set Aexp : ℝ := 3 / bexp with hAexp
  have hAexp0 : 0 < Aexp := by positivity
  have hAη : Aexp * η = ζ / 4 := by rw [hAexp, hη_def]; field_simp; ring
  obtain ⟨κ, L₀, cξ, Cξ, hκ, hcξ, hCξ, hcell⟩ := csmp4_cell_count (β := β) hP1 hη0 hη1
  obtain ⟨κN, L₀N, hκN, hcellN⟩ := cnegT_neg_cell_count (β := β) hP1 hη0 hη1
  obtain ⟨ε₀, hε₀, hbox⟩ := hboxII
  obtain ⟨εf, hεf, hfl⟩ := cnegU4_freq_low hP hd hF (A := Aexp * (s : ℝ)) (by positivity)
  set κ' := min κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  have hκ'1 : κ' ≤ 1 := min_le_right _ _
  set κN' := min κN 1 with hκN'
  have hκN'0 : 0 < κN' := lt_min hκN one_pos
  have hκN'1 : κN' ≤ 1 := min_le_right _ _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA10 : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
  refine ⟨min (min (min ε₀ (1 / 100)) (min (1 / (10 * ((csampA1 β : ℝ) + 1)))
      (min (1 / (2 * ((csampF2 β : ℝ) + 1))) (κ' / (40 * ((d : ℝ) + 1))))))
      (min εf (κN' / (40 * ((d : ℝ) + 1)))), by positivity, fun ε hε hεε₁ => ?_⟩
  simp only [lt_min_iff] at hεε₁
  obtain ⟨⟨⟨hεε₀, hε1⟩, hεA', hεF', hεκ'⟩, hεf', hεκN''⟩ := hεε₁
  have hεA : ε * (10 * ((csampA1 β : ℝ) + 1)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεA'; linarith
  have hεF : ε * csampF2 β ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεF'
    linarith
  have hεd40 : ε * (40 * ((d : ℝ) + 1)) ≤ κ' := by
    rw [lt_div_iff₀ (by positivity)] at hεκ'; linarith
  have hεd40N : ε * (40 * ((d : ℝ) + 1)) ≤ κN' := by
    rw [lt_div_iff₀ (by positivity)] at hεκN''; linarith
  have hεκ : 10 * ε * d * ζ ≤ κ' / 4 := by
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) (by linarith)
    linarith only [h1, hεd40, hε.le]
  have hεκN : 10 * ε * d * ζ ≤ κN' / 4 := by
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) (by linarith)
    linarith only [h1, hεd40N, hε.le]
  have hεd : ε * d ≤ 1 / 40 := by linarith only [hεd40, hκ'1, hε.le]
  -- scale facts
  obtain ⟨Cbox, Y₀b, hCbox, hY₀b, hbox'⟩ := hbox ε hε hεε₀.le
  obtain ⟨N₁, hN₁, hDT⟩ := csmp4_DT_le hP hd c hε hεF hε1.le (csmp4Bp P)
  obtain ⟨N₂, hN₂, hr0⟩ := csmp4_window_r0 hP hε hεA
  obtain ⟨N₃, hN₃, hcs⟩ := cloc_scale hP hε 2 (by norm_num)
  obtain ⟨N₄, hN₄, hpf⟩ := csmp3_pow_facts hP hε W₀
  obtain ⟨N₅, hN₅, hsc⟩ := csmp3_scale hP hε 0
  set Nthr := max (max N₁ N₂) (max N₃ (max N₄ N₅)) with hNthr_def
  have hNthr1 : 1 ≤ Nthr := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  -- scale facts of case (B)
  obtain ⟨N₆, hfreqN⟩ := hfl ε hε hεf'.le
  obtain ⟨N₇, hN₇, hrhoHm⟩ := cnegS_rho_pow_le hP hd hε
  obtain ⟨N₈, hWdecN⟩ := cnegU4_Wdec hP hε
  obtain ⟨N₉, hAmN⟩ := cnegU4_Am hP hd hε hεA
  obtain ⟨N₁₀, hJmN⟩ := cnegU4_Jm hP hd hε Lstar
  set lc1 : ℝ := (csmp4A P s : ℝ) / csmp4Bp P with hlc1_def
  have hlc1 : 0 < lc1 := by
    have : (0 : ℝ) < csmp4A P s := by exact_mod_cast has
    have : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    positivity
  set N₁₁ : ℝ := (6 * cnegSDualM β * lc1) ^ 2 with hN₁₁
  obtain ⟨N₁₂, hRwinN⟩ := cxfsm_win_R hP hd hε hεA
  set NthrB₀ := max (max N₆ N₇) (max (max N₈ N₉) (max N₁₀ N₁₁)) with hNthrB₀_def
  have hNthrB₀1 : 1 ≤ NthrB₀ := le_trans hN₇ (le_trans (le_max_right _ _) (le_max_left _ _))
  set NthrB := max NthrB₀ N₁₂ with hNthrB_def
  have hNthrB1 : 1 ≤ NthrB := le_trans hNthrB₀1 (le_max_left _ _)
  -- constants of the error
  set lc0 : ℝ := (csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)) with hlc0_def
  have hlc0 : 0 < lc0 := by
    have : (0 : ℝ) < csmp4A P s := by exact_mod_cast has
    have : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    positivity
  set Cw' := |Cw| with hCw'
  set Ccnt : ℝ := Lstar * (2 / ε) + 1 with hCcnt
  set CcntN : ℝ := Lstar * (2 / ε) + 2 with hCcntN
  set ξ : ℝ := min (ζ * ε * cw / 2) (min (κ' / 4) (κN' / 4)) / Aexp with hξ_def
  have hξ0 : 0 < ξ := by positivity
  have hAξ : Aexp * ξ = min (ζ * ε * cw / 2) (min (κ' / 4) (κN' / 4)) := by
    rw [hξ_def]; field_simp
  obtain ⟨Cdiv, hCdiv1, hCdiv⟩ := csamp_divisor_bound hξ0
  set K2 : ℝ := (S.card : ℝ) * Ccnt * 64 ^ d * Cw' * Cdiv * (β ^ cw + 2 ^ d) with hK2
  set K2N : ℝ := (S.card : ℝ) * CcntN * 64 ^ d * Cw' * Cdiv * (β ^ cw + 2 ^ d) with hK2N
  have hK20 : 0 ≤ K2 := by
    have : 0 ≤ Ccnt := by positivity
    have : 0 ≤ Cdiv := by linarith
    positivity
  have hK2N0 : 0 ≤ K2N := by
    have : 0 ≤ CcntN := by positivity
    have : 0 ≤ Cdiv := by linarith
    positivity
  have hdM := cnegS_dualM_nonneg (β := β)
  set C3 : ℝ := 3 * (2 * S.card : ℝ) * ((2 * CR * 9 ^ s + 1 + δsp) / δsp) with hC3
  set C4 : ℝ := 3 * (2 * S.card : ℝ) * (d : ℝ) * (2 * CR * 9 ^ s * cnegSDualM β + 1) with hC4
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  set cerr : ℝ := min (min (2 * ζ) (ζ * ε * cw / 2))
    (min (min (κ' / 2) (κN' / 2)) (min (ζ * κs / 4) (1 / 2))) with hcerr
  have hcerr0 : 0 < cerr := by positivity
  have hζ8 : 0 < 1 / 8 - ζ / 4 := by linarith only [hζ1]
  set Fβ : ℝ := (⌊β⌋₊ : ℝ) / (1 - csampRho β) with hFβ
  have hFβ0 : 0 ≤ Fβ := div_nonneg (Nat.cast_nonneg _) (by linarith)
  set Y₀P : ℝ := max (max (max Y₀b (Nthr ^ (1 / ζ))) (max (x₀ + 1) JS))
    (max (max L₀ 9) (max ((16 * lc0 * Cξ) ^ (1 / η))
      ((2 ^ d / (lc0 * cξ)) ^ (1 / η)))) with hY₀P_def
  set Y₀B : ℝ := max (max (NthrB ^ (1 / ζ)) L₀N) (max (max (1 + 2 * s * Ca)
    (lc1⁻¹ ^ (1 / (1 / 8 - ζ / 4)))) ((4 * csmp4Bp P * Fβ + 1) ^ (1 / (1 / 4 : ℝ))))
    with hY₀B_def
  set Y₀ : ℝ := max Y₀P Y₀B with hY₀_def
  have hY₀1 : 1 ≤ Y₀ := le_trans hY₀b (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))))
  set X₀ : ℝ := (max 16 (2 * Y₀)) ^ (1 / bexp) with hX₀_def
  have hX₀1 : 1 ≤ X₀ := Real.one_le_rpow (le_trans (by norm_num) (le_max_left _ _))
    (by positivity)
  refine ⟨(Cbox + C3 + C4 + 3) + 24 * K2 + 24 * K2N + 6, cerr, X₀, by positivity, hcerr0, hX₀1,
    fun X hX b Q₀ hQ₀ M Yn hM hYn hMX hYX hMY1 hMY2 => ?_⟩
  -- the scale `X`
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  have hXb : max 16 (2 * Y₀) ≤ X ^ bexp := by
    have h1 : X₀ ^ bexp ≤ X ^ bexp := Real.rpow_le_rpow (by linarith) hX hb0.le
    have h2 : X₀ ^ bexp = max 16 (2 * Y₀) := by
      rw [hX₀_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hb0.ne', Real.rpow_one]
    linarith
  have hv16 : 16 ≤ X ^ bexp := le_trans (le_max_left _ _) hXb
  set Y : ℝ := (Yn : ℝ) with hYdef
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hY₀Y : Y₀ ≤ Y := by
    have := le_trans (le_max_right _ _) hXb
    linarith
  have hYge : ∀ T : ℝ, T ≤ Y₀P → T ≤ Y := fun T hT =>
    le_trans (le_trans hT (le_max_left _ _)) hY₀Y
  have hYgeB : ∀ T : ℝ, T ≤ Y₀B → T ≤ Y := fun T hT =>
    le_trans (le_trans hT (le_max_right _ _)) hY₀Y
  have hY1 : 1 ≤ Y := le_trans hY₀1 hY₀Y
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hYb : Y₀b ≤ Y := hYge _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  have hYN : Nthr ^ (1 / ζ) ≤ Y := hYge _ (le_trans (le_max_right _ _) (le_trans
    (le_max_left _ _) (le_max_left _ _)))
  have hYx₀ : x₀ + 1 ≤ Y := hYge _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _)))
  have hYJS : JS ≤ Y := hYge _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _)))
  have hYL₀ : L₀ ≤ Y := hYge _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _)))
  have hY9 : 9 ≤ Y := hYge _ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _)))
  have hYb1 : (16 * lc0 * Cξ) ^ (1 / η) ≤ Y := hYge _ (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hYb2 : (2 ^ d / (lc0 * cξ)) ^ (1 / η) ≤ Y := hYge _ (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hYNB : NthrB ^ (1 / ζ) ≤ Y := hYgeB _ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hYL₀N : L₀N ≤ Y := hYgeB _ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hYCa : 1 + 2 * s * Ca ≤ Y := hYgeB _ (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hYlc1 : lc1⁻¹ ^ (1 / (1 / 8 - ζ / 4)) ≤ Y := hYgeB _ (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hYent : (4 * csmp4Bp P * Fβ + 1) ^ (1 / (1 / 4 : ℝ)) ≤ Y :=
    hYgeB _ (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hΛA, hMK⟩ := csmp4_scaleII hb0 hb4 hX1 (by linarith only [hY9]) hMr hYX hMX hMY2 hv16
    (mul_nonneg hζ0.le (by positivity)) hζK11
  set Λ : ℝ := (M : ℝ) * Y with hΛ
  have hYΛ : Y ≤ Λ := le_mul_of_one_le_left hY0.le hMr
  have hΛ1 : 1 ≤ Λ := le_trans hY1 hYΛ
  have hΛ0 : 0 < Λ := by linarith
  have hΛA' : Λ ≤ Y ^ Aexp := by linarith only [hΛA, hΛ0]
  -- the scale `N = Y^ζ`
  have hNthr : Nthr ≤ Y ^ ζ := csmp4_le_rpow_of (by linarith only [hNthr1]) hζ0 hYN
  have hNi : ∀ T : ℝ, T ≤ Nthr → T ≤ Y ^ ζ := fun T hT => le_trans hT hNthr
  have hNthrB : NthrB ≤ Y ^ ζ := csmp4_le_rpow_of (by linarith only [hNthrB1]) hζ0 hYNB
  have hNB : ∀ T : ℝ, T ≤ NthrB₀ → T ≤ Y ^ ζ := fun T hT =>
    le_trans (le_trans hT (le_max_left _ _)) hNthrB
  obtain ⟨hRA1, hRHm⟩ := hRwinN _ (le_trans (le_max_right _ _) hNthrB)
  obtain ⟨-, hTN, hDstN, -, -⟩ := hDT _ (hNi _ (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  obtain ⟨hA1H, hW0, hr₀⟩ := hr0 _ (hNi _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hN1, hW1, hWle, hWlo, hQ2, hQN, hNQ, hlogQlo, hlogQ⟩ := hcs _ (hNi _ (le_trans
    (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨hW₀, -, hNHW, -⟩ := hpf _ (hNi _ (le_trans (le_max_left _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨-, -, -, -, -, hHWlt, -⟩ := hsc _ (hNi _ (le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  have hQ1 : 1 ≤ csampQ β ε (Y ^ ζ) := by linarith only [hQ2]
  have hQ0 : 0 < csampQ β ε (Y ^ ζ) := by linarith only [hQ2]
  -- the window
  obtain ⟨read, cellBad, hvol, hread⟩ := hwin' ε (Y ^ ζ) hW₀
  have hvol' : volume (⋃ g ∈ cellBad, ctorCell ⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * csampQ β ε (Y ^ ζ) ^ (-cw)) :=
    hvol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self Cw)
      (Real.rpow_nonneg hQ0.le _)))
  -- the terminal label
  set δ : ℝ := bexp / 200 with hδ_def
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 800 := by rw [hδ_def]; linarith only [hb4]
  have hsA : (s : ℝ) * Aexp ≤ Lstar * csampNu β * ζ := by
    rw [hAexp, mul_div_assoc', div_le_iff₀ hb0]; linarith only [hLsν]
  have hsA' : (s : ℝ) * Aexp ≤ Lstar * ζ := by
    have : Lstar * csampNu β * ζ ≤ Lstar * ζ := by
      have := mul_le_mul_of_nonneg_left hν1 (mul_nonneg hLs0.le hζ0.le)
      linarith only [this]
    linarith only [hsA, this]
  obtain ⟨Jt, hHJ, hJU, hJt1, hJt2⟩ := cnegU4_JtII hP hs1 hY1 hYΛ hΛA' hζ0 hζ1 hε1.le hδ0 hδ1
    hLs0 hsA' hW1 hWle hHWlt
  have hJ' : Jt ≤ csampH β ε (Y ^ ζ) + clocUpperCount
      (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε (Y ^ ζ) := by
    show Jt ≤ _ + (csampUpperCount β Lstar ε (Y ^ ζ) - _)
    omega
  have hU2 : (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) ≤ Lstar * (2 / ε) + 1 := by
    have hlq0 : 0 ≤ Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) :=
      mul_nonneg hLs0.le (le_trans (by positivity) hlogQlo)
    have h2 := Nat.ceil_lt_add_one hlq0
    have h3 : Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) ≤ Lstar * (2 / ε) :=
      mul_le_mul_of_nonneg_left hlogQ hLs0.le
    have h4 : (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) =
        (⌈Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ)⌉₊ : ℝ) := rfl
    linarith only [h2, h3, h4]
  have hcnt : ((clocUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ Ccnt := by
    have h1 : clocUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount β Lstar ε (Y ^ ζ) := Nat.sub_le _ _
    have h1' : ((clocUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := by
      exact_mod_cast h1
    linarith only [h1', hU2]
  have hcntN : ((cnegUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ CcntN := by
    have h1 : cnegUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount β Lstar ε (Y ^ ζ) + 1 := Nat.sub_le _ _
    have h1' : ((cnegUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) + 1 := by
      exact_mod_cast h1
    linarith only [h1', hU2]
  -- the grid denominator
  have hQ10 : (1024 : ℝ) ≤ csampQ β ε (Y ^ ζ) ^ (10 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 10
    norm_num at this ⊢; linarith only [this]
  have hR16 : 16 ≤ ⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ := by
    have : (16 : ℝ) ≤ ⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ :=
      le_trans (by linarith only [hQ10]) (Nat.le_ceil _)
    exact_mod_cast this
  have hRle : (⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ : ℝ) ≤ 2 * csampQ β ε (Y ^ ζ) ^ 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ csampQ β ε (Y ^ ζ) ^ (10 : ℕ) by positivity)
    linarith only [this, hQ10]
  -- the positive grid-bad error
  have hηδ : 2 * η + 10 * ε * (d : ℝ) * ζ ≤ δ := by
    have e1 : 2 * η = ζ * bexp / 6 := by rw [hη_def]; ring
    have e2 : ζ * bexp ≤ bexp / 100 := by
      have := mul_le_mul_of_nonneg_right hζ1 hb0.le
      linarith only [this]
    have e3 : 10 * ε * d * ζ ≤ ζ / 4 := by
      have := mul_le_mul_of_nonneg_right hεd hζ0.le
      linarith only [this]
    rw [hδ_def]; linarith only [e1, e2, e3, hζbexp, hb0]
  have hξ1 : Aexp * ξ ≤ ζ * ε * cw / 2 := by rw [hAξ]; exact min_le_left _ _
  have hξ2 : Aexp * ξ ≤ κ' / 4 := by rw [hAξ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hξ2N : Aexp * ξ ≤ κN' / 4 := by
    rw [hAξ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hTpos := cnegU4_posPairs hP
    (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) (csmp4A P)
    (csmp4Bp P) hBp has (ccharEnum S) b hc Yn hζ0 hε hε1.le (csmp4_R0 hQ2) hR16 hRle cellBad
    (abs_nonneg Cw) hcw.le hvol' hκ hcξ hCξ hcell Jt M hM hYn hYL₀ hNHW hJt1 hQ1 hQN hNQ hAη
    hη0 hη1 (show η ≤ (s : ℝ) by linarith only [hη1, hs1]) hηδ hYb1 hYb2 hξ0 hCdiv1 hCdiv hεκ
    hΛA hξ1 hξ2 hcnt
  -- the facts of case (B)
  have hWdec := hWdecN _ (hNB _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))))
  have hAm := hAmN _ (hNB _ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))))
  have hrhoH := hrhoHm _ (hNB _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hlo, hup⟩ := cnegU4_Jm_logsII (ε := ε) (Lν := Lstar * csampNu β) (A := Aexp) hP1 hY1
    hYΛ hΛA' hζ0 hζ1 hε1.le hsA
  obtain ⟨Jm, hJm1, hJm2, hJm3, hJm4⟩ := hJmN _ (hNB _ (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) (Λ ^ s) (Y ^ (1 / 4 : ℝ))
    (Real.rpow_pos_of_pos hY0 _) (pow_pos hΛ0 _) hlo hup
  have hentry : 2 * Fβ < Y ^ (1 / 4 : ℝ) / (2 * csmp4Bp P) := by
    have h := csmp4_le_rpow_of (by positivity) (by norm_num) hYent
    have hB0 : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    rw [lt_div_iff₀ (by positivity)]
    have e : 2 * Fβ * (2 * (csmp4Bp P : ℝ)) = 4 * csmp4Bp P * Fβ := by ring
    linarith only [h, e]
  have hbig3 : 1 ≤ lc1 * Y ^ (1 / 8 - ζ / 4) := by
    have h := csmp4_le_rpow_of (inv_nonneg.mpr hlc1.le) hζ8 hYlc1
    calc (1 : ℝ) = lc1 * lc1⁻¹ := (mul_inv_cancel₀ hlc1.ne').symm
      _ ≤ lc1 * Y ^ (1 / 8 - ζ / 4) := mul_le_mul_of_nonneg_left h hlc1.le
  have hbig6 : (6 * cnegSDualM β * lc1) ^ 2 ≤ Y ^ ζ :=
    hNB _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hTneg := cnegU4_negPairs hP hd
    (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) (csmp4A P)
    (csmp4Bp P) hBp has (ccharEnum S) b (csmp4_hint hPI) Yn hζ0.le hε1.le (csmp4_R0 hQ2) hR16
    hRle cellBad (abs_nonneg Cw) hcw.le hvol' hκN hcellN Jm M hM hYn hYL₀N
    (hfreqN _ (hNB _ (le_trans (le_max_left _ _) (le_max_left _ _)))) hJm3 hrhoH hQ1 hQN hNQ
    hAη hη0 hη1 (show η ≤ (s : ℝ) by linarith only [hη1, hs1]) hbig3 hbig6 hξ0 hCdiv1 hCdiv
    hεκN hΛA hξ1 hξ2N hcntN hε.le
  -- the good pairs
  have hMK' : (Y ^ ζ) ^ (K0 ^ 11) ≤ (M : ℝ) := by
    rw [← Real.rpow_mul hY0.le]; exact hMK
  obtain ⟨good, hgcard, hgood⟩ := hbox' Y hYb M hMK' hM
  -- the long-box scale facts
  have hΛδ : ((M : ℝ) * Yn) ^ δ ≤ (Yn : ℝ) ^ (2 * (1 / 100 : ℝ)) := by
    have h1 : ((M : ℝ) * Y) ^ δ ≤ (Y ^ Aexp) ^ δ := Real.rpow_le_rpow hΛ0.le hΛA' hδ0
    have h2 : (Y ^ Aexp) ^ δ = Y ^ (3 / 200 : ℝ) := by
      rw [← Real.rpow_mul hY0.le, hAexp, hδ_def]; congr 1; field_simp
    have h3 : Y ^ (3 / 200 : ℝ) ≤ Y ^ (2 * (1 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    exact h1.trans (h2.le.trans h3)
  have hwmY : 3 * (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) ≤ Y := by
    have h3 : (3 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := csmp4_le_rpow_of (by norm_num) (by norm_num) (by
      rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [hY9])
    have h1 : (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) = Y ^ (3 * ζ + 2 * τ) := by
      rw [← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]; ring_nf
    have hζτ : ζ ≤ τ := le_trans (le_mul_of_one_le_right hζ0.le (by linarith only [hK02]))
      hζK5
    have h2 : Y ^ (3 * ζ + 2 * τ) ≤ Y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hζτ, hτ1])
    have h4 : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
      rw [← Real.rpow_add hY0]; norm_num
    have h5 : 0 ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hY0.le _
    calc 3 * (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) = 3 * Y ^ (3 * ζ + 2 * τ) := by rw [mul_assoc, h1]
      _ ≤ 3 * Y ^ (1 / 2 : ℝ) := by linarith only [h2]
      _ ≤ Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h3 h5
      _ = Y := h4
  have hζK : ζ * K0 ^ 11 ≤ 1 / 2 := le_trans hζK11 (by linarith only [hb4, hδ1])
  -- the window facts, the size of the last positive window and the depth
  have hJtc : (Jt : ℝ) ≤ Lstar * (2 / ε) + 1 := by
    have h5 : (Jt : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := by exact_mod_cast hJU
    linarith only [h5, hU2]
  have hJmN' : Jm < cnegHm β ε (Y ^ ζ) + cnegUpperCount
      (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε (Y ^ ζ) := by
    show Jm < cnegHm β ε (Y ^ ζ) + (csampUpperCount β Lstar ε (Y ^ ζ) + 1 - cnegHm β ε (Y ^ ζ))
    omega
  have hJmc : (Jm : ℝ) ≤ Lstar * (2 / (ε * csampNu β)) + 1 := by
    have h5 : (Jm : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := by exact_mod_cast hJm2
    have h6 : Lstar * (2 / ε) ≤ Lstar * (2 / (ε * csampNu β)) := by
      apply mul_le_mul_of_nonneg_left _ hLs0.le
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_of_le_one_right hε.le hν1
    linarith only [h5, hU2, h6]
  refine ⟨Jt, Jm, ⟨⟨hA1H, hW1, hWlo, hr₀, hHJ, hJ', hJtc⟩, hRA1, hRHm, hJm1, hJmN', hJmc⟩,
    hJt1, ?_⟩
  obtain ⟨bad, hbad, e, he0, hesum, hrep⟩ := cxfsm_typeII_pairs hP hd hcode P hPI hP1 hlead S k
    hυ hL jstar (Hyp ε (Y ^ ζ)) (hres ε (Y ^ ζ)) (hemp ε (Y ^ ζ) hQ0) b Q₀ hQ₀ hε
    hε1.le hζ0.le M Yn hM hY1 good hgcard hgood hCbox read cellBad hread hδsp hsp hRmono
    (by linarith only [hYx₀]) hCR0 hCR hjjJ hYJS hTN hDstN hA1H hW0 hr₀ hQ2 hQN Jt hHJ hJ'
    hJt2 hΛδ hwmY hζK5 hζK hτ1 hWdec hAm Jm hJm1 hJm2 hJm3 hJm4 hK20 hK2N0
    hTpos hTneg (le_trans (min_le_left _ _) (min_le_right _ _))
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  refine ⟨bad, hbad, e, he0, hesum, fun m₁ hm₁ m₂ hm₂ hnot => ⟨?_, hrep m₁ hm₁ m₂ hm₂ hnot⟩⟩
  rw [Finset.mem_Ico] at hm₁ hm₂
  exact cxfsm_depthII hP hd hPI hP1 hlead hCa b (ccharEnum S) hΛ0 (hYCa.trans hYΛ) hentry hJm3
    m₁ m₂ hm₁.1 hm₂.1 hY0.le

end GelfondSarnak.PisotNumeration
