import GelfondSarnak.PisotNumeration.CXFsmAuxI
import GelfondSarnak.PisotNumeration.CNegUTypeIAux
import GelfondSarnak.PisotNumeration.CSmp4TypeI

/-!
# The case-(B) Type I statement for window systems

Paper, Proposition `c:arithmetic-sampling`, case (B), Type I (`g = 1`, `Y = X/m_1`), for the
window systems of case (B) of the proof of Theorem `c:full-automata` (`CXFcmSampI`): the
analogue of `cnegU4_typeI`, for an arbitrary test predicate `Hyp` that is closed under deleting
atoms, holds for the empty measure and is supplied on every long box (`CXFsmBoxTestsI`). The
last positive upper window `J_t` (`csmp4_Jt`) and the deep label `J_-` (`cnegU4_Jm`) are chosen
per interval, before the window system; the window facts `CXFcmWin`, the size bound
`β^{(J_t+1)W} ≤ X^{s−1/100}` and the depth `J_- W ≤ j(P(m_1 z) + b)` for `z ≥ X/m_1`
(c:preperiod-entry) are exported.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, case (B), Type I boxes, for window systems of case (B) and a
test predicate `Hyp` (closed under deleting atoms, true for the empty measure, supplied on long
boxes), given `c:negative-frequency` (`hF`) for `β`. -/
theorem cxfsm_typeI (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (hwin : CTorWindowStatement β)
    (hF : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Real.exp (η * j) →
        csampRho β ^ j * Real.exp (-(δ * j)) ≤ ‖cnegFreq β k j‖)
    (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (k : ℕ)
    {bexp υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar)
    (hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4)
    (hbζ : 4000 * (P.natDegree : ℝ) * bexp ≤ csmp3Zeta1 β P.natDegree)
    (hLsν : 2 * (P.natDegree : ℝ) ≤ Lstar * csampNu β * csmp3Zeta1 β P.natDegree)
    (jstar : Fin S.card)
    (Hyp : ℝ → ℝ → CSampLocalData
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) → Prop)
    (hres : ∀ (ε N : ℝ) (data : CSampLocalData
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)),
      Hyp ε N data → ∀ (keep : Fin data.count → Prop) [DecidablePred keep],
        Hyp ε N (csmp4Restrict data keep))
    (hemp : ∀ ε N : ℝ, 0 < csampQ β ε N → Hyp ε N (csmp4Empty _))
    (hboxI : CXFsmBoxTestsI P hP1 S jstar hυ hL Hyp) :
    CXFcmSampI (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
      (fun ε N Fl Y G J err => CXFsmRepG (Hyp ε N) ε N k Fl Y G J err) P k (ccharEnum S) bexp
      (csmp3Zeta1 β P.natDegree) := by
  unfold CXFcmSampI
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set c : Fld β := 1 with hcdef
  have hc1 : ((c : Fld β) : ℝ) = 1 := by simp [hcdef]
  have hc : 0 < (c : ℝ) := by rw [hc1]; exact one_pos
  have hc0 : c ≠ 0 := one_ne_zero
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  obtain ⟨hζ0, hζK5, hζK11, hK2⟩ := csmp4_K0_facts hP hd P.natDegree
  have hτ0 := csmp3Tau_pos P.natDegree
  have hτ1 := csmp3Tau_le hP1
  set s := P.natDegree with hs_def
  set ζ := csmp3Zeta1 β s with hζ_def
  set τ := csmp3Tau s with hτ_def
  set K0 : ℝ := (csmp3K0 β s : ℝ) with hK0_def
  set d := dimP β with hd_def
  have hζτ : ζ ≤ τ := le_trans (le_mul_of_one_le_right hζ0.le (by linarith)) hζK5
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hLs : 2 * (s : ℝ) ≤ Lstar * ζ := by
    have hLs0' : 0 ≤ Lstar * ζ := by
      have : 0 ≤ Lstar * csampNu β * ζ := le_trans (by positivity) hLsν
      have h' : 0 ≤ Lstar * ζ * csampNu β := by linarith [mul_right_comm Lstar (csampNu β) ζ]
      exact nonneg_of_mul_nonneg_left h' hν
    have : Lstar * csampNu β * ζ ≤ Lstar * ζ := by
      rw [mul_right_comm]; exact mul_le_of_le_one_right hLs0' hν1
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
  have hη0 : 0 < ζ / 4 := by positivity
  have hη1 : ζ / 4 ≤ 1 := by linarith
  obtain ⟨κ, L₀, cξ, Cξ, hκ, hcξ, hCξ, hcell⟩ := csmp4_cell_count (β := β) hP1 hη0 hη1
  obtain ⟨ε₀, hε₀, hbox⟩ := hboxI Ca JS hJS1
  obtain ⟨κN, L₀N, hκN, hcellN⟩ := cnegT_neg_cell_count (β := β) hP1 hη0 hη1
  obtain ⟨εf, hεf, hfl⟩ := cnegU4_freq_low hP hd hF (A := 2 * (s : ℝ)) (by positivity)
  set κ' := min κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  set κN' := min κN 1 with hκN'
  have hκN'0 : 0 < κN' := lt_min hκN one_pos
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA10 : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
  refine ⟨min (min (min ε₀ (1 / 100)) (min (1 / (10 * ((csampA1 β : ℝ) + 1)))
      (min (1 / (2 * ((csampF2 β : ℝ) + 1))) (min (κ' / (20 * ((d : ℝ) + 1)))
        (1 / (1000 * ((d : ℝ) + 1)))))))
      (min εf (κN' / (20 * ((d : ℝ) + 1)))), by positivity, fun ε hε hεε₁ => ?_⟩
  simp only [lt_min_iff] at hεε₁
  obtain ⟨⟨⟨hεε₀, hε1⟩, hεA', hεF', hεκ', hεd'⟩, hεf', hεκN''⟩ := hεε₁
  have hεA : ε * (10 * ((csampA1 β : ℝ) + 1)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεA'; linarith
  have hεF : ε * csampF2 β ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεF'
    linarith
  have hζ1 : ζ ≤ 1 := by linarith
  have hεκ : 10 * ε * d * ζ ≤ κ' / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεκ'
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) hζ1
    linarith
  have hεκN : 10 * ε * d * ζ ≤ κN' / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεκN''
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) hζ1
    linarith
  have hεd : 10 * ε * d * ζ ≤ ζ / 100 := by
    rw [lt_div_iff₀ (by positivity)] at hεd'
    have h2 : ε * (1000 * ((d : ℝ) + 1)) * ζ ≤ 1 * ζ :=
      mul_le_mul_of_nonneg_right hεd'.le hζ0.le
    linarith [mul_nonneg hε.le hζ0.le]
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
  set N₁₁ : ℝ := (4 * cnegSDualM β * lc1) ^ 2 with hN₁₁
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
  have hLs0 : 0 < Lstar := by
    have : 0 < Lstar * ζ := by linarith
    exact pos_of_mul_pos_left this hζ0.le
  set Cw' := |Cw| with hCw'
  set Ccnt : ℝ := Lstar * (2 / ε) + 1 with hCcnt
  set C2 : ℝ := 2 * (S.card : ℝ) * Ccnt * 64 ^ d * Cw' * (2 * β ^ cw + 2 ^ (d + 1)) with hC2
  set CG : ℝ := 2 * CR * 5 ^ s / (c : ℝ) with hCG
  set C3 : ℝ := 3 * (S.card : ℝ) * ((CG + 1 + δsp) / δsp) with hC3
  have hC2 : 0 ≤ C2 := by positivity
  have hCG0 : 0 ≤ CG := by positivity
  have hC3 : 0 ≤ C3 := by positivity
  set CcntN : ℝ := Lstar * (2 / ε) + 2 with hCcntN
  set C2N : ℝ := 2 * (S.card : ℝ) * CcntN * 64 ^ d * Cw' * (2 * β ^ cw + 2 ^ (d + 1)) with hC2N
  have hC2N : 0 ≤ C2N := by positivity
  have hdM := cnegS_dualM_nonneg (β := β)
  set C4 : ℝ := 3 * (S.card : ℝ) * (d : ℝ) * (2 * CR * 5 ^ s * cnegSDualM β + 1) with hC4
  have hC4 : 0 ≤ C4 := by positivity
  set cerr : ℝ := min (min (2 * ζ) (ζ * ε * cw)) (min (min (κ' / 2) (κN' / 2)) (1 / 2))
    with hcerr
  have hcerr0 : 0 < cerr := by positivity
  have hζ8 : 0 < 1 / 8 - ζ / 4 := by linarith only [hζτ, hτ1]
  set Fβ : ℝ := (⌊β⌋₊ : ℝ) / (1 - csampRho β) with hFβ
  have hFβ0 : 0 ≤ Fβ := div_nonneg (Nat.cast_nonneg _) (by linarith)
  set Y₀P : ℝ := max (max (max Y₀b (Nthr ^ (1 / ζ))) (max (x₀ + 1) JS))
    (max (max L₀ 9) (max ((16 * lc0 * Cξ) ^ (1 / (ζ / 4)))
      ((2 ^ d / (lc0 * cξ)) ^ (1 / (ζ / 4))))) with hY₀P_def
  set Y₀B : ℝ := max (max (NthrB ^ (1 / ζ)) L₀N) (max (max (1 + 2 * s * Ca)
    (lc1⁻¹ ^ (1 / (1 / 8 - ζ / 4)))) ((4 * csmp4Bp P * Fβ + 1) ^ (1 / (1 / 4 : ℝ))))
    with hY₀B_def
  set Y₀ : ℝ := max Y₀P Y₀B with hY₀_def
  have hY₀1 : 1 ≤ Y₀ := le_trans hY₀b (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))))
  refine ⟨Cbox + 2 * C2 + 2 * C2N + C3 + C4 + 3, cerr, Y₀ ^ 2, by positivity, hcerr0,
    one_le_pow₀ hY₀1,
    fun X hX b Q₀ hQ₀ m₁ hm₁ hm₁X J => ?_⟩
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hY₀1) hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  have hlogX : 0 ≤ Real.logb β X := Real.logb_nonneg hβ hX1
  suffices key : ∀ Y : ℝ, Y = X / m₁ → ∀ Jf : Finset ℕ, Set.OrdConnected (Jf : Set ℕ) →
      (∀ n ∈ Jf, Y ≤ n) → (∀ n ∈ Jf, (n : ℝ) < 2 * Y) →
      ∃ Jt Jm : ℕ, CXFcmWin (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
          ε (Y ^ ζ) Jt Jm ∧
        β ^ ((Jt + 1) * csampW β ε (Y ^ ζ)) ≤ X ^ ((s : ℝ) - 1 / 100) ∧
        (∀ i j (z : ℤ), Y ≤ (z : ℝ) → Jm * csampW β ε (Y ^ ζ) ≤
          ccharEntryIndex β (cfcmSV P b (fun _ : Fin 1 => (m₁ : ℝ)) (ccharEnum S) i j (z : ℝ))) ∧
        ∀ Sy : CXFcmSys (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL),
          Sy.Bounded →
        Sy.TermOK (cfcmSV P b (fun _ => (m₁ : ℝ)) (ccharEnum S)) Y
          (Jt * csampW β ε (Y ^ ζ)) →
        CXFsmRepG (Hyp ε (Y ^ ζ)) ε (Y ^ ζ) k Sy.Fl Y
          (fun y => cxfcmSAct ε (Y ^ ζ) Sy Q₀ (fun _ => (m₁ : ℝ))
            (cfcmSV P b (fun _ => (m₁ : ℝ)) (ccharEnum S)) Jt Jm (y : ℝ)) Jf
          ((Cbox + 2 * C2 + 2 * C2N + C3 + C4 + 3) * Y ^ (-cerr)) by
    exact key _ rfl J.indices J.orderConnected J.lower J.upper
  intro Y hYdef Jf hJo hJl hJu
  -- the scale `Y`
  have hm₁0 : (0 : ℝ) < m₁ := lt_of_lt_of_le one_pos hm₁r
  have hXY : X = m₁ * Y := by rw [hYdef]; field_simp
  have hYX12 : X ^ (1 / 2 : ℝ) ≤ Y := by
    have h1 : X / X ^ (2 * bexp) ≤ Y := by
      rw [hYdef]; exact div_le_div_of_nonneg_left hX0.le hm₁0 hm₁X
    have h2 : X / X ^ (2 * bexp) = X ^ (1 - 2 * bexp) := by
      rw [Real.rpow_sub hX0, Real.rpow_one]
    have h3 : X ^ (1 / 2 : ℝ) ≤ X ^ (1 - 2 * bexp) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hb4])
    rw [h2] at h1; exact h3.trans h1
  have hY₀Y : Y₀ ≤ Y := by
    refine le_trans ?_ hYX12
    refine csmp4_le_rpow_of (by linarith only [hY₀1]) (by norm_num) ?_
    rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hX
  have hY1 : 1 ≤ Y := le_trans hY₀1 hY₀Y
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hXY2 : X ≤ Y ^ 2 := by
    have h1 : (X ^ (1 / 2 : ℝ)) ^ 2 = X := by
      rw [← Real.rpow_mul_natCast hX0.le]; norm_num
    have h2 : (X ^ (1 / 2 : ℝ)) ^ 2 ≤ Y ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hX0.le _) hYX12 2
    rw [h1] at h2; exact h2
  have hYX : Y ≤ X := by rw [hXY]; exact le_mul_of_one_le_left hY0.le hm₁r
  have hYge : ∀ T : ℝ, T ≤ Y₀P → T ≤ Y := fun T hT =>
    le_trans (le_trans hT (le_max_left _ _)) hY₀Y
  have hYgeB : ∀ T : ℝ, T ≤ Y₀B → T ≤ Y := fun T hT =>
    le_trans (le_trans hT (le_max_right _ _)) hY₀Y
  have hYNB : NthrB ^ (1 / ζ) ≤ Y := hYgeB _ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hYL₀N : L₀N ≤ Y := hYgeB _ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hYCa : 1 + 2 * s * Ca ≤ Y := hYgeB _ (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hYlc1 : lc1⁻¹ ^ (1 / (1 / 8 - ζ / 4)) ≤ Y := hYgeB _ (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hYent : (4 * csmp4Bp P * Fβ + 1) ^ (1 / (1 / 4 : ℝ)) ≤ Y :=
    hYgeB _ (le_trans (le_max_right _ _) (le_max_right _ _))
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
  have hYb1 : (16 * lc0 * Cξ) ^ (1 / (ζ / 4)) ≤ Y := hYge _ (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hYb2 : (2 ^ d / (lc0 * cξ)) ^ (1 / (ζ / 4)) ≤ Y := hYge _ (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  -- the scale `N = Y^ζ`
  have hNthr : Nthr ≤ Y ^ ζ := csmp4_le_rpow_of (by linarith only [hNthr1]) hζ0 hYN
  have hNi : ∀ T : ℝ, T ≤ Nthr → T ≤ Y ^ ζ := fun T hT => le_trans hT hNthr
  have hNthrB : NthrB ≤ Y ^ ζ := csmp4_le_rpow_of (by linarith only [hNthrB1]) hζ0 hYNB
  have hNiB : ∀ T : ℝ, T ≤ NthrB → T ≤ Y ^ ζ := fun T hT => le_trans hT hNthrB
  obtain ⟨hT1, hTN, hDstN, -, -⟩ := hDT _ (hNi _ (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  obtain ⟨hA1H, hW0, hr₀⟩ := hr0 _ (hNi _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hN1, hW1, hWle, hWlo, hQ2, hQN, hNQ, hlogQlo, hlogQ⟩ := hcs _ (hNi _ (le_trans
    (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨hW₀, -, hNHW, -⟩ := hpf _ (hNi _ (le_trans (le_max_left _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨-, -, -, -, -, hHWlt, -⟩ := hsc _ (hNi _ (le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  -- the error exponents
  have hYc : ∀ a : ℝ, cerr ≤ a → Y ^ (-a) ≤ Y ^ (-cerr) := fun a ha =>
    csmp4_rpow_le_rpow_neg hY1 ha
  have hcerr_half : cerr ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hYh : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-cerr) := hYc _ hcerr_half
  have hYpos : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  -- the logarithmic window facts
  obtain ⟨hHW, hUW⟩ := cxfsm_HW_UW hP hε1.le hζ0 (by linarith only [hζτ, hτ1, hs1]) hs1 hY1
    hYX hXY2 hLs hW1 hWle hHWlt
  have hUC : (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) ≤ Lstar * (2 / ε) + 1 := by
    have hlq0 : 0 ≤ Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) :=
      mul_nonneg hLs0.le (le_trans (by positivity) hlogQlo)
    have h2 := Nat.ceil_lt_add_one hlq0
    have h3 : Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) ≤ Lstar * (2 / ε) :=
      mul_le_mul_of_nonneg_left hlogQ hLs0.le
    have h4 : (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) =
        (⌈Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ)⌉₊ : ℝ) := rfl
    linarith only [h2, h3, h4]
  have hcnt : ((clocUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ Lstar * (2 / ε) + 1 := by
    have h1 : clocUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount β Lstar ε (Y ^ ζ) := Nat.sub_le _ _
    have h1' : ((clocUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := by
      exact_mod_cast h1
    linarith only [h1', hUC]
  have hcntN : ((cnegUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ Lstar * (2 / ε) + 2 := by
    have h1 : cnegUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount β Lstar ε (Y ^ ζ) + 1 := Nat.sub_le _ _
    have h1' : ((cnegUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) + 1 := by
      exact_mod_cast h1
    linarith only [h1', hUC]
  have hbig1 : 8 * (2 * ((csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)))) * Cξ ≤ Y ^ (ζ / 4) := by
    have h := csmp4_le_rpow_of (mul_nonneg (mul_nonneg (by norm_num) hlc0.le) hCξ.le)
      (by positivity) hYb1
    have e : 8 * (2 * ((csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)))) * Cξ = 16 * lc0 * Cξ := by
      rw [hlc0_def]; ring
    rw [e]; exact h
  have hbig2 : 1 ≤ (csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)) / 2 ^ d * cξ * Y ^ (ζ / 4) := by
    have h := csmp4_le_rpow_of (div_nonneg (by positivity) (mul_pos hlc0 hcξ).le)
      (by positivity) hYb2
    have hp : 0 < lc0 / 2 ^ d * cξ := mul_pos (div_pos hlc0 (by positivity)) hcξ
    have e : (csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)) = lc0 := rfl
    rw [e]
    calc (1 : ℝ) = lc0 / 2 ^ d * cξ * (2 ^ d / (lc0 * cξ)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le
  have hwmY : 3 * (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) ≤ Y := by
    have h3 : (3 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := csmp4_le_rpow_of (by norm_num) (by norm_num) (by
      rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [hY9])
    have h1 : (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) = Y ^ (3 * ζ + 2 * τ) := by
      rw [← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]; ring_nf
    have h2 : Y ^ (3 * ζ + 2 * τ) ≤ Y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hζτ, hτ1])
    have h4 : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
      rw [← Real.rpow_add hY0]; norm_num
    have h5 : 0 ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hY0.le _
    calc 3 * (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) = 3 * Y ^ (3 * ζ + 2 * τ) := by rw [mul_assoc, h1]
      _ ≤ 3 * Y ^ (1 / 2 : ℝ) := by linarith only [h2]
      _ ≤ Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h3 h5
      _ = Y := h4
  -- the facts of case (B)
  have hNB : ∀ T : ℝ, T ≤ NthrB₀ → T ≤ Y ^ ζ := fun T hT => hNiB T (le_trans hT (le_max_left _ _))
  obtain ⟨hRA1, hRHm⟩ := hRwinN _ (hNiB _ (le_max_right _ _))
  have hWdec := hWdecN _ (hNB _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))))
  have hAm := hAmN _ (hNB _ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))))
  have hrhoH := hrhoHm _ (hNB _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hlo, hup⟩ := cnegU4_Jm_logs (ε := ε) (Lν := Lstar * csampNu β) hP1 hY1 hYX hXY2 hζ0
    (by linarith only [hζτ, hτ1]) hε.le hε1.le hLsν
  have hXs0 : 0 < X ^ s := pow_pos hX0 _
  obtain ⟨Jm, hJm1, hJm2, hJm3, hJm4⟩ := hJmN _ (hNB _ (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) (X ^ s) (Y ^ (1 / 4 : ℝ))
    (Real.rpow_pos_of_pos hY0 _) hXs0 hlo hup
  have hρJ0 : 0 ≤ csampRho β ^ (Jm * csampW β ε (Y ^ ζ)) := pow_nonneg hρ0.le _
  have hYJ := cnegU4_rhoJ_low hY1 hX0 hXY2 hρJ0 hJm3
  have hfreq : ∀ jj : ℕ, (cnegHm β ε (Y ^ ζ) - 1) * csampW β ε (Y ^ ζ) ≤ jj →
      jj ≤ (Jm - 1) * csampW β ε (Y ^ ζ) → ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
        (‖k‖ : ℝ) ≤ (⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ : ℕ) →
        csampRho β ^ (Jm * csampW β ε (Y ^ ζ)) * Y ^ (-(1 / 8 : ℝ)) ≤
          ‖cnegFreq β k jj‖ := fun jj h1 h2 =>
    hfreqN _ (hNB _ (le_trans (le_max_left _ _) (le_max_left _ _))) Y Jm hY1 hYJ jj h1
      (h2.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hRlow : ∀ x : ℝ, 1 + 2 * s * Ca ≤ x →
      x ^ s / (2 * csmp4Bp P) ≤ csmp2PolyR s (csmp4A P) (csmp4Bp P) x := fun x hx =>
    cnegT_polyR_ge hP1 hBp hCa has hx
  have hx₁ : 1 + 2 * s * Ca ≤ X := hYCa.trans hYX
  have hentry : 2 * Fβ < Y ^ (1 / 4 : ℝ) / (2 * csmp4Bp P) := by
    have h := csmp4_le_rpow_of (by positivity) (by norm_num) hYent
    have hB0 : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    rw [lt_div_iff₀ (by positivity)]
    have e : 2 * Fβ * (2 * (csmp4Bp P : ℝ)) = 4 * csmp4Bp P * Fβ := by ring
    linarith only [h, e]
  have hbig3 : 1 ≤ (csmp4A P s : ℝ) / csmp4Bp P * Y ^ (1 / 8 - ζ / 4) := by
    have h := csmp4_le_rpow_of (inv_nonneg.mpr hlc1.le) hζ8 hYlc1
    have e : (csmp4A P s : ℝ) / csmp4Bp P = lc1 := rfl
    rw [e]
    calc (1 : ℝ) = lc1 * lc1⁻¹ := (mul_inv_cancel₀ hlc1.ne').symm
      _ ≤ lc1 * Y ^ (1 / 8 - ζ / 4) := mul_le_mul_of_nonneg_left h hlc1.le
  have hbig4 : 2 * csampQ β ε (Y ^ ζ) ^ 10 * cnegSDualM β * (Y ^ ζ) ^ (-1 : ℝ) *
      ((csmp4A P s : ℝ) / csmp4Bp P * (Y ^ ζ) ^ (1 / 1000 : ℝ)) ≤
        (2 * Y) ^ (-(ζ / 4)) :=
    cnegU4_big4 hY1 rfl hζ0 (by linarith only [hζτ, hτ1]) hε1.le (by linarith only [hQ2]) hQN
      hdM hlc1.le (by
        have e : (4 * cnegSDualM β * ((csmp4A P s : ℝ) / csmp4Bp P)) ^ 2 = N₁₁ := rfl
        rw [e]; exact hNB _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))))
  -- the last positive upper window and the deep label
  obtain ⟨Jt, hHJ, hJU, hJt1, hJt2⟩ := csmp4_Jt hβ hX0 hW1 hHW hUW
  have hJ' : Jt ≤ csampH β ε (Y ^ ζ) + clocUpperCount
      (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε (Y ^ ζ) := by
    show Jt ≤ _ + (csampUpperCount β Lstar ε (Y ^ ζ) - _)
    omega
  have hJtc : (Jt : ℝ) ≤ Lstar * (2 / ε) + 1 := by
    have h5 : (Jt : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := by exact_mod_cast hJU
    linarith only [h5, hUC]
  have hJmN' : Jm < cnegHm β ε (Y ^ ζ) + cnegUpperCount
      (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε (Y ^ ζ) := by
    show Jm < cnegHm β ε (Y ^ ζ) + (csampUpperCount β Lstar ε (Y ^ ζ) + 1 - cnegHm β ε (Y ^ ζ))
    omega
  have hJmc : (Jm : ℝ) ≤ Lstar * (2 / (ε * csampNu β)) + 1 := by
    have h5 : (Jm : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := by exact_mod_cast hJm2
    have h6 : Lstar * (2 / ε) ≤ Lstar * (2 / (ε * csampNu β)) := by
      apply mul_le_mul_of_nonneg_left _ hLs0.le
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_of_le_one_right hε.le hν1
    linarith only [h5, hUC, h6]
  have hdepth : ∀ i j (z : ℤ), Y ≤ (z : ℝ) → Jm * csampW β ε (Y ^ ζ) ≤
      ccharEntryIndex β (cfcmSV P b (fun _ : Fin 1 => (m₁ : ℝ)) (ccharEnum S) i j (z : ℝ)) := by
    intro i j z hz
    have hz' : X ≤ ((fun _ : Fin 1 => m₁) i : ℝ) * z := by
      rw [hXY]; exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
    exact cxfsm_depth hP hd hPI hP1 hlead hCa b (fun _ : Fin 1 => m₁) (ccharEnum S) hX0 hx₁
      hentry hJm3 i j z hz'
  refine ⟨Jt, Jm, ⟨⟨hA1H, hW1, hWlo, hr₀, hHJ, hJ', hJtc⟩, hRA1, hRHm, hJm1, hJmN', hJmc⟩,
    hJt1, hdepth, fun Sy hSy hTm => ?_⟩
  have hG : ∀ n, ‖(fun y : ℕ => cxfcmSAct ε (Y ^ ζ) Sy Q₀ (fun _ => (m₁ : ℝ))
      (cfcmSV P b (fun _ => (m₁ : ℝ)) (ccharEnum S)) Jt Jm (y : ℝ)) n‖ ≤ 1 := fun n =>
    cxfsm_act_norm ε _ Sy hSy Q₀ _ _ Jt Jm _
  -- short intervals
  have hshort : (Jf.card : ℝ) ≤ (Y ^ ζ) ^ (K0 ^ 11) + 1 →
      CXFsmRepG (Hyp ε (Y ^ ζ)) ε (Y ^ ζ) k Sy.Fl Y
        (fun y : ℕ => cxfcmSAct ε (Y ^ ζ) Sy Q₀ (fun _ => (m₁ : ℝ))
          (cfcmSV P b (fun _ => (m₁ : ℝ)) (ccharEnum S)) Jt Jm (y : ℝ)) Jf
        ((Cbox + 2 * C2 + 2 * C2N + C3 + C4 + 3) * Y ^ (-cerr)) := fun hcard =>
    cxfsm_short (hemp ε (Y ^ ζ) (by linarith only [hQ2])) Sy.Fl hG rfl hY1 Jf hcard
      (by positivity) hζ0.le (by linarith only [hζK11, hτ1])
      (by linarith only [hCbox, hC2, hC3, hC2N, hC4]) hcerr_half
  by_cases hne : Jf.Nonempty
  swap
  · apply hshort
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (Y ^ ζ) ^ (K0 ^ 11) := Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _
    linarith only [this]
  obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ := csmp4_Jbox Jf hJo hJl hJu hne
  by_cases hlong : (Y ^ ζ) ^ (K0 ^ 11) ≤ L
  swap
  · apply hshort
    have : (Jf.card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
    linarith only [this, not_le.mp hlong]
  -- the long box
  have hY0' : (0 : ℝ) ≤ Y := hY0.le
  have hA₀ : Y / 2 ≤ ((Anat : ℤ) : ℝ) := by push_cast; linarith only [hAY, hY0]
  have hDst1 : 1 ≤ csmp4Bp P * (calgL0 c * calgNβ β ^ csampM0 β ε (Y ^ ζ)) :=
    Nat.mul_pos hBp (Nat.mul_pos (calgL0_pos c) (pow_pos (calgNβ_pos hβ0.ne') _))
  have hms : (m₁ : ℝ) ^ s ≤ (Y ^ ζ) ^ (1 / 1000 : ℝ) := by
    have h1 : (m₁ : ℝ) ^ s ≤ (X ^ (2 * bexp)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hm₁X s
    have h2 : (X ^ (2 * bexp)) ^ s = X ^ (2 * bexp * s) := by
      rw [← Real.rpow_mul_natCast hX0.le]
    have h3 : X ^ (2 * bexp * s) ≤ X ^ ((1 / 2 : ℝ) * (ζ / 1000)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hbζ])
    have h4 : X ^ ((1 / 2 : ℝ) * (ζ / 1000)) = (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) :=
      Real.rpow_mul hX0.le _ _
    have h5 : (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) ≤ Y ^ (ζ / 1000) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hYX12 (by positivity)
    have h6 : (Y ^ ζ) ^ (1 / 1000 : ℝ) = Y ^ (ζ / 1000) := by
      rw [← Real.rpow_mul hY0.le]; ring_nf
    rw [h6]; rw [h2] at h1; rw [h4] at h3; exact h1.trans (h3.trans h5)
  obtain ⟨bad, htr, hYnn, hw, hPLH⟩ := hbox' Y hYb
    (cnegTPPI P hP1 hlead S jstar υ Lstar 1 2 1 1 hυ hL b m₁ hm₁ _ hDst1) rfl rfl
    (fun l hl => hCa l hl) hjjJ (csmp4_ccharEnum_injective S) (csmp4_hint hPI) has
    (fun i => by show (1 : ℤ) ≤ m₁; exact_mod_cast hm₁)
    (fun i => by
      show |((m₁ : ℤ) : ℝ)| ^ s ≤ _
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hms)
    (Anat : ℤ) L hA₀ hlong hLY
  obtain ⟨read, cellBad, hvol, hread⟩ := hwin' ε (Y ^ ζ) hW₀
  have hvol' : volume (⋃ g ∈ cellBad, ctorCell ⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (|Cw| * csampQ β ε (Y ^ ζ) ^ (-cw)) :=
    hvol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self Cw)
      (Real.rpow_nonneg (by linarith only [hQ2]) _)))
  have hrep := cxfsm_typeI_long hP hd hcode P hPI hP1 hlead S k hυ hL jstar (Hyp ε (Y ^ ζ))
    (hres ε (Y ^ ζ)) b Q₀ hQ₀ m₁
    hm₁ (X := X) (Y := Y) (N := Y ^ ζ) rfl hε hε1.le hXY hY1 hXY2 Jf Anat L hAY hLY hAL hsub
    hdiff hDst1 bad htr hYnn hw hPLH (abs_nonneg Cw) hcw read cellBad hvol' hread hκ hcξ hCξ
    hcell hκN hcellN hδsp hsp hRmono (by linarith only [hYx₀]) hCR0 hCR hjjJ hYJS hTN hDstN
    hA1H hW0 hr₀ hQ2 hQN hNQ hNHW Jt hHJ hJU hJt1 hJt2 hcnt hYL₀ hYL₀N hbig1 hbig2 hwmY hζ0
    (by linarith only [hζτ, hτ1]) hζK5 hτ1 hεd hεκ hεκN hms hWdec hAm Jm hJm1 hJm2 hJm3 hJm4
    hfreq hrhoH hbig3 hbig4 hcntN Sy hSy hTm
  refine cxfsm_rep_mono hrep ?_
  exact cnegU4_final_I hY1 rfl hCbox hC2 hC2N hC3 hC4
    (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_left _ _) (min_le_right _ _))
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) hcerr_half

end GelfondSarnak.PisotNumeration
