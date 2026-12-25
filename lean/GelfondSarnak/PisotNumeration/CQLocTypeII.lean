import GelfondSarnak.PisotNumeration.CQLocRepII
import GelfondSarnak.PisotNumeration.CSmp4TypeII

/-!
# Paired quadratic words: the Type II statement

Paper, Proposition `c:quadratic-sampling`, Type II (`σ = −1`), as `csmp4_typeII`: for
`M, Y > X^b/2` with `MY ≍ X` the pairs `(m₁, m₂) ∈ [M, 2M)²` outside a sparse bad set admit the
paired local representation of `f(m₁ y) conj f(m₂ y)` on every `J ⊆ [Y, 2Y)` with an error
`e(m₁, m₂)` whose sum over the pairs is `≪ M² Y^{−c}`. The bad cells are those of the positive
reading and of the mirror readings of the labels `H+1, …, J_t` (`cqlocBadU`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

open scoped ComplexConjugate

namespace CQuadData

variable (q : CQuadData)

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:quadratic-sampling, Type II boxes (`σ = −1`). -/
theorem cqloc_typeII (h : q.σ = -1) (hcode : CTorCodeStatement q.β)
    (hwin : CTorWindowStatement q.β) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ)
    {bexp υ Lstar ζ : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu q.β < Lstar)
    (hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4) (hζ0 : 0 < ζ)
    (hζb : ζ ≤ bexp * csmp3Zeta1 q.β P.natDegree)
    (hdυ : (dimP q.β : ℝ) * υ ≤ csmp3Kappa P.natDegree / 8)
    (hLs : 3 * (P.natDegree : ℝ) ≤ Lstar * ζ * bexp) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            CQuadLocalRep
              (ccharShape q.β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
              ε ((Y : ℝ) ^ ζ) k θ (ccharEnum S) Y
              (fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y) *
                conj (cnegF (cquadS q.β) P S b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂) := by
  have hP := q.isPisot
  have hd : 2 ≤ dimP q.β := by rw [q.dimP_eq_two]
  have hβ : 1 < q.β := q.one_lt
  have hβ0 : 0 < q.β := by linarith
  have hc : (0 : ℝ) < ((1 : Fld q.β) : ℝ) := by simp
  have hc0 : (1 : Fld q.β) ≠ 0 := one_ne_zero
  have hA1 := cneg_A1_pos hP hd
  obtain ⟨hζ10, hζK5', hζK11', hK02⟩ := csmp4_K0_facts hP hd P.natDegree
  have hτ0 := csmp3Tau_pos P.natDegree
  have hτ1 := csmp3Tau_le hP1
  have hκs0 := csmp3Kappa_pos hP1
  set s := P.natDegree with hs_def
  set ζ₁ := csmp3Zeta1 q.β s with hζ₁_def
  set τ := csmp3Tau s with hτ_def
  set K0 : ℝ := (csmp3K0 q.β s : ℝ) with hK0_def
  set d := dimP q.β with hd_def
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
  obtain ⟨cw₀, Cw, hcw₀, W₀, hwin'⟩ := csmp4_window hwin
  obtain ⟨cm, Cm, hcm, W₀m, hmir⟩ := q.cqloc_mir_sets h hwin hcode
  obtain ⟨W₁, hW₁⟩ := cqloc_tail_eventually q.one_lt
  set cw := min cw₀ cm with hcw_def
  have hcw : 0 < cw := lt_min hcw₀ hcm
  set η : ℝ := ζ * bexp / 12 with hη_def
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    have : ζ * bexp ≤ 1 := by
      have := mul_le_mul hζ1 hb4 hb0.le (by norm_num)
      linarith only [this]
    linarith
  obtain ⟨κ, L₀, cξ, Cξ, hκ, hcξ, hCξ, hcell⟩ := csmp4_cell_count (β := q.β) hP1 hη0 hη1
  obtain ⟨ε₀, hε₀, hbox⟩ := csmp4_typeII_box hP hd (1 : Fld q.β) hc0 hP1 (csmp4Bp P) hBp (csmp4A P)
    (Ca := Ca) hJS1 (fun l hl => hCa l hl) (csmp4_hint hPI) has S.card Lstar
  set κ' := min κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  have hκ'1 : κ' ≤ 1 := min_le_right _ _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA10 : (0 : ℝ) ≤ csampA1 q.β := Nat.cast_nonneg _
  refine ⟨min (min ε₀ (1 / 100)) (min (1 / (10 * ((csampA1 q.β : ℝ) + 1)))
      (min (1 / (2 * ((csampF2 q.β : ℝ) + 1))) (κ' / (40 * ((d : ℝ) + 1))))), by positivity,
      fun ε hε hεε₁ => ?_⟩
  simp only [lt_min_iff] at hεε₁
  obtain ⟨⟨hεε₀, hε1⟩, hεA', hεF', hεκ'⟩ := hεε₁
  have hεA : ε * (10 * ((csampA1 q.β : ℝ) + 1)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεA'; linarith
  have hεF : ε * csampF2 q.β ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεF'
    linarith
  have hεd40 : ε * (40 * ((d : ℝ) + 1)) ≤ κ' := by
    rw [lt_div_iff₀ (by positivity)] at hεκ'; linarith
  have hεκ : 10 * ε * d * ζ ≤ κ' / 4 := by
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) (by linarith)
    linarith only [h1, hεd40, hε.le]
  have hεd : ε * d ≤ 1 / 40 := by linarith only [hεd40, hκ'1, hε.le]
  -- scale facts
  obtain ⟨Cbox, Y₀b, hCbox, hY₀b, hbox'⟩ := hbox ε hε hεε₀.le ζ hζ0 hζζ₁
  obtain ⟨N₁, hN₁, hDT⟩ := csmp4_DT_le hP hd (1 : Fld q.β) hε hεF hε1.le (csmp4Bp P)
  obtain ⟨N₂, hN₂, hr0⟩ := csmp4_window_r0 hP hε hεA
  obtain ⟨N₃, hN₃, hcs⟩ := cloc_scale hP hε 2 (by norm_num)
  obtain ⟨N₄, hN₄, hpf⟩ := csmp3_pow_facts hP hε (max W₀ (max W₀m W₁))
  obtain ⟨N₅, hN₅, hsc⟩ := csmp3_scale hP hε 0
  set Nthr := max (max N₁ N₂) (max N₃ (max N₄ N₅)) with hNthr_def
  have hNthr1 : 1 ≤ Nthr := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  -- constants of the error
  set lc0 : ℝ := (csmp4A P s : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)) with hlc0_def
  have hlc0 : 0 < lc0 := by
    have : (0 : ℝ) < csmp4A P s := by exact_mod_cast has
    have : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    positivity
  have hLs0 : 0 < Lstar := by
    have : 0 < Lstar * ζ * bexp := by linarith
    have : 0 < Lstar * (ζ * bexp) := by linarith [mul_assoc Lstar ζ bexp]
    exact pos_of_mul_pos_left this (by positivity)
  set Cw' := |Cw| + |Cm| with hCw'
  set Ccnt : ℝ := Lstar * (2 / ε) + 1 with hCcnt
  set CG : ℝ := 2 * CR * 9 ^ s with hCG
  set C3 : ℝ := 3 * (2 * S.card : ℝ) * ((CG + 1 + δsp) / δsp) +
    3 * (2 * S.card : ℝ) * ((4 * q.β * CG + 1 + 1) / 1) with hC3
  have hCG0 : 0 ≤ CG := by positivity
  have hC3 : 0 ≤ C3 := by positivity
  set Aexp : ℝ := 3 / bexp with hAexp
  have hAexp0 : 0 < Aexp := by positivity
  set ξ : ℝ := min (ζ * ε * cw / 2) (κ' / 4) / Aexp with hξ_def
  have hξ0 : 0 < ξ := by positivity
  have hAξ : Aexp * ξ = min (ζ * ε * cw / 2) (κ' / 4) := by
    rw [hξ_def]; field_simp
  obtain ⟨Cdiv, hCdiv1, hCdiv⟩ := csamp_divisor_bound hξ0
  set K2 : ℝ := (S.card : ℝ) * Ccnt * 64 ^ d * (Cw' * (Ccnt + 1)) * Cdiv * (q.β ^ cw + 2 ^ d)
    with hK2
  have hK20 : 0 ≤ K2 := by
    have : 0 ≤ Ccnt := by positivity
    have : 0 ≤ Cdiv := by linarith
    positivity
  set Cu : ℝ := Cbox + C3 + 3 with hCu
  set cerr : ℝ := min (min (2 * ζ) (ζ * ε * cw / 2)) (min (κ' / 2) (min (ζ * κs / 4) (1 / 2)))
    with hcerr
  have hcerr0 : 0 < cerr := by positivity
  set Y₀ : ℝ := max (max (max Y₀b (Nthr ^ (1 / ζ))) (max (x₀ + 1) JS))
    (max (max L₀ 9) (max ((16 * lc0 * Cξ) ^ (1 / η))
      ((2 ^ d / (lc0 * cξ)) ^ (1 / η)))) with hY₀_def
  have hY₀1 : 1 ≤ Y₀ := le_trans hY₀b (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _)))
  set X₀ : ℝ := (max 16 (2 * Y₀)) ^ (1 / bexp) with hX₀_def
  have hX₀1 : 1 ≤ X₀ := Real.one_le_rpow (le_trans (by norm_num) (le_max_left _ _))
    (by positivity)
  refine ⟨Cu + 24 * K2 + 3, cerr, X₀, by positivity, hcerr0, hX₀1,
    fun X hX b θ Q₀ hQ₀ jstar M Yn hM hYn hMX hYX hMY1 hMY2 => ?_⟩
  -- the scale `X`
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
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
  have hYge : ∀ T : ℝ, T ≤ Y₀ → T ≤ Y := fun T hT => le_trans hT hY₀Y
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
  obtain ⟨hT1, hTN, hDstN, -, -⟩ := hDT _ (hNi _ (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  obtain ⟨hA1H, hW0, hr₀⟩ := hr0 _ (hNi _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hN1, hW1, hWle, -, hQ2, hQN, hNQ, hlogQlo, hlogQ⟩ := hcs _ (hNi _ (le_trans
    (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨hW₀, -, hNHW, -⟩ := hpf _ (hNi _ (le_trans (le_max_left _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨-, -, -, -, -, hHWlt, -⟩ := hsc _ (hNi _ (le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  have hQ1 : 1 ≤ csampQ q.β ε (Y ^ ζ) := by linarith only [hQ2]
  have hQ0 : 0 < csampQ q.β ε (Y ^ ζ) := by linarith only [hQ2]
  have hN0 : 0 < Y ^ ζ := by linarith only [hN1]
  -- the window
  obtain ⟨readP, badP, hvol, hreadP⟩ := hwin' ε (Y ^ ζ) (le_trans (le_max_left _ _) hW₀)
  obtain ⟨readM, badM, hvolM, hreadM⟩ := hmir ε (Y ^ ζ)
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW₀)
  have htail := hW₁ _ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW₀)
  have hCw'0 : 0 ≤ Cw' := by positivity
  have hvolP : volume (⋃ g ∈ badP, ctorCell ⌈csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * csampQ q.β ε (Y ^ ζ) ^ (-cw)) := by
    refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (by linarith only [le_abs_self Cw, abs_nonneg Cm])
      (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith only [min_le_left cw₀ cm]))
      (Real.rpow_nonneg hQ0.le _) hCw'0
  have hH2 : 2 ≤ csampH q.β ε (Y ^ ζ) := by
    obtain ⟨r₀, hr₁, hr₂, -⟩ := id hr₀
    omega
  have hvolM' : ∀ r, csampH q.β ε (Y ^ ζ) + 1 ≤ r →
      volume (⋃ g ∈ badM r, ctorCell ⌈csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
        ENNReal.ofReal (Cw' * csampQ q.β ε (Y ^ ζ) ^ (-cw)) := by
    intro r hr
    refine (hvolM r (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (by linarith only [abs_nonneg Cw, le_abs_self Cm])
      (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith only [min_le_right cw₀ cm]))
      (Real.rpow_nonneg hQ0.le _) hCw'0
  -- the logarithmic window facts
  set δ : ℝ := bexp / 200 with hδ_def
  have hδ0 : 0 ≤ δ := by positivity
  have hlogN : Real.logb q.β (Y ^ ζ) = ζ * Real.logb q.β Y := Real.logb_rpow_eq_mul_logb_of_pos hY0
  have hlogY0 : 0 ≤ Real.logb q.β Y := Real.logb_nonneg hβ hY1
  have hlogYΛ : Real.logb q.β Y ≤ Real.logb q.β Λ := Real.logb_le_logb_of_le hβ hY0 hYΛ
  have hlogΛA : Real.logb q.β Λ ≤ Aexp * Real.logb q.β Y := by
    have h1 := Real.logb_le_logb_of_le hβ hΛ0 hΛA'
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hY0] at h1
  have hHW : (((csampH q.β ε (Y ^ ζ) + 1 + 1) * csampW q.β ε (Y ^ ζ) : ℕ) : ℝ) ≤
      ((s : ℝ) - δ) * Real.logb q.β Λ := by
    have e1 : (((csampH q.β ε (Y ^ ζ) + 1 + 1) * csampW q.β ε (Y ^ ζ) : ℕ) : ℝ) =
        (csampH q.β ε (Y ^ ζ) : ℝ) * csampW q.β ε (Y ^ ζ) + 2 * csampW q.β ε (Y ^ ζ) := by
      push_cast; ring
    rw [e1]
    have h0 : (1 + 3 * ε) * ζ ≤ 2 * ζ := mul_le_mul_of_nonneg_right
      (by linarith only [hε1]) hζ0.le
    have hδ1 : δ ≤ 1 / 800 := by rw [hδ_def]; linarith only [hb4]
    have h1 : ((1 + 3 * ε) * ζ) * Real.logb q.β Y ≤ ((s : ℝ) - δ) * Real.logb q.β Y :=
      mul_le_mul_of_nonneg_right (by linarith only [h0, hζ1, hδ1, hs1]) hlogY0
    have h2 : ((s : ℝ) - δ) * Real.logb q.β Y ≤ ((s : ℝ) - δ) * Real.logb q.β Λ :=
      mul_le_mul_of_nonneg_left hlogYΛ (by linarith only [hs1, hδ1])
    rw [hlogN] at hHWlt hWle
    linarith only [hHWlt, hWle, h1, h2]
  have hUW : ((s : ℝ) - δ) * Real.logb q.β Λ ≤
      ((csampUpperCount q.β Lstar ε (Y ^ ζ) * csampW q.β ε (Y ^ ζ) : ℕ) : ℝ) := by
    have hW0r : (0 : ℝ) < csampW q.β ε (Y ^ ζ) := by exact_mod_cast hW1
    have hU : Lstar * Real.logb (csampQ q.β ε (Y ^ ζ)) (Y ^ ζ) ≤
        (csampUpperCount q.β Lstar ε (Y ^ ζ) : ℝ) := Nat.le_ceil _
    rw [csmp3_logb_Q hP hW1, hlogN] at hU
    have e1 : ((csampUpperCount q.β Lstar ε (Y ^ ζ) * csampW q.β ε (Y ^ ζ) : ℕ) : ℝ) =
        (csampUpperCount q.β Lstar ε (Y ^ ζ) : ℝ) * csampW q.β ε (Y ^ ζ) := by push_cast; ring
    rw [e1]
    have h1 : Lstar * (ζ * Real.logb q.β Y / csampW q.β ε (Y ^ ζ)) * csampW q.β ε (Y ^ ζ) =
        Lstar * ζ * Real.logb q.β Y := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hU hW0r.le
    have hsA : (s : ℝ) * Aexp ≤ Lstar * ζ := by
      rw [hAexp, mul_div_assoc', div_le_iff₀ hb0]; linarith only [hLs]
    have h3 : (s : ℝ) * Aexp * Real.logb q.β Y ≤ Lstar * ζ * Real.logb q.β Y :=
      mul_le_mul_of_nonneg_right hsA hlogY0
    have h4 : (s : ℝ) * Real.logb q.β Λ ≤ s * (Aexp * Real.logb q.β Y) :=
      mul_le_mul_of_nonneg_left hlogΛA (by linarith only [hs1])
    have h5 : δ * Real.logb q.β Λ ≥ 0 := mul_nonneg hδ0 (le_trans hlogY0 hlogYΛ)
    linarith only [h1, h2, h3, h4, h5]
  obtain ⟨Jt, hHJ, hJU, hJt1, hJt2⟩ := csmp4_Jt hβ hΛ0 hW1 (H := csampH q.β ε (Y ^ ζ) + 1)
    hHW hUW
  have hJ' : Jt ≤ csampH q.β ε (Y ^ ζ) + clocUpperCount
      (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε (Y ^ ζ) := by
    show Jt ≤ _ + (csampUpperCount q.β Lstar ε (Y ^ ζ) - _)
    omega
  have hcnt : ((clocUpperCount (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ Ccnt := by
    have h1 : clocUpperCount (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount q.β Lstar ε (Y ^ ζ) := Nat.sub_le _ _
    have h1' : ((clocUpperCount (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ (csampUpperCount q.β Lstar ε (Y ^ ζ) : ℝ) := by
      exact_mod_cast h1
    have hlq0 : 0 ≤ Lstar * Real.logb (csampQ q.β ε (Y ^ ζ)) (Y ^ ζ) :=
      mul_nonneg hLs0.le (le_trans (by positivity) hlogQlo)
    have h2 := Nat.ceil_lt_add_one hlq0
    have h3 : Lstar * Real.logb (csampQ q.β ε (Y ^ ζ)) (Y ^ ζ) ≤ Lstar * (2 / ε) :=
      mul_le_mul_of_nonneg_left hlogQ hLs0.le
    have h4 : (csampUpperCount q.β Lstar ε (Y ^ ζ) : ℝ) =
        (⌈Lstar * Real.logb (csampQ q.β ε (Y ^ ζ)) (Y ^ ζ)⌉₊ : ℝ) := rfl
    linarith only [h1', h2, h3, h4]
  -- the joined bad cells of the positive and mirror readings
  have hCc0 : 0 ≤ Ccnt := le_trans (Nat.cast_nonneg _) hcnt
  have hCw''0 : 0 ≤ Cw' * (Ccnt + 1) := mul_nonneg hCw'0 (by linarith)
  set cellBad := cqlocBadU badP badM (Finset.Icc (csampH q.β ε (Y ^ ζ) + 1) Jt) with hcellBad
  have hvol' : volume (⋃ g ∈ cellBad, ctorCell ⌈csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * (Ccnt + 1) * csampQ q.β ε (Y ^ ζ) ^ (-cw)) := by
    have hV0 : 0 ≤ Cw' * csampQ q.β ε (Y ^ ζ) ^ (-cw) :=
      mul_nonneg hCw'0 (Real.rpow_nonneg hQ0.le _)
    refine (cqloc_vol_union badP badM (Finset.Icc (csampH q.β ε (Y ^ ζ) + 1) Jt) hV0 hvolP
      (fun r hr => hvolM' r (Finset.mem_Icc.mp hr).1)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((Finset.Icc (csampH q.β ε (Y ^ ζ) + 1) Jt).card : ℝ) ≤ Ccnt := by
      rw [Nat.card_Icc]
      have : Jt + 1 - (csampH q.β ε (Y ^ ζ) + 1) ≤ clocUpperCount
          (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε (Y ^ ζ) := by
        omega
      exact le_trans (by exact_mod_cast this) hcnt
    have := mul_le_mul_of_nonneg_left (show ((Finset.Icc (csampH q.β ε (Y ^ ζ) + 1) Jt).card
      : ℝ) + 1 ≤ Ccnt + 1 by linarith) hV0
    calc Cw' * csampQ q.β ε (Y ^ ζ) ^ (-cw) *
          (((Finset.Icc (csampH q.β ε (Y ^ ζ) + 1) Jt).card : ℝ) + 1)
        ≤ Cw' * csampQ q.β ε (Y ^ ζ) ^ (-cw) * (Ccnt + 1) := this
      _ = Cw' * (Ccnt + 1) * csampQ q.β ε (Y ^ ζ) ^ (-cw) := by ring
  -- the grid denominator
  have hQ10 : (1024 : ℝ) ≤ csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 10
    norm_num at this ⊢; linarith only [this]
  have hR16 : 16 ≤ ⌈csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ := by
    have : (16 : ℝ) ≤ ⌈csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ :=
      le_trans (by linarith only [hQ10]) (Nat.le_ceil _)
    exact_mod_cast this
  have hRle : (⌈csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ : ℝ) ≤ 2 * csampQ q.β ε (Y ^ ζ) ^ 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ) by positivity)
    linarith only [this, hQ10]
  -- the used upper windows
  have hβB : ∀ kk : Fin (clocUpperCount (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ
      Lstar 1 2 1 1 hυ hL) ε (Y ^ ζ)), csampH q.β ε (Y ^ ζ) + 1 + (kk : ℕ) ≤ Jt →
      Y ^ ζ * csampQ q.β ε (Y ^ ζ) ^ 2 ≤ q.β ^ (clocUpperB (β := q.β) ε (Y ^ ζ) kk) ∧
        q.β ^ (clocUpperB (β := q.β) ε (Y ^ ζ) kk) ≤ ((M : ℝ) * Y) ^ ((s : ℝ) - δ) := by
    intro kk hkk
    have hB : clocUpperB (β := q.β) ε (Y ^ ζ) kk =
        (csampH q.β ε (Y ^ ζ) + 1 + kk + 1) * csampW q.β ε (Y ^ ζ) := rfl
    constructor
    · have h1 : q.β ^ ((csampH q.β ε (Y ^ ζ) + 2) * csampW q.β ε (Y ^ ζ)) ≤
          q.β ^ (clocUpperB (β := q.β) ε (Y ^ ζ) kk) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      have h2 : q.β ^ ((csampH q.β ε (Y ^ ζ) + 2) * csampW q.β ε (Y ^ ζ)) =
          q.β ^ (csampH q.β ε (Y ^ ζ) * csampW q.β ε (Y ^ ζ)) * csampQ q.β ε (Y ^ ζ) ^ 2 := by
        rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
      have h3 : Y ^ ζ * csampQ q.β ε (Y ^ ζ) ^ 2 ≤
          q.β ^ (csampH q.β ε (Y ^ ζ) * csampW q.β ε (Y ^ ζ)) * csampQ q.β ε (Y ^ ζ) ^ 2 :=
        mul_le_mul_of_nonneg_right hNHW (by positivity)
      linarith only [h1, h2, h3]
    · have h1 : q.β ^ (clocUpperB (β := q.β) ε (Y ^ ζ) kk) ≤
          q.β ^ ((Jt + 1) * csampW q.β ε (Y ^ ζ)) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      exact h1.trans hJt1
  -- the Weyl range on the scale `Λ`
  have hNΛ : ((M : ℝ) * Y) ^ (2 * η) ≤ (Y ^ ζ) ^ (1 / 2 : ℝ) := by
    have h1 : ((M : ℝ) * Y) ^ (2 * η) ≤ (Y ^ Aexp) ^ (2 * η) :=
      Real.rpow_le_rpow hΛ0.le hΛA' (by positivity)
    have h2 : (Y ^ Aexp) ^ (2 * η) = (Y ^ ζ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hY0.le, ← Real.rpow_mul hY0.le, hAexp, hη_def]
      congr 1; field_simp; ring
    linarith only [h1, h2]
  have hlow : ((M : ℝ) * Y) ^ (2 * η) * (Y ^ ζ) ^ (10 * ε * (dimP q.β : ℝ)) ≤
      ((M : ℝ) * Y) ^ δ := by
    have h1 : (Y ^ ζ) ^ (10 * ε * (dimP q.β : ℝ)) ≤ ((M : ℝ) * Y) ^ (10 * ε * d * ζ) := by
      rw [← Real.rpow_mul hY0.le]
      rw [show ζ * (10 * ε * (dimP q.β : ℝ)) = 10 * ε * d * ζ by rw [hd_def]; ring]
      exact Real.rpow_le_rpow hY0.le hYΛ (by positivity)
    have h2 : 2 * η + 10 * ε * d * ζ ≤ δ := by
      have e1 : 2 * η = ζ * bexp / 6 := by rw [hη_def]; ring
      have e2 : ζ * bexp ≤ bexp / 100 := by
        have := mul_le_mul_of_nonneg_right hζ1 hb0.le
        linarith only [this]
      have e3 : 10 * ε * d * ζ ≤ ζ / 4 := by
        have := mul_le_mul_of_nonneg_right hεd hζ0.le
        linarith only [this]
      rw [hδ_def]; linarith only [e1, e2, e3, hζbexp, hb0]
    calc ((M : ℝ) * Y) ^ (2 * η) * (Y ^ ζ) ^ (10 * ε * (dimP q.β : ℝ))
        ≤ ((M : ℝ) * Y) ^ (2 * η) * ((M : ℝ) * Y) ^ (10 * ε * d * ζ) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hΛ0.le _)
      _ = ((M : ℝ) * Y) ^ (2 * η + 10 * ε * d * ζ) := (Real.rpow_add hΛ0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hΛ1 h2
  have hΛη : Y ^ η ≤ ((M : ℝ) * Y) ^ η := Real.rpow_le_rpow hY0.le hYΛ hη0.le
  have hbig1 : 8 * (2 * ((csmp4A P s : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)))) * Cξ ≤
      ((M : ℝ) * Y) ^ η := by
    have h := csmp4_le_rpow_of (mul_nonneg (mul_nonneg (by norm_num) hlc0.le) hCξ.le)
      hη0 hYb1
    have e : 8 * (2 * ((csmp4A P s : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)))) * Cξ = 16 * lc0 * Cξ := by
      rw [hlc0_def]; ring
    rw [e]; exact h.trans hΛη
  have hbig2 : 1 ≤ (csmp4A P s : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)) / 2 ^ dimP q.β * cξ *
      ((M : ℝ) * Y) ^ η := by
    have h := csmp4_le_rpow_of (div_nonneg (by positivity) (mul_pos hlc0 hcξ).le) hη0 hYb2
    have hp : 0 < lc0 / 2 ^ d * cξ := mul_pos (div_pos hlc0 (by positivity)) hcξ
    have e : (csmp4A P s : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)) = lc0 := rfl
    rw [e]
    calc (1 : ℝ) = lc0 / 2 ^ d * cξ * (2 ^ d / (lc0 * cξ)) := by field_simp
      _ ≤ lc0 / 2 ^ d * cξ * ((M : ℝ) * Y) ^ η :=
          mul_le_mul_of_nonneg_left (h.trans hΛη) hp.le
  have hL₀' : L₀ ≤ ((3 * M * Yn : ℕ) : ℝ) := by
    have : Y ≤ ((3 * M * Yn : ℕ) : ℝ) := by
      push_cast
      have h0 : 0 ≤ (M : ℝ) * Y := hΛ0.le
      have : (M : ℝ) * Y ≤ 3 * M * Y := by linarith only [h0]
      linarith only [this, hYΛ]
    linarith only [this, hYL₀]
  -- the bad `w` and the products `m y`
  have hE := csmp4_E_count (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
    (csmp4A P) (csmp4Bp P) hBp has (ccharEnum S) b ((1 : Fld q.β) : ℝ) hc ε (Y ^ ζ) (csmp4_R0 hQ2) hR16
    cellBad (mul_nonneg hCw''0 (Real.rpow_nonneg hQ0.le _)) hvol' hcell hCξ hcξ Jt M Yn
    hβB hΛ1 hN1 hQ1 hQN hε1.le hRle hNΛ hlow hη0 hη1 (show η ≤ (s : ℝ) by linarith only [hη1, hs1])
    hbig1 hbig2
    hL₀'
  have hpairs := csmp4_pairs_GB (fun w => csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card
    jstar υ Lstar 1 2 1 1 hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ)
    (csmp4_R0 hQ2) cellBad Jt w) M Yn hM hYn hξ0 hCdiv
  have e4 : ((4 * M * Yn : ℕ) : ℝ) = 4 * Λ := by rw [hΛ, hYdef]; push_cast; ring
  have e3 : ((3 * M * Yn : ℕ) : ℝ) = 3 * Λ := by rw [hΛ, hYdef]; push_cast; ring
  rw [e4] at hpairs
  rw [e3] at hE
  have hT := csmp4_T2II (d := d) (M := (M : ℝ)) (Y := Y) (Λ := Λ) (Q := csampQ q.β ε (Y ^ ζ))
    (R := (⌈csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ : ℝ))
    (G := ∑ m ∈ Finset.Ico M (2 * M), (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m : ℝ) * y))).card : ℝ))
    (Ecnt := (((Finset.range (3 * M * Yn)).filter (fun n : ℕ =>
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((M * Yn + n : ℕ) : ℝ))).card : ℝ))
    (cnt := ((clocUpperCount (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ)) (Ccnt := Ccnt) (Cw := Cw' * (Ccnt + 1)) (cw := cw) (κ := κ) (ε := ε)
    (ζ := ζ) (nS := (S.card : ℝ)) (bβ := q.β ^ cw) (ξ := ξ) (Cdiv := Cdiv) (A := Aexp)
    hY1 hMr rfl hQ1 hcw.le (Real.rpow_nonneg hβ0.le cw)
    (csmp4_Qneg hY1 rfl hζ0.le hε.le hQ0 hNQ hβ0 hcw.le) (Nat.cast_nonneg _)
    (csmp4_Rpow (Nat.cast_nonneg _) hRle hQ0.le hQN hY0.le rfl) hκ hεκ hξ0.le hΛA
    (by rw [hAξ]; exact min_le_left _ _) (by rw [hAξ]; exact min_le_right _ _)
    (Nat.cast_nonneg _) hcnt (Nat.cast_nonneg _) hCw''0 (by linarith only [hCdiv1])
    hpairs hE
  have hT' : 2 * (2 * (M : ℝ) * (∑ m ∈ Finset.Ico M (2 * M),
      (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m : ℝ) * y))).card : ℝ))) / Y ≤
      12 * (M : ℝ) ^ 2 * K2 * (Y ^ (-(ζ * ε * cw / 2)) + Y ^ (-(κ' / 2))) := by
    refine hT.trans (le_of_eq ?_)
    rw [hK2]; ring
  have hps := csmp4_pair_sum (fun m y => csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card
    jstar υ Lstar 1 2 1 1 hυ hL) (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ)
    (csmp4_R0 hQ2) cellBad Jt ((m : ℝ) * y)) (Finset.Ico M (2 * M)) (Finset.Ico Yn (2 * Yn))
  rw [Nat.card_Ico, show 2 * M - M = M by omega] at hps
  -- the error exponents
  have hYpos : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  have h2ζ : cerr ≤ 2 * ζ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hea : cerr ≤ ζ * ε * cw / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have heb : cerr ≤ κ' / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hζκ : cerr ≤ ζ * κs / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hhalf : cerr ≤ 1 / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hCu0 : 0 ≤ Cu := by linarith only [hCbox, hC3]
  -- the good pairs
  have hMK' : (Y ^ ζ) ^ (K0 ^ 11) ≤ (M : ℝ) := by
    rw [← Real.rpow_mul hY0.le]; exact hMK
  obtain ⟨good, -, hgcard, hgood⟩ := hbox' Y hYb
    (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) rfl rfl rfl rfl
    (fun h => hS1 h) hυ.1.le hdυ (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl) (ccharEnum S) hjjJ (csmp4_ccharEnum_injective S) M (M : ℤ)
    hMK' (by exact_mod_cast hM)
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
  have hζK : ζ * K0 ^ 11 ≤ 1 / 2 := le_trans hζK11 (by linarith only [hb4, hδ_def])
  refine ⟨((Finset.range M ×ˢ Finset.range M) \ good).image (fun n => (M + n.1, M + n.2)), ?_,
    fun m₁ m₂ => Cu * Y ^ (-cerr) + 2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m₁ : ℝ) * y) ∨
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m₂ : ℝ) * y))).card : ℝ) / Y, fun m₁ m₂ => ?_, ?_, ?_⟩
  · -- the bad pairs
    have h1 : (((((Finset.range M ×ˢ Finset.range M) \ good).image
        (fun n => (M + n.1, M + n.2))).card : ℕ) : ℝ) ≤
        ((((Finset.range M ×ˢ Finset.range M) \ good).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_image_le
    refine h1.trans (hgcard.trans ?_)
    exact csmp4_bad_le hY1 hζ0.le hζκ (by linarith only [hK20, hCu0])
  · exact add_nonneg (mul_nonneg hCu0 hYpos)
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hY0.le)
  · refine le_trans (le_of_eq (csmp4_sum_e (Finset.Ico M (2 * M)) (Cu * Y ^ (-cerr)) Y
      (fun m₁ m₂ => (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m₁ : ℝ) * y) ∨
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m₂ : ℝ) * y))).card : ℝ)))) ?_
    rw [Nat.card_Ico, show 2 * M - M = M by omega]
    exact csmp4_esum_le hY1 hCu0 hps hT' hK20 hea heb
  · -- the representation of a good pair
    intro m₁ hm₁ m₂ hm₂ hnot J
    rw [Finset.mem_Ico] at hm₁ hm₂
    have hn : (m₁ - M, m₂ - M) ∈ good := by
      by_contra hng
      apply hnot
      rw [Finset.mem_image]
      refine ⟨(m₁ - M, m₂ - M), Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hng⟩, ?_⟩
      simp only [Prod.mk.injEq]; omega
    have hJY : ∀ y ∈ J.indices, Yn ≤ y ∧ y < 2 * Yn := fun y hy => by
      have h1 := J.lower y hy
      have h2 := J.upper y hy
      have h1' : ((Yn : ℕ) : ℝ) ≤ (y : ℝ) := h1
      have h2' : (y : ℝ) < ((2 * Yn : ℕ) : ℝ) := by push_cast; exact h2
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
    have hgb0 : (0 : ℝ) ≤ 2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m₁ : ℝ) * y) ∨
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m₂ : ℝ) * y))).card : ℝ) / Y :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hY0.le
    have hshort : (J.indices.card : ℝ) ≤ (Y ^ ζ) ^ (K0 ^ 11) + 1 →
        CQuadLocalRep
          (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
          ε (Y ^ ζ) k θ (ccharEnum S) Y
          (fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y) * conj (cnegF (cquadS q.β) P S b θ Q₀ (m₂ * y)))
          J.indices (Cu * Y ^ (-cerr) + 2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m₁ : ℝ) * y) ∨
      csmp4GB (ccharShape q.β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        (csmp4A P) (csmp4Bp P) (ccharEnum S) b ((1 : Fld q.β) : ℝ) ε (Y ^ ζ) (csmp4_R0 hQ2) cellBad Jt
        ((m₂ : ℝ) * y))).card : ℝ) / Y) := fun hcard =>
      cqloc_rep_mono (cqloc_typeII_short P hP1 S k hυ hL jstar b θ Q₀ m₁ m₂ (C := Cu)
        (cerr := cerr) rfl hY1 hQ0 J.indices hcard hζ0.le hζK
        (by linarith only [hCbox, hC3]) hhalf) (le_add_of_nonneg_right hgb0)
    by_cases hne : J.indices.Nonempty
    swap
    · apply hshort
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ (Y ^ ζ) ^ (K0 ^ 11) := Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _
      linarith only [this]
    obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ :=
      csmp4_Jbox J.indices J.orderConnected J.lower J.upper hne
    by_cases hlong : (Y ^ ζ) ^ (K0 ^ 11) ≤ L
    swap
    · apply hshort
      have : (J.indices.card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
      linarith only [this, not_le.mp hlong]
    have hA₀ : Y / 2 ≤ ((Anat : ℤ) : ℝ) := by push_cast; linarith only [hAY, hY0]
    have hDst1 : 1 ≤ csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^ csampM0 q.β ε (Y ^ ζ)) :=
      Nat.mul_pos hBp (Nat.mul_pos (calgL0_pos (1 : Fld q.β)) (pow_pos (calgNβ_pos hβ0.ne') _))
    obtain ⟨bad', -, htr, hYnn, hw, hPLH⟩ := hgood _ hn
      (csmp4PPII P hP1 hlead S jstar υ Lstar hυ hL b (M : ℤ) (by exact_mod_cast hM)
        (m₁ - M, m₂ - M) _ hDst1) rfl rfl rfl (fun i => rfl) rfl (Anat : ℤ) L hA₀ hlong hLY
    have hrep := q.cqloc_typeII_long hcode P hPI hP1 hlead S k hυ hL jstar b θ Q₀ hQ₀
      M m₁ m₂ Yn hM hm₁.1 hm₂.1 hm₁.2 hm₂.2 (N := Y ^ ζ) (ζ := ζ) (δ := δ) rfl hε hY1
      J.indices hJY Anat L hAY hLY hAL hsub hdiff hDst1 bad' htr hYnn hw hPLH readP badP
      hreadP readM badM hreadM hδsp hsp hRmono (by linarith only [hYx₀]) hCR0 hCR hjjJ hYJS
      hT1 hTN hDstN hA1 hA1H hW0 htail hr₀ hQ2 hQN Jt hHJ hJ' hJt2 hΛδ hwmY hζ0.le hζK5 hτ1
      hε1.le
    refine cqloc_rep_mono hrep ?_
    exact csmp4_final_II hY1 rfl hCbox hC3 h2ζ hhalf

end CQuadData

end GelfondSarnak.PisotNumeration
