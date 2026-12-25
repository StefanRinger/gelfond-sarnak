import GelfondSarnak.PisotNumeration.CQLocRepI
import GelfondSarnak.PisotNumeration.CQLocMirRd
import GelfondSarnak.PisotNumeration.CNegSlot

/-!
# Paired quadratic words: the Type I statement

Paper, Proposition `c:quadratic-sampling`, Type I (`σ = −1`), as `csmp4_typeI`: parameters,
thresholds, short intervals (empty data), the mirror readings of the labels `r ≥ 3`
(`CQuadData.cqloc_mir_sets`, from `CQuadData.cqloc_mir_read`), the tail condition of the frozen
deep tail (`cqloc_tail_eventually`) and the assembly of `CQuadData.cqloc_typeI_long`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

/-- The tail condition `⌊β⌋ β^{−W}/(1 − 1/β) ≤ 1/2` of the frozen deep tail holds for large
`W`. -/
theorem cqloc_tail_eventually {β : ℝ} (hβ : 1 < β) :
    ∃ W₁ : ℕ, ∀ W : ℕ, W₁ ≤ W → (⌊β⌋₊ : ℝ) * ((1 / β) ^ W / (1 - 1 / β)) ≤ 1 / 2 := by
  have hβ0 : 0 < β := by linarith
  have hr0 : 0 < 1 / β := by positivity
  have hr1 : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ
  have hd : 0 < 1 - 1 / β := by linarith
  have hF : (0 : ℝ) ≤ ⌊β⌋₊ := Nat.cast_nonneg _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - 1 / β) / (2 * ((⌊β⌋₊ : ℝ) + 1))
    by positivity) hr1
  refine ⟨n, fun W hW => ?_⟩
  have h1 : (1 / β) ^ W ≤ (1 / β) ^ n := pow_le_pow_of_le_one hr0.le hr1.le hW
  have h2 : (1 / β) ^ W / (1 - 1 / β) ≤ 1 / (2 * ((⌊β⌋₊ : ℝ) + 1)) := by
    rw [div_le_iff₀ hd]
    have : (1 - 1 / β) / (2 * ((⌊β⌋₊ : ℝ) + 1)) = 1 / (2 * ((⌊β⌋₊ : ℝ) + 1)) * (1 - 1 / β) := by
      ring
    linarith
  have h3 : (0 : ℝ) ≤ (1 / β) ^ W / (1 - 1 / β) := by positivity
  calc (⌊β⌋₊ : ℝ) * ((1 / β) ^ W / (1 - 1 / β))
      ≤ ((⌊β⌋₊ : ℝ) + 1) * (1 / (2 * ((⌊β⌋₊ : ℝ) + 1))) :=
        mul_le_mul (by linarith) h2 h3 (by positivity)
    _ = 1 / 2 := by field_simp

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The empty paired representation: error `#J / Y`. -/
theorem cqloc_rep_empty {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ}
    (hplh : PisotLocalHypotheses (1 : Fld β) sh ε N (csmp4Empty sh)) (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) : CQuadLocalRep sh ε N k θ en Y G J (J.card / Y) := by
  refine ⟨csmp4Empty sh, hplh, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι,
    fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, ?_⟩
  have h0 : ∀ (F : Fin (csmp4Empty sh).count → ℂ), ∑ ι, F ι = 0 := fun F =>
    Finset.sum_eq_zero fun ι _ => Fin.elim0 ι
  rw [h0, sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc Y⁻¹ * ‖∑ y ∈ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hG y))
          (by positivity)
    _ = J.card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp

/-- Paper: c:quadratic-sampling, Type I: short intervals (empty data measure). -/
theorem cqloc_typeI_short (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
    (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) (jstar : Fin S.card) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (m₁ : ℕ) {ε Y N C cerr : ℝ} (hN : N = Y ^ csmp3Zeta1 β P.natDegree)
    (hY1 : 1 ≤ Y) (hQ : 0 < csampQ β ε N) (Jf : Finset ℕ)
    (hcard : (Jf.card : ℝ) ≤ N ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) + 1)
    (hζ0 : 0 ≤ csmp3Zeta1 β P.natDegree)
    (hζK : csmp3Zeta1 β P.natDegree * (csmp3K0 β P.natDegree : ℝ) ^ 11 ≤ 1 / 2)
    (hC : 2 ≤ C) (hcerr : cerr ≤ 1 / 2) :
    CQuadLocalRep (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε N k θ (ccharEnum S) Y (fun y => cnegF (cquadS β) P S b θ Q₀ (m₁ * y)) Jf
      (C * Y ^ (-cerr)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hG : ∀ n, ‖(fun y => cnegF (cquadS β) P S b θ Q₀ (m₁ * y)) n‖ ≤ 1 := fun n =>
    le_of_eq (by simp only [cnegF, eR_eq_e, norm_e])
  have hplh := csmp4_plh_empty (1 : Fld β)
    (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N
    (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 1 by norm_num) hQ
  have h0 : CQuadLocalRep
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N k θ
      (ccharEnum S) Y (fun y => cnegF (cquadS β) P S b θ Q₀ (m₁ * y)) Jf (Jf.card / Y) :=
    cqloc_rep_empty hplh hY0 hG
  refine cqloc_rep_mono h0 ?_
  have h1 := csmp4_short hY1 hN hζ0 (by positivity) hcard hζK
  have h2 : (2 : ℝ) * Y ^ (-cerr) ≤ C * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hY0.le _)
  have h3 : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 hcerr
  linarith only [h1, h2, h3]

namespace CQuadData

variable (q : CQuadData)

/-- The mirror readings of all labels `r ≥ 3` at once: for `m = rW − 1 ≥ 2W` the reading of
`CQuadData.cqloc_mir_read`, with bad cells of volume `≤ C Q^{−c}`. -/
theorem cqloc_mir_sets (h : q.σ = -1) (hwin : CTorWindowStatement q.β)
    (hcode : CTorCodeStatement q.β) :
    ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW q.β ε N →
      ∃ (readM : ℕ → (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
        (badM : ℕ → Set (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊)),
        (∀ r, 3 ≤ r → volume (⋃ g ∈ badM r, ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g) ≤
          ENNReal.ofReal (C * csampQ q.β ε N ^ (-c))) ∧
        ∀ r g, g ∉ badM r → ∀ v : ℕ,
          ctorProj (physPoint q.β (-((v : ℝ) / q.β ^ ((r + 1) * csampW q.β ε N)))) ∈
            ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g →
          readM r g = cqlocMirWord q.β v r (csampW q.β ε N) := by
  obtain ⟨c, C, hc, W₀, hmr⟩ := q.cqloc_mir_read h hwin hcode
  refine ⟨c, C, hc, max W₀ 1, fun ε N hW => ?_⟩
  set W := csampW q.β ε N with hW_def
  have hW1 : 1 ≤ W := le_trans (le_max_right _ _) hW
  have hQ : csampQ q.β ε N = q.β ^ W := rfl
  have hQ1 : 1 ≤ csampQ q.β ε N := by rw [hQ]; exact one_le_pow₀ q.one_lt.le
  have hR : 0 < ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ := by
    have : (0 : ℝ) < csampQ q.β ε N ^ (10 : ℕ) := by positivity
    exact Nat.ceil_pos.mpr this
  have hRQ : ((q.β : ℝ) ^ W) ^ (10 : ℕ) ≤ (⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ : ℝ) := by
    rw [← hQ]; exact Nat.le_ceil _
  have hall : ∀ r : ℕ, ∃ (read : (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
      (bad : Set (Fin (dimP q.β) → Fin ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊)),
      (3 ≤ r → volume (⋃ g ∈ bad, ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g) ≤
          ENNReal.ofReal (C * csampQ q.β ε N ^ (-c))) ∧
        ∀ g ∉ bad, ∀ v : ℕ,
          ctorProj (physPoint q.β (-((v : ℝ) / q.β ^ ((r + 1) * W)))) ∈
            ctorCell ⌈csampQ q.β ε N ^ (10 : ℕ)⌉₊ g →
          read g = cqlocMirWord q.β v r W := by
    intro r
    by_cases hr : 2 * W ≤ r * W - 1
    · obtain ⟨read, bad, hvol, hread⟩ := hmr W (le_trans (le_max_left _ _) hW) _ hR hRQ
        (r * W - 1) hr
      refine ⟨read, bad, fun _ => hvol.trans (le_of_eq (by rw [hQ])), fun g hg v hv => ?_⟩
      have hrW : r * W - 1 + W + 1 = (r + 1) * W := by
        have : 1 ≤ r * W := by omega
        rw [add_mul, one_mul]; omega
      rw [← hrW] at hv
      exact hread g hg v hv
    · refine ⟨fun _ => [], Set.univ, fun h3 => ?_, fun g hg => absurd (Set.mem_univ g) hg⟩
      exfalso; apply hr
      have : 3 * W ≤ r * W := Nat.mul_le_mul_right _ h3
      omega
  choose readM badM hvolM hreadM using hall
  exact ⟨readM, badM, hvolM, hreadM⟩

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:quadratic-sampling, Type I boxes (`σ = −1`). -/
theorem cqloc_typeI (h : q.σ = -1) (hcode : CTorCodeStatement q.β)
    (hwin : CTorWindowStatement q.β) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ)
    {bexp υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu q.β < Lstar)
    (hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4)
    (hbζ : 4000 * (P.natDegree : ℝ) * bexp ≤ csmp3Zeta1 q.β P.natDegree)
    (hdυ : (dimP q.β : ℝ) * υ ≤ 1 / 100)
    (hLs : 2 * (P.natDegree : ℝ) ≤ Lstar * csmp3Zeta1 q.β P.natDegree) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      CQuadLocalRep (ccharShape q.β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
          hυ hL)
        ε ((X / m₁) ^ csmp3Zeta1 q.β P.natDegree) k θ (ccharEnum S) (X / m₁)
        (fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y)) J.indices (Cerr * (X / m₁) ^ (-cerr)) := by
  have hP := q.isPisot
  have hd : 2 ≤ dimP q.β := by rw [q.dimP_eq_two]
  have hβ : 1 < q.β := q.one_lt
  have hβ0 : 0 < q.β := by linarith
  have hc : (0 : ℝ) < ((1 : Fld q.β) : ℝ) := by simp
  have hc0 : (1 : Fld q.β) ≠ 0 := one_ne_zero
  have hA1 := cneg_A1_pos hP hd
  obtain ⟨hζ0, hζK5, hζK11, hK2⟩ := csmp4_K0_facts hP hd P.natDegree
  have hτ0 := csmp3Tau_pos P.natDegree
  have hτ1 := csmp3Tau_le hP1
  set s := P.natDegree with hs_def
  set ζ := csmp3Zeta1 q.β s with hζ_def
  set τ := csmp3Tau s with hτ_def
  set K0 : ℝ := (csmp3K0 q.β s : ℝ) with hK0_def
  set d := dimP q.β with hd_def
  have hζτ : ζ ≤ τ := le_trans (le_mul_of_one_le_right hζ0.le (by linarith)) hζK5
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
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
  have hη0 : 0 < ζ / 4 := by positivity
  have hη1 : ζ / 4 ≤ 1 := by linarith
  obtain ⟨κ, L₀, cξ, Cξ, hκ, hcξ, hCξ, hcell⟩ := csmp4_cell_count (β := q.β) hP1 hη0 hη1
  obtain ⟨ε₀, hε₀, hbox⟩ := csmp4_typeI_box hP hd (1 : Fld q.β) hc0 hP1 (csmp4Bp P) hBp (Ca := Ca) hJS1
  set κ' := min κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA10 : (0 : ℝ) ≤ csampA1 q.β := Nat.cast_nonneg _
  refine ⟨min (min ε₀ (1 / 100)) (min (1 / (10 * ((csampA1 q.β : ℝ) + 1)))
      (min (1 / (2 * ((csampF2 q.β : ℝ) + 1))) (min (κ' / (20 * ((d : ℝ) + 1)))
        (1 / (1000 * ((d : ℝ) + 1)))))), by positivity, fun ε hε hεε₁ => ?_⟩
  simp only [lt_min_iff] at hεε₁
  obtain ⟨⟨hεε₀, hε1⟩, hεA', hεF', hεκ', hεd'⟩ := hεε₁
  have hεA : ε * (10 * ((csampA1 q.β : ℝ) + 1)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεA'; linarith
  have hεF : ε * csampF2 q.β ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεF'
    linarith
  have hζ1 : ζ ≤ 1 := by linarith
  have hεκ : 10 * ε * d * ζ ≤ κ' / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεκ'
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) hζ1
    linarith
  have hεd : 10 * ε * d * ζ ≤ ζ / 100 := by
    rw [lt_div_iff₀ (by positivity)] at hεd'
    have h2 : ε * (1000 * ((d : ℝ) + 1)) * ζ ≤ 1 * ζ :=
      mul_le_mul_of_nonneg_right hεd'.le hζ0.le
    linarith [mul_nonneg hε.le hζ0.le]
  -- scale facts
  obtain ⟨Cbox, Y₀b, hCbox, hY₀b, hbox'⟩ := hbox ε hε hεε₀.le ζ hζ0 le_rfl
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
    have : 0 < Lstar * ζ := by linarith
    exact pos_of_mul_pos_left this hζ0.le
  set Cw' := |Cw| + |Cm| with hCw'
  set Ccnt : ℝ := Lstar * (2 / ε) + 1 with hCcnt
  set C2 : ℝ := 2 * (S.card : ℝ) * Ccnt * 64 ^ d * (Cw' * (Ccnt + 1)) *
    (2 * q.β ^ cw + 2 ^ (d + 1)) with hC2
  set CG : ℝ := 2 * CR * 5 ^ s with hCG
  set C3 : ℝ := 3 * (S.card : ℝ) * ((CG + 1 + δsp) / δsp) +
    3 * (S.card : ℝ) * ((4 * q.β * CG + 1 + 1) / 1) with hC3
  have hC2 : 0 ≤ C2 := by positivity
  have hCG0 : 0 ≤ CG := by positivity
  have hC3 : 0 ≤ C3 := by positivity
  set cerr : ℝ := min (min (2 * ζ) (ζ * ε * cw)) (min (κ' / 2) (1 / 2)) with hcerr
  have hcerr0 : 0 < cerr := by positivity
  set Y₀ : ℝ := max (max (max Y₀b (Nthr ^ (1 / ζ))) (max (x₀ + 1) JS))
    (max (max L₀ 9) (max ((16 * lc0 * Cξ) ^ (1 / (ζ / 4)))
      ((2 ^ d / (lc0 * cξ)) ^ (1 / (ζ / 4))))) with hY₀_def
  have hY₀1 : 1 ≤ Y₀ := le_trans hY₀b (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨Cbox + 2 * C2 + C3 + 3, cerr, Y₀ ^ 2, by positivity, hcerr0, one_le_pow₀ hY₀1,
    fun X hX b θ Q₀ hQ₀ jstar m₁ hm₁ hm₁X J => ?_⟩
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hY₀1) hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  have hlogX : 0 ≤ Real.logb q.β X := Real.logb_nonneg hβ hX1
  suffices key : ∀ Y : ℝ, Y = X / m₁ → ∀ Jf : Finset ℕ, Set.OrdConnected (Jf : Set ℕ) →
      (∀ n ∈ Jf, Y ≤ n) → (∀ n ∈ Jf, (n : ℝ) < 2 * Y) →
      CQuadLocalRep (ccharShape q.β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        ε (Y ^ ζ) k θ (ccharEnum S) Y (fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y)) Jf
        ((Cbox + 2 * C2 + C3 + 3) * Y ^ (-cerr)) by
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
  have hYge : ∀ T : ℝ, T ≤ Y₀ → T ≤ Y := fun T hT => le_trans hT hY₀Y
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
  obtain ⟨hT1, hTN, hDstN, -, -⟩ := hDT _ (hNi _ (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  obtain ⟨hA1H, hW0, hr₀⟩ := hr0 _ (hNi _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hN1, hW1, hWle, -, hQ2, hQN, hNQ, hlogQlo, hlogQ⟩ := hcs _ (hNi _ (le_trans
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
  have hG : ∀ n, ‖(fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y)) n‖ ≤ 1 := fun n =>
    le_of_eq (by simp only [cnegF, eR_eq_e, norm_e])
  -- short intervals
  have hshort : (Jf.card : ℝ) ≤ (Y ^ ζ) ^ (K0 ^ 11) + 1 →
      CQuadLocalRep (ccharShape q.β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        ε (Y ^ ζ) k θ (ccharEnum S) Y (fun y => cnegF (cquadS q.β) P S b θ Q₀ (m₁ * y)) Jf
        ((Cbox + 2 * C2 + C3 + 3) * Y ^ (-cerr)) := fun hcard =>
    cqloc_typeI_short P hP1 S k hυ hL jstar b θ Q₀ m₁ rfl hY1 (by linarith only [hQ2]) Jf
      hcard hζ0.le (by linarith only [hζK11, hτ1]) (by linarith only [hCbox, hC2, hC3])
      hcerr_half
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
  have hDst1 : 1 ≤ csmp4Bp P * (calgL0 (1 : Fld q.β) * calgNβ q.β ^ csampM0 q.β ε (Y ^ ζ)) :=
    Nat.mul_pos hBp (Nat.mul_pos (calgL0_pos (1 : Fld q.β)) (pow_pos (calgNβ_pos hβ0.ne') _))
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
  obtain ⟨bad, -, htr, hYnn, hw, hPLH⟩ := hbox' Y hYb
    (ccharShape q.β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) rfl rfl
    (fun h => hS1 h) hdυ (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl)
    (csmp4PPI P hP1 hlead S jstar υ Lstar hυ hL b m₁ hm₁ _ hDst1) rfl rfl
    (fun l hl => hCa l hl) hjjJ (csmp4_ccharEnum_injective S) (csmp4_hint hPI) has
    (fun i => by show (1 : ℤ) ≤ m₁; exact_mod_cast hm₁)
    (fun i => by
      show |((m₁ : ℤ) : ℝ)| ^ s ≤ _
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hms)
    (Anat : ℤ) L hA₀ hlong hLY
  obtain ⟨readP, badP, hvol, hreadP⟩ := hwin' ε (Y ^ ζ) (le_trans (le_max_left _ _) hW₀)
  obtain ⟨readM, badM, hvolM, hreadM⟩ := hmir ε (Y ^ ζ)
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW₀)
  have htail := hW₁ _ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW₀)
  have hQ1' : 1 ≤ csampQ q.β ε (Y ^ ζ) := by linarith only [hQ2]
  have hCw'0 : 0 ≤ Cw' := by positivity
  have hvolP : volume (⋃ g ∈ badP, ctorCell ⌈csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * csampQ q.β ε (Y ^ ζ) ^ (-cw)) := by
    refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (by linarith only [le_abs_self Cw, abs_nonneg Cm])
      (Real.rpow_le_rpow_of_exponent_le hQ1' (by linarith only [min_le_left cw₀ cm]))
      (Real.rpow_nonneg (by linarith only [hQ2]) _) hCw'0
  have hH2 : 2 ≤ csampH q.β ε (Y ^ ζ) := by
    obtain ⟨r₀, hr₁, hr₂, -⟩ := id hr₀
    omega
  have hvolM' : ∀ r, csampH q.β ε (Y ^ ζ) + 1 ≤ r →
      volume (⋃ g ∈ badM r, ctorCell ⌈csampQ q.β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
        ENNReal.ofReal (Cw' * csampQ q.β ε (Y ^ ζ) ^ (-cw)) := by
    intro r hr
    refine (hvolM r (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (by linarith only [abs_nonneg Cw, le_abs_self Cm])
      (Real.rpow_le_rpow_of_exponent_le hQ1' (by linarith only [min_le_right cw₀ cm]))
      (Real.rpow_nonneg (by linarith only [hQ2]) _) hCw'0
  -- the logarithmic window facts
  have hlogN : Real.logb q.β (Y ^ ζ) = ζ * Real.logb q.β Y := Real.logb_rpow_eq_mul_logb_of_pos hY0
  have hlogY0 : 0 ≤ Real.logb q.β Y := Real.logb_nonneg hβ hY1
  have hlogYX : Real.logb q.β Y ≤ Real.logb q.β X := Real.logb_le_logb_of_le hβ hY0 hYX
  have hlogX2 : Real.logb q.β X ≤ 2 * Real.logb q.β Y := by
    have h1 := Real.logb_le_logb_of_le hβ hX0 hXY2
    rw [Real.logb_pow] at h1; push_cast at h1; exact h1
  have hHW : (((csampH q.β ε (Y ^ ζ) + 1 + 1) * csampW q.β ε (Y ^ ζ) : ℕ) : ℝ) ≤
      ((s : ℝ) - 1 / 100) * Real.logb q.β X := by
    have e1 : (((csampH q.β ε (Y ^ ζ) + 1 + 1) * csampW q.β ε (Y ^ ζ) : ℕ) : ℝ) =
        (csampH q.β ε (Y ^ ζ) : ℝ) * csampW q.β ε (Y ^ ζ) + 2 * csampW q.β ε (Y ^ ζ) := by
      push_cast; ring
    rw [e1]
    have h0 : (1 + 3 * ε) * ζ ≤ 2 * ζ := mul_le_mul_of_nonneg_right
      (by linarith only [hε1]) hζ0.le
    have h1 : ((1 + 3 * ε) * ζ) * Real.logb q.β Y ≤ ((s : ℝ) - 1 / 100) * Real.logb q.β Y :=
      mul_le_mul_of_nonneg_right (by linarith only [h0, hζτ, hτ1, hs1]) hlogY0
    have h2 : ((s : ℝ) - 1 / 100) * Real.logb q.β Y ≤ ((s : ℝ) - 1 / 100) * Real.logb q.β X :=
      mul_le_mul_of_nonneg_left hlogYX (by linarith only [hs1])
    rw [hlogN] at hHWlt hWle
    linarith only [hHWlt, hWle, h1, h2]
  have hUW : ((s : ℝ) - 1 / 100) * Real.logb q.β X ≤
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
    have h3 : 2 * (s : ℝ) * Real.logb q.β Y ≤ Lstar * ζ * Real.logb q.β Y :=
      mul_le_mul_of_nonneg_right hLs hlogY0
    have h4 : (s : ℝ) * Real.logb q.β X ≤ s * (2 * Real.logb q.β Y) :=
      mul_le_mul_of_nonneg_left hlogX2 (by linarith only [hs1])
    linarith only [h1, h2, h3, h4, hlogX]
  have hcnt : ((clocUpperCount (ccharShape q.β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ Lstar * (2 / ε) + 1 := by
    have h1 : clocUpperCount (ccharShape q.β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount q.β Lstar ε (Y ^ ζ) := Nat.sub_le _ _
    have h1' : ((clocUpperCount (ccharShape q.β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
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
  have hbig1 : 8 * (2 * ((csmp4A P s : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)))) * Cξ ≤ Y ^ (ζ / 4) := by
    have h := csmp4_le_rpow_of (mul_nonneg (mul_nonneg (by norm_num) hlc0.le) hCξ.le)
      (by positivity) hYb1
    have e : 8 * (2 * ((csmp4A P s : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)))) * Cξ = 16 * lc0 * Cξ := by
      rw [hlc0_def]; ring
    rw [e]; exact h
  have hbig2 : 1 ≤ (csmp4A P s : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)) / 2 ^ d * cξ * Y ^ (ζ / 4) := by
    have h := csmp4_le_rpow_of (div_nonneg (by positivity) (mul_pos hlc0 hcξ).le)
      (by positivity) hYb2
    have hp : 0 < lc0 / 2 ^ d * cξ := mul_pos (div_pos hlc0 (by positivity)) hcξ
    have e : (csmp4A P s : ℝ) / (csmp4Bp P * ((1 : Fld q.β) : ℝ)) = lc0 := rfl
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
  have hrep := q.cqloc_typeI_long hcode P hPI hP1 hlead S k hυ hL jstar b θ Q₀ hQ₀ m₁ hm₁
    (X := X) (Y := Y) (N := Y ^ ζ) rfl hε hε1.le hXY hY1 hXY2 Jf Anat L hAY hLY hAL hsub hdiff
    hDst1 bad htr hYnn hw hPLH hCw'0 hcw readP badP hvolP hreadP readM badM hvolM' hreadM
    hκ hcξ hCξ hcell hδsp hsp hRmono (by linarith only [hYx₀]) hCR0 hCR hjjJ hYJS hT1 hTN
    hDstN hA1 hA1H htail hW0 hr₀ hQ2 hQN hNQ hNHW hHW hUW hcnt hYL₀ hbig1 hbig2 hwmY hζ0
    (by linarith only [hζτ, hτ1]) hζK5 hτ1 hεd hεκ hms
  refine cqloc_rep_mono hrep ?_
  exact csmp4_final_I hY1 rfl hCbox hC2 hC3 (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_left _ _) (min_le_right _ _))
    (le_trans (min_le_right _ _) (min_le_left _ _)) hcerr_half


end CQuadData

end GelfondSarnak.PisotNumeration
