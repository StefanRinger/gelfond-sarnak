import GelfondSarnak.LocalLaws.BlockCubePhase
import GelfondSarnak.PisotNumeration.COstKGood

/-!
# Block cube: forcing the forward domain

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`: force the moved input `u₂`
to read the pattern `e₀` and the difference `u₀` to read the single digit `1` at depth `L` on the
block of the centre; then the reference vertices read `e₀` and `e₁` (the sum `e₀ + φ^{-L}` has the
expansion `e₁`), and every external vertex of a regular offset shares the window word of
`c_s + α M`, `M = B_{κ+1}(e₀)`. This is the analogue of `COst.costk_force_fw` (copied and adapted
from `PisotNumeration/COstKForce.lean` to general patterns).

* `bc_concat`: the digits of `P + value W` for `P < q_lo` and `W` supported above `lo`;
* `bc_force_fw`: forcing and regular external offsets give the forward domain.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

variable {R : ℕ}

local notation "qF" => COst.q fibOneA

lemma bc_hb : COst.Bounded fibOneA 1 := fibOneA_bounded

/-- The concatenation of a small prefix value and a word supported above it. -/
lemma bc_concat {P lo N : ℕ} {Wd : ℕ → ℕ} (hP : P < qF lo) (hW : COst.Admissible fibOneA Wd)
    (hW0 : ∀ j, j < lo + 1 → Wd j = 0) (hWN : ∀ j, N ≤ j → Wd j = 0) (hlo : lo + 1 ≤ N) :
    (∀ j, COst.digit fibOneA j (P + COst.value fibOneA Wd N) =
      if j < lo + 1 then COst.digit fibOneA j P else Wd j) ∧
    P + COst.value fibOneA Wd N < qF N := by
  set d : ℕ → ℕ := fun j => if j < lo + 1 then COst.digit fibOneA j P else Wd j with hd
  have hda : COst.Admissible fibOneA d :=
    COst.costk_splice_adm (COst.cost_digit_adm bc_hb P) hW (by omega) fun _ => by
      simp only [Nat.add_sub_cancel]; exact COst.cost_digit_ge bc_hb hP le_rfl
  have hs : COst.SupportedBelow d N := fun j hj => by
    simp only [hd]; rw [ite_eq_right (by omega)]; exact hWN j hj
  have hP1 : P < qF (lo + 1) := lt_of_lt_of_le hP (COst.cost_q_mono bc_hb (by omega))
  have hv : COst.value fibOneA d N = P + COst.value fibOneA Wd N := by
    unfold COst.value
    rw [← sum_range_add_sum_Ico _ hlo, ← sum_range_add_sum_Ico (fun j => Wd j * qF j) hlo]
    have h1 : ∑ j ∈ range (lo + 1), d j * qF j = P := by
      have := COst.cost_value_digit bc_hb hP1
      unfold COst.value at this
      rw [← this]
      exact sum_congr rfl fun j hj => by
        simp only [hd]; rw [ite_eq_left (mem_range.mp hj)]
    have h2 : ∑ j ∈ range (lo + 1), Wd j * qF j = 0 :=
      sum_eq_zero fun j hj => by rw [hW0 j (mem_range.mp hj), zero_mul]
    have h3 : ∑ j ∈ Ico (lo + 1) N, d j * qF j = ∑ j ∈ Ico (lo + 1) N, Wd j * qF j :=
      sum_congr rfl fun j hj => by
        simp only [hd]; rw [ite_eq_right (by simp at hj; omega)]
    rw [h1, h2, h3, zero_add]
  have hu := COst.cost_digit_unique bc_hb hda hs
  rw [hv] at hu
  exact ⟨fun j => congrFun hu j, hv ▸ COst.cost_value_lt bc_hb hda N⟩

/-- The value of a placed pattern. -/
lemma bc_pat_value {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) (i : Fin 4) {N : ℕ}
    (hN : κ + p.E₁ ≤ N) : COst.value fibOneA (bcPat κ (p.e i)) N = fibcBk (κ + 1) (p.e i) := by
  have hκ := hp.hκ
  rw [← bc_pat_sum hp i]
  unfold COst.value
  refine (sum_subset (fun j hj => by simp at hj ⊢; omega) fun j _ hj => ?_).symm
  rw [bc_supp_zero hp i j (by simp at hj; have := hp.hEE; omega), zero_mul]

lemma bc_pat_blk {m : ℕ} {p : BcPar} {κ B : ℕ} (hp : BcOK m p κ) (i : Fin 4) (hB : p.E + 1 ≤ B)
    (hκB : B + 1 ≤ κ) : COst.CostkBlkWord fibOneA (κ - B) (κ + B) (bcPat κ (p.e i)) :=
  ⟨by omega, by omega, bc_pat_adm hp i, fun j hj => bc_supp_zero hp i j (by omega),
    bc_supp_zero hp i _ (by omega)⟩

lemma bc_single_blk {κ B L : ℕ} (hLB : L + 1 ≤ B) (hκB : B + 1 ≤ κ) :
    COst.CostkBlkWord fibOneA (κ - B) (κ + B) (COst.costkSingle (κ - L) 1) := by
  refine ⟨by omega, by omega, COst.costk_single_adm bc_hb (by omega) (by simp [fibOneA]),
    fun j hj => ?_, ?_⟩
  · unfold COst.costkSingle; rw [ite_eq_right (by omega)]
  · unfold COst.costkSingle; rw [ite_eq_right (by omega)]

/-- The regularity parameters of the external offsets: room `q_{κ-L} + 2 q_{κ-B}`, margin
`2 / q_{κ+B}`. -/
def bcS (p : BcPar) (κ B : ℕ) : ℕ := qF (κ - p.L) + 2 * qF (κ - B)

def bcδ (κ B : ℕ) : ℝ := 2 / qF (κ + B)

/-- The model point `M = B_{κ+1}(e₀)`. -/
def bcM (p : BcPar) (κ : ℕ) : ℕ := fibcBk (κ + 1) (p.e 0)

/-- Paper: cllt:blockcube. Forcing the inputs on the block and regular external offsets give
the forward domain at the centre `κ`. -/
theorem bc_force_fw {m : ℕ} {p : BcPar} {κ B : ℕ} (hp : BcOK m p κ) (hB : p.E₁ + 8 ≤ B)
    (hκB : B + 1 ≤ κ) {c : Fin (R + 1) → ℝ} (hc0 : c 0 = 0) {u : Fin 3 → ℝ}
    (hy : COst.costkBlk fibOneA (κ - B) (κ + B) (bcPat κ (p.e 0)) (u 2))
    (hz : COst.costkBlk fibOneA (κ - B) (κ + B) (COst.costkSingle (κ - p.L) 1) (u 0))
    (hreg : ∀ s : Fin (R + 1), s ≠ 0 →
      COst.costkReg fibOneA κ p.U (bcS p κ B) (bcδ κ B) (c s + COst.alpha fibOneA * bcM p κ) ∧
      COst.costkReg fibOneA κ p.U' (bcS p κ B) (bcδ κ B) (c s + COst.alpha fibOneA * bcM p κ)) :
    bcFw p κ (bcD c u) := by
  have hκ := hp.hκ; have hE := hp.hE; have hU := hp.hU; have hU' := hp.hU'; have hEE := hp.hEE
  have hL := hp.hL
  obtain ⟨hYv, hΛ⟩ := COst.costk_forced_value bc_hb (bc_pat_blk hp 0 (by omega) hκB) hy
  obtain ⟨hZv, hLz⟩ := COst.costk_forced_value bc_hb (bc_single_blk (L := p.L) (by omega) hκB) hz
  rw [bc_pat_value hp 0 (by omega)] at hYv
  rw [COst.costk_single_value (by omega)] at hZv
  set Y := COst.cellIndex fibOneA (κ + B) (u 2)
  set Z := COst.cellIndex fibOneA (κ + B) (u 0)
  set Λ := COst.prefixVal fibOneA (κ - B) Y
  set Lz := COst.prefixVal fibOneA (κ - B) Z
  obtain ⟨ny, εy, hεy, hyd⟩ := COst.costk_decomp bc_hb (κ + B) (u 2)
  obtain ⟨nz, εz, hεz, hzd⟩ := COst.costk_decomp bc_hb (κ + B) (u 0)
  have hq2 : 2 * qF (κ - B) ≤ qF (κ - B + 2) := by
    have := COst.cost_q_two_pow bc_hb (κ - B) 1; simpa using this
  have hqpos := COst.cost_q_pos_real bc_hb (κ + B)
  have hv0 : ∀ s, bcVert c u s false = u 2 + c s := fun s => by simp [bcVert]
  have hv1 : ∀ s, bcVert c u s true = u 2 + u 0 + c s := fun s => by simp [bcVert]
  have hε1 : |εy + εz| ≤ 2 / qF (κ + B) := by
    refine (abs_add_le _ _).trans ?_
    rw [show (2 : ℝ) / qF (κ + B) = 1 / qF (κ + B) + 1 / qF (κ + B) by ring]
    exact add_le_add hεy hεz
  refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun s hs => ?_⟩
  · -- the reference vertex `u₂`
    simp only [bcD]; rw [hv0, hc0, add_zero]; exact hy j (by omega) (by omega)
  · -- the reference vertex `u₂ + u₀`
    have hP : Λ + Lz < qF (κ - B + 2) := by omega
    obtain ⟨hdig, hVlt⟩ := bc_concat (N := κ + p.E₁) hP (bc_pat_adm hp 1)
      (fun j hj => bc_supp_zero hp 1 j (by omega)) (fun j hj => bc_supp_zero hp 1 j (by omega))
      (by omega)
    rw [bc_pat_value hp 1 le_rfl, hp.sum1] at hdig hVlt
    set V := Λ + Lz + (fibcBk (κ + 1) (p.e 0) + Nat.fib (κ + 1 - p.L))
    have hqL : qF (κ - p.L) = Nat.fib (κ + 1 - p.L) := by
      rw [fib_q]; congr 1; omega
    have hYZ : Y + Z = V := by simp only [V]; omega
    have hV3 : V < qF (κ + p.E₁ + 1) :=
      lt_of_lt_of_le hVlt (COst.cost_q_mono bc_hb (by omega))
    have hcf : COst.cflag fibOneA (κ + p.E₁ + 1) V = 0 := by
      unfold COst.cflag
      rw [ite_eq_right (by omega), ite_eq_left (by
        rw [show κ + p.E₁ + 1 - 1 = κ + p.E₁ by omega, hdig, ite_eq_right (by omega)]
        exact bc_supp_zero hp 1 _ (by omega))]
    have hcell : COst.cellIndex fibOneA (κ + p.E₁ + 1) (u 2 + u 0) = V := by
      refine COst.cost_cellIndex_eq bc_hb hV3 ⟨ny + nz, ?_⟩
      rw [hcf]
      refine COst.costk_mem_J0 bc_hb _ ?_
      have e : u 2 + u 0 - COst.alpha fibOneA * V - ((ny + nz : ℤ) : ℝ) = εy + εz := by
        have : (V : ℝ) = Y + Z := by exact_mod_cast hYZ.symm
        rw [this]; push_cast; rw [hyd, hzd]; ring
      rw [e]
      have h8 := COst.costk_eight_q bc_hb (k := κ + p.E₁ - 2) (B := B - p.E₁ + 2) (by omega)
      rw [show κ + p.E₁ - 2 + (B - p.E₁ + 2) = κ + B by omega,
        show κ + p.E₁ - 2 + 3 = κ + p.E₁ + 1 by omega] at h8
      exact lt_of_le_of_lt hε1 h8
    simp only [bcD]
    rw [hv1, hc0, add_zero, COst.cost_circDigit_eq bc_hb (N := κ + p.E₁ + 1) (by omega), hcell,
      hdig, ite_eq_right (by omega)]
  · -- the external vertices
    set w := c s + COst.alpha fibOneA * bcM p κ
    have hM : (Y : ℝ) = Λ + bcM p κ := by exact_mod_cast hYv
    have hx0 : bcVert c u s false = w + COst.alpha fibOneA * ((Λ : ℤ) : ℝ) + εy + ny := by
      rw [hv0, hyd, hM]; simp only [w]; push_cast; ring
    have hx1 : bcVert c u s true = w + COst.alpha fibOneA *
        (((Λ + Lz + qF (κ - p.L) : ℕ) : ℤ) : ℝ) + (εy + εz) + ((ny + nz : ℤ) : ℝ) := by
      rw [hv1, hyd, hzd, hM]
      have h2 : (Z : ℝ) = Lz + qF (κ - p.L) := by exact_mod_cast hZv
      rw [h2]; simp only [w]; push_cast; ring
    have hg0 : |((Λ : ℤ))| < ((bcS p κ B : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]; unfold bcS; push_cast; omega
    have hg1 : |(((Λ + Lz + qF (κ - p.L) : ℕ) : ℤ))| < ((bcS p κ B : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]; unfold bcS; push_cast; omega
    have hε0 : |εy| ≤ bcδ κ B := hεy.trans (by
      unfold bcδ; rw [div_le_div_iff₀ hqpos hqpos]; linarith)
    have hε1' : |εy + εz| ≤ bcδ κ B := hε1
    obtain ⟨hRU, hRU'⟩ := hreg s hs
    have hR : COst.costkReg fibOneA κ p.U (0 + bcS p κ B) (0 + bcδ κ B) w := by
      rw [zero_add, zero_add]; exact hRU
    have hR' : COst.costkReg fibOneA κ p.U' (0 + bcS p κ B) (0 + bcδ κ B) w := by
      rw [zero_add, zero_add]; exact hRU'
    have hw0 : ∀ j, κ - p.U ≤ j → j < κ + p.U →
        bcD c u s false j = COst.digit fibOneA j (COst.cellIndex fibOneA (κ + p.U) w) :=
      fun j h1 h2 => by
        simp only [bcD]; rw [hx0]
        exact COst.costk_reg_window bc_hb (by omega) (by omega) hR (by exact_mod_cast hg0) hε0
          le_rfl ny h1 h2
    have hw1 : ∀ j, κ - p.U ≤ j → j < κ + p.U →
        bcD c u s true j = COst.digit fibOneA j (COst.cellIndex fibOneA (κ + p.U) w) :=
      fun j h1 h2 => by
        simp only [bcD]; rw [hx1]
        exact COst.costk_reg_window bc_hb (by omega) (by omega) hR (by exact_mod_cast hg1) hε1'
          le_rfl (ny + nz) h1 h2
    have hw0' : ∀ j, κ - p.U' ≤ j → j < κ + p.U' →
        bcD c u s false j = COst.digit fibOneA j (COst.cellIndex fibOneA (κ + p.U') w) :=
      fun j h1 h2 => by
        simp only [bcD]; rw [hx0]
        exact COst.costk_reg_window bc_hb (by omega) (by omega) hR' (by exact_mod_cast hg0) hε0
          le_rfl ny h1 h2
    refine ⟨fun j h1 h2 => by rw [hw0 j h1 h2, hw1 j h1 h2], ?_⟩
    obtain ⟨W, hW⟩ := hRU'.2.2.2
    exact ⟨W, (COst.costk_adm_congr (by omega) fun j h1 h2 => hw0' j h1 h2).mpr hW⟩

end GelfondSarnak.LocalLaws
