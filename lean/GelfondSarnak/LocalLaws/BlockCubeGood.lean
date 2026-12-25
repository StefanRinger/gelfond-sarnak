import GelfondSarnak.LocalLaws.BlockCubeForce

/-!
# Block cube: good external offsets

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube` (and of
`cllt:fibonacci-block-averaging`): a centre is good for an external offset if every point with
the same block word, translated by `α M`, is regular at both external windows. Goodness depends
only on the block word, and the Haar measure of the bad words is at most `68 · 2^{-e}`.
Adapted from `PisotNumeration/COstKGood.lean` (`costkGoodCell`, `costk_bad_sub`, `costk_bad_vol`,
`costk_tau_le`) to the Fibonacci block words and to two external windows.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

local notation "qF" => COst.q fibOneA

/-- The good block words of an external offset at the (COst) centre `κ`. -/
def bcGood (p : BcPar) (κ B : ℕ) : Set (ℕ → ℕ) :=
  {w | ∀ x' : ℝ, fibCircWordOn (κ + 1 - B) (κ + 1 + B) x' = w →
    COst.costkReg fibOneA κ p.U (bcS p κ B) (bcδ κ B) (x' + COst.alpha fibOneA * bcM p κ) ∧
    COst.costkReg fibOneA κ p.U' (bcS p κ B) (bcδ κ B) (x' + COst.alpha fibOneA * bcM p κ)}

lemma bc_good_reg {p : BcPar} {κ B : ℕ} {y : ℝ}
    (hy : fibCircWordOn (κ + 1 - B) (κ + 1 + B) y ∈ bcGood p κ B) :
    COst.costkReg fibOneA κ p.U (bcS p κ B) (bcδ κ B) (y + COst.alpha fibOneA * bcM p κ) ∧
    COst.costkReg fibOneA κ p.U' (bcS p κ B) (bcδ κ B) (y + COst.alpha fibOneA * bcM p κ) :=
  hy y rfl

lemma bc_word_digit {κ B : ℕ} {x x' : ℝ} (hB : B ≤ κ)
    (h : fibCircWordOn (κ + 1 - B) (κ + 1 + B) x' = fibCircWordOn (κ + 1 - B) (κ + 1 + B) x)
    (j : ℕ) (h1 : κ - B ≤ j) (h2 : j < κ + B) :
    COst.circDigit fibOneA j x' = COst.circDigit fibOneA j x := by
  have := congrFun h (j + 1)
  unfold fibCircWordOn at this
  rw [ite_eq_left (by omega), ite_eq_left (by omega), bc_fib_digit_succ, bc_fib_digit_succ] at this
  exact this

/-- Regularity transfers between points with the same block word. Adapted from
`COst.costk_bad_sub`. -/
lemma bc_reg_transfer {κ U B S : ℕ} {M : ℕ} (hU : 1 ≤ U) (hUk : U + 1 ≤ κ) (hB : B ≤ κ)
    {x x' : ℝ}
    (hR : COst.costkReg fibOneA κ U (S + qF (κ - B)) (bcδ κ B + bcδ κ B)
      (x + COst.alpha fibOneA * M))
    (hxx : ∀ j, κ - B ≤ j → j < κ + B → COst.circDigit fibOneA j x' = COst.circDigit fibOneA j x) :
    COst.costkReg fibOneA κ U S (bcδ κ B) (x' + COst.alpha fibOneA * M) := by
  have hu := (COst.cost_cellIndex_spec bc_hb (κ + B) x).1
  have hu' := (COst.cost_cellIndex_spec bc_hb (κ + B) x').1
  have hd : ∀ j, κ - B ≤ j → COst.digit fibOneA j (COst.cellIndex fibOneA (κ + B) x') =
      COst.digit fibOneA j (COst.cellIndex fibOneA (κ + B) x) := fun j hj => by
    by_cases hj2 : j < κ + B
    · rw [← COst.cost_circDigit_eq bc_hb hj2, ← COst.cost_circDigit_eq bc_hb hj2, hxx j hj hj2]
    · rw [COst.cost_digit_ge bc_hb hu' (by omega), COst.cost_digit_ge bc_hb hu (by omega)]
  have hup := COst.costk_upper_eq bc_hb hu' hu hd
  have hP := COst.costk_prefix_le bc_hb (κ - B) (COst.cellIndex fibOneA (κ + B) x)
  have hP' := COst.costk_prefix_le bc_hb (κ - B) (COst.cellIndex fibOneA (κ + B) x')
  have hPl := COst.cost_prefixVal_lt bc_hb (κ - B) (COst.cellIndex fibOneA (κ + B) x)
  have hPl' := COst.cost_prefixVal_lt bc_hb (κ - B) (COst.cellIndex fibOneA (κ + B) x')
  obtain ⟨n, ε, hε, hxd⟩ := COst.costk_decomp bc_hb (κ + B) x
  obtain ⟨n', ε', hε', hxd'⟩ := COst.costk_decomp bc_hb (κ + B) x'
  have hg : |(((COst.cellIndex fibOneA (κ + B) x') : ℤ) - (COst.cellIndex fibOneA (κ + B) x))| <
      (qF (κ - B) : ℤ) := by rw [abs_lt]; constructor <;> omega
  have hε2 : |ε' - ε| ≤ bcδ κ B := by
    refine (abs_sub _ _).trans ?_
    unfold bcδ
    rw [show (2 : ℝ) / qF (κ + B) = 1 / qF (κ + B) + 1 / qF (κ + B) by ring]
    exact add_le_add hε' hε
  have hδ : (0 : ℝ) ≤ bcδ κ B := by
    unfold bcδ; have := COst.cost_q_pos_real bc_hb (κ + B); positivity
  have := (COst.costk_reg_shift bc_hb hU hUk hR hg hε2 hδ (n' - n)).2.2
  convert this using 1
  push_cast; linear_combination hxd' - hxd

/-- The Haar measure of the non-robustly regular points at one window. Adapted from
`COst.costk_bad_vol`. -/
lemma bc_fail_vol {κ U B : ℕ} (S : ℕ) (M : ℕ) (hU : 1 ≤ U) (hUk : U + 1 ≤ κ)
    (hq4 : 4 ≤ qF (κ + B)) :
    volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ COst.costkReg fibOneA κ U (S + qF (κ - B))
      (bcδ κ B + bcδ κ B) (x + COst.alpha fibOneA * M)} ≤
      ENNReal.ofReal (4 * ((S + qF (κ - B) : ℕ) : ℝ) / COst.qPrev fibOneA (κ - U) +
        2 * (4 / qF (κ + B)) * qF (κ + U) + 4 * (qF κ + 1) / COst.qPrev fibOneA (κ + U - 1) +
        2 * COst.t fibOneA κ * qF (κ - U + 1)) := by
  rw [COst.costk_vol_translate (P := fun w => ¬ COst.costkReg fibOneA κ U _ _ w)
    (COst.costk_reg_measurable bc_hb _ _ _ _).compl
    (fun w => not_congr (COst.costk_reg_periodic bc_hb _ _ _ _ w))]
  have hq : (4 : ℝ) ≤ qF (κ + B) := by exact_mod_cast hq4
  have hδ0 : (0 : ℝ) ≤ bcδ κ B + bcδ κ B := by unfold bcδ; positivity
  have hδ1 : bcδ κ B + bcδ κ B ≤ 1 := by
    unfold bcδ; rw [← add_div, div_le_one (by linarith)]; linarith
  refine (COst.costk_reg_fail bc_hb hU hUk hδ0 hδ1).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  unfold bcδ; push_cast; ring

/-- The uniform bound at one window. Adapted from `COst.costk_tau_le`. -/
lemma bc_tau_le {κ U L B e : ℕ} (hU : 2 * e + 2 ≤ U) (hL : U + 2 * e + 1 ≤ L)
    (hB : U + 2 * e + 1 ≤ B) (hLk : L + 1 ≤ κ) (hBk : B + 1 ≤ κ) :
    4 * ((qF (κ - L) + 2 * qF (κ - B) + qF (κ - B) : ℕ) : ℝ) / COst.qPrev fibOneA (κ - U) +
      2 * (4 / qF (κ + B)) * qF (κ + U) + 4 * (qF κ + 1) / COst.qPrev fibOneA (κ + U - 1) +
      2 * COst.t fibOneA κ * qF (κ - U + 1) ≤ 34 / 2 ^ e := by
  have hp1 : COst.qPrev fibOneA (κ - U) = qF (κ - U - 1) := by
    obtain ⟨n, hn⟩ : ∃ n, κ - U = n + 1 := ⟨κ - U - 1, by omega⟩
    rw [hn, COst.qPrev_succ, Nat.add_sub_cancel]
  have hp2 : COst.qPrev fibOneA (κ + U - 1) = qF (κ + U - 2) := by
    obtain ⟨n, hn⟩ : ∃ n, κ + U - 1 = n + 1 := ⟨κ + U - 2, by omega⟩
    rw [hn, COst.qPrev_succ, show κ + U - 2 = n by omega]
  rw [hp1, hp2]
  have r1 := COst.costk_ratio_le bc_hb (j := κ - L) (j' := κ - U - 1) (e := e) (by omega)
  have r2 := COst.costk_ratio_le bc_hb (j := κ - B) (j' := κ - U - 1) (e := e) (by omega)
  have r3 := COst.costk_ratio_le bc_hb (j := κ + U) (j' := κ + B) (e := e) (by omega)
  have r4 := COst.costk_ratio_le bc_hb (j := κ) (j' := κ + U - 2) (e := e) (by omega)
  have r5 := COst.costk_ratio_le bc_hb (j := κ - U + 1) (j' := κ) (e := e) (by omega)
  have ht := COst.cost_t_le_inv_q bc_hb κ
  have ht0 := COst.cost_t_pos bc_hb κ
  have hqk := COst.cost_q_pos_real bc_hb κ
  have hqk1 : (1 : ℝ) ≤ qF κ := by exact_mod_cast COst.cost_q_pos bc_hb κ
  have q1 := COst.cost_q_pos_real bc_hb (κ - U - 1)
  have q3 := COst.cost_q_pos_real bc_hb (κ + B)
  have q4 := COst.cost_q_pos_real bc_hb (κ + U - 2)
  have q5 := COst.cost_q_pos_real bc_hb (κ - U + 1)
  have he : (0 : ℝ) < 2 ^ e := by positivity
  push_cast
  have t1 : 4 * ((qF (κ - L) : ℝ) + 2 * qF (κ - B) + qF (κ - B)) / qF (κ - U - 1) ≤
      16 / 2 ^ e := by
    rw [show (qF (κ - L) : ℝ) + 2 * qF (κ - B) + qF (κ - B) = qF (κ - L) + 3 * qF (κ - B) by ring,
      mul_div_assoc, add_div, mul_div_assoc]
    calc 4 * ((qF (κ - L) : ℝ) / qF (κ - U - 1) +
          3 * (qF (κ - B) / qF (κ - U - 1))) ≤ 4 * (1 / 2 ^ e + 3 * (1 / 2 ^ e)) := by
          gcongr
      _ = 16 / 2 ^ e := by ring
  have t2 : 2 * (4 / (qF (κ + B) : ℝ)) * qF (κ + U) ≤ 8 / 2 ^ e := by
    calc 2 * (4 / (qF (κ + B) : ℝ)) * qF (κ + U) = 8 * (qF (κ + U) / qF (κ + B)) := by ring
      _ ≤ 8 * (1 / 2 ^ e) := by gcongr
      _ = 8 / 2 ^ e := by ring
  have t3 : 4 * ((qF κ : ℝ) + 1) / qF (κ + U - 2) ≤ 8 / 2 ^ e := by
    calc 4 * ((qF κ : ℝ) + 1) / qF (κ + U - 2) ≤ 8 * (qF κ / qF (κ + U - 2)) := by
          rw [mul_div_assoc', div_le_div_iff₀ q4 q4]; nlinarith
      _ ≤ 8 * (1 / 2 ^ e) := by gcongr
      _ = 8 / 2 ^ e := by ring
  have t4 : 2 * COst.t fibOneA κ * qF (κ - U + 1) ≤ 2 / 2 ^ e := by
    calc 2 * COst.t fibOneA κ * qF (κ - U + 1) ≤ 2 * (1 / qF κ) * qF (κ - U + 1) := by gcongr
      _ = 2 * (qF (κ - U + 1) / qF κ) := by ring
      _ ≤ 2 * (1 / 2 ^ e) := by gcongr
      _ = 2 / 2 ^ e := by ring
  have : (34 : ℝ) / 2 ^ e = 16 / 2 ^ e + 8 / 2 ^ e + 8 / 2 ^ e + 2 / 2 ^ e := by ring
  rw [this]
  linarith

/-- Paper: cllt:blockcube. The Haar measure of the bad block words at a centre is at most
`68 · 2^{-e}`. -/
theorem bc_bad_vol {p : BcPar} {κ B e : ℕ} (hU' : 2 * e + 2 ≤ p.U') (hUU : p.U' ≤ p.U)
    (hL : p.U + 2 * e + 1 ≤ p.L) (hB : p.U + 2 * e + 1 ≤ B) (hLk : p.L + 1 ≤ κ)
    (hBk : B + 1 ≤ κ) :
    volume {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
      fibCircWordOn (κ + 1 - B) (κ + 1 + B) y ∉ bcGood p κ B} ≤ ENNReal.ofReal (68 / 2 ^ e) := by
  set S := bcS p κ B
  have hsub : {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
      fibCircWordOn (κ + 1 - B) (κ + 1 + B) y ∉ bcGood p κ B} ⊆
      {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ COst.costkReg fibOneA κ p.U (S + qF (κ - B))
        (bcδ κ B + bcδ κ B) (x + COst.alpha fibOneA * bcM p κ)} ∪
      {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ COst.costkReg fibOneA κ p.U' (S + qF (κ - B))
        (bcδ κ B + bcδ κ B) (x + COst.alpha fibOneA * bcM p κ)} := by
    rintro y ⟨hy0, hy⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hc
    apply hy
    intro x' hx'
    have hxx := bc_word_digit (by omega) hx'
    exact ⟨bc_reg_transfer (by omega) (by omega) (by omega) (hc.1 hy0) hxx,
      bc_reg_transfer (by omega) (by omega) (by omega) (hc.2 hy0) hxx⟩
  have hq4 : 4 ≤ qF (κ + B) := COst.costk_q_four bc_hb (by omega)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have v1 := bc_fail_vol (B := B) S (bcM p κ) (U := p.U) (by omega) (by omega) hq4
  have v2 := bc_fail_vol (B := B) S (bcM p κ) (U := p.U') (by omega) (by omega) hq4
  have b1 := bc_tau_le (κ := κ) (U := p.U) (L := p.L) (B := B) (e := e) (by omega) hL hB hLk hBk
  have b2 := bc_tau_le (κ := κ) (U := p.U') (L := p.L) (B := B) (e := e) (by omega) (by omega)
    (by omega) hLk hBk
  have hS : ((S + qF (κ - B) : ℕ) : ℝ) = ((qF (κ - p.L) + 2 * qF (κ - B) + qF (κ - B) : ℕ) : ℝ) := by
    simp only [S, bcS]
  rw [hS] at v1 v2
  refine (add_le_add (v1.trans (ENNReal.ofReal_le_ofReal b1))
    (v2.trans (ENNReal.ofReal_le_ofReal b2))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

end GelfondSarnak.LocalLaws
