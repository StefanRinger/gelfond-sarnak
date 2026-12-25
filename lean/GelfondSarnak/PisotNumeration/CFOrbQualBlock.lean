import GelfondSarnak.PisotNumeration.CFOrbDyadic

/-!
# Blocks and the dyadic decomposition, qualitative part

Paper, proof of Theorem `c:finite-state-orbit`, qualitative part: at fixed `w` the failures of
the low requirements, the exceptional inputs `E` of `c:marker-failure` (3) (`O(YH^{−c₁} + H)` on
the block `[Y, 2Y)`) and the piece bounds are summed over the dyadic blocks with their sizes:
`∑ Y ≤ 2X`, the failures are counted once.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

open Classical in
/-- Paper, c:finite-state-orbit (proof), one block, with the failures localized to the
block and arbitrary piece bounds. -/
theorem cfOrb_block_glue_qual {ι : Type} (lb hb m : ℕ) (a : ℕ → ℕ) (E Fail : Finset ℕ)
    (hlb : 1 ≤ lb) (hhb : 1 ≤ hb) (ha : Monotone a) (h0 : a 0 ≤ lb) (hm : hb ≤ a m)
    (F : ℕ → ℂ) (Gv : ι → ℕ → ℂ) (img : ℕ → ι) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hG : ∀ V n, ‖Gv V n‖ ≤ 1)
    (hU : ∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, ∀ n' ∈ cfOrbPiece a lb hb j, n ∉ E → n' ∉ E →
      img n = img n')
    (hgood : ∀ n ∈ Ico lb hb, n ∉ Fail → F n = Gv (img n) n) (α β₀ : ℝ)
    (hpiece : ∀ V lo up, lb ≤ lo → up < hb →
      ‖∑ n ∈ Icc lo up, Gv V n‖ ≤ α * ((Icc lo up).card : ℝ) + β₀) :
    ‖∑ n ∈ Ico lb hb, F n‖ ≤
      2 * ((((Ico lb hb).filter (· ∈ Fail)).card : ℝ) + E.card) +
        α * ((Ico lb hb).card : ℝ) + m * β₀ := by
  set rep : ℕ → ℕ := fun j =>
    if h : ∃ n, n ∈ cfOrbPiece a lb hb j ∧ n ∉ E then h.choose else 0 with hrep
  have hrepU : ∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, n ∉ E → img n = img (rep j) := by
    intro j hj n hn hnE
    have hex : ∃ n, n ∈ cfOrbPiece a lb hb j ∧ n ∉ E := ⟨n, hn, hnE⟩
    have hspec := hex.choose_spec
    have : rep j = hex.choose := by simp only [hrep, dif_pos hex]
    rw [this]
    exact hU j hj n hn _ hspec.1 hnE hspec.2
  have hFG : ∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, n ∉ (Ico lb hb).filter (· ∈ Fail) ∪ E →
      F n = Gv (img (rep j)) n := by
    intro j hj n hn hbad
    rw [mem_union, not_or] at hbad
    have hnB : n ∈ Ico lb hb := by
      rw [cfOrb_mem_piece hlb] at hn; exact mem_Ico.2 hn.2
    have hnF : n ∉ Fail := fun h => hbad.1 (mem_filter.2 ⟨hnB, h⟩)
    rw [hgood n hnB hnF, hrepU j hj n hn hbad.2]
  have hcl : ∀ j < m, ‖∑ n ∈ cfOrbPiece a lb hb j, Gv (img (rep j)) n‖ ≤
      α * ((cfOrbPiece a lb hb j).card : ℝ) + β₀ := by
    intro j _
    exact hpiece _ _ _ (le_max_right _ _) (by omega)
  have hab := cfOrb_block_abstract a ha m lb hb hlb h0 hm F (fun j n => Gv (img (rep j)) n)
    ((Ico lb hb).filter (· ∈ Fail) ∪ E) hF (fun j n => hG _ n) hFG α β₀ hcl
  refine hab.trans ?_
  have hcu : (((Ico lb hb).filter (· ∈ Fail) ∪ E).card : ℝ) ≤
      ((Ico lb hb).filter (· ∈ Fail)).card + E.card := by
    exact_mod_cast card_union_le _ _
  linarith

open Classical in
/-- Paper, c:finite-state-orbit (proof), the dyadic decomposition with block bounds
`2·#(S ∩ block) + αY + β₀`: the total is `4√X + 1 + 2#S + 2αX + (J + 1)β₀`. -/
theorem cfOrb_dyadic_qual {X : ℝ} (hX : 4 ≤ X) (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hF0 : ∀ n, ⌊X⌋₊ < n → F n = 0) (Sb : Finset ℕ) (α β₀ : ℝ) (hα : 0 ≤ α)
    (hB : ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X → ‖∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, F n‖ ≤
      2 * (((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter (· ∈ Sb)).card : ℝ) + α * Y + β₀) :
    ‖∑ n ∈ range (⌊X⌋₊ + 1), F n‖ ≤
      4 * Real.sqrt X + 1 + 2 * (Sb.card : ℝ) + 2 * α * X +
        ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * β₀ := by
  have hX0 : 0 < X := by linarith
  have hsq : 2 ≤ Real.sqrt X := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX
  have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  set J := Nat.log 2 ⌊Real.sqrt X⌋₊ with hJ
  have hfl : ⌊Real.sqrt X⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have h2J : ((2 ^ J : ℕ) : ℝ) ≤ Real.sqrt X :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hfl : ((2 ^ J : ℕ) : ℝ) ≤ ⌊Real.sqrt X⌋₊).trans
      (Nat.floor_le (by positivity))
  have h2J' : Real.sqrt X / 4 < ((2 ^ J : ℕ) : ℝ) := by
    have h1 : ⌊Real.sqrt X⌋₊ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : Real.sqrt X - 1 < ⌊Real.sqrt X⌋₊ := Nat.sub_one_lt_floor _
    have h3 : (⌊Real.sqrt X⌋₊ : ℝ) < ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3 ⊢
    rw [pow_succ] at h3
    linarith
  push_cast at h2J h2J'
  have hpJ : (0 : ℝ) < 2 ^ J := by positivity
  set Y₀ : ℝ := X / 2 ^ J with hY₀
  have hY₀0 : 0 < Y₀ := by positivity
  have hY₀sq : Real.sqrt X ≤ Y₀ := by
    rw [hY₀, le_div_iff₀ hpJ]
    calc Real.sqrt X * 2 ^ J ≤ Real.sqrt X * Real.sqrt X :=
          mul_le_mul_of_nonneg_left h2J (by positivity)
      _ = X := hsqX
  have hY₀4 : Y₀ ≤ 4 * Real.sqrt X := by
    rw [hY₀, div_le_iff₀ hpJ]
    nlinarith
  set a : ℕ → ℕ := fun i => ⌈Y₀ * 2 ^ i⌉₊ with ha
  have hamono : Monotone a := by
    intro i j hij
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hY₀0.le)
  have haJ : a (J + 1) = ⌈2 * X⌉₊ := by
    simp only [ha]
    congr 1
    rw [hY₀, pow_succ]
    field_simp
  have hXa : ⌊X⌋₊ + 1 ≤ a (J + 1) := by
    rw [haJ]
    have : (⌊X⌋₊ : ℝ) < ⌈2 * X⌉₊ :=
      (Nat.floor_le hX0.le).trans_lt ((by linarith : X < 2 * X).trans_le (Nat.le_ceil _))
    exact_mod_cast this
  have hsum : ∑ n ∈ range (⌊X⌋₊ + 1), F n = ∑ n ∈ range (a (J + 1)), F n := by
    refine Finset.sum_subset (range_subset_range.2 hXa) fun n hn hn' => ?_
    exact hF0 n (by rw [mem_range] at hn'; omega)
  rw [hsum, ← Finset.sum_range_add_sum_Ico _ (hamono (Nat.zero_le (J + 1))),
    cfOrb_sum_Ico_mono a hamono F (J + 1)]
  have hsmall : ‖∑ n ∈ range (a 0), F n‖ ≤ 4 * Real.sqrt X + 1 := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun n _ => hF n).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    have : (a 0 : ℝ) ≤ Y₀ + 1 := by
      simp only [ha, pow_zero, mul_one]
      exact (Nat.ceil_lt_add_one hY₀0.le).le
    linarith
  have hb : ∀ i ∈ range (J + 1), ‖∑ n ∈ Ico (a i) (a (i + 1)), F n‖ ≤
      2 * (((Ico (a i) (a (i + 1))).filter (· ∈ Sb)).card : ℝ) + α * (Y₀ * 2 ^ i) + β₀ := by
    intro i hi
    have hi' : i ≤ J := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hY1 : Y₀ ≤ Y₀ * 2 ^ i := le_mul_of_one_le_right hY₀0.le (one_le_pow₀ (by norm_num))
    have hY2 : Y₀ * 2 ^ i ≤ X := by
      calc Y₀ * 2 ^ i ≤ Y₀ * 2 ^ J :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi') hY₀0.le
        _ = X := by rw [hY₀]; field_simp
    have e : a (i + 1) = ⌈2 * (Y₀ * 2 ^ i)⌉₊ := by
      simp only [ha]; congr 1; rw [pow_succ]; ring
    rw [e]
    exact hB _ (hY₀sq.trans hY1) hY2
  have hS : ∑ i ∈ range (J + 1), (((Ico (a i) (a (i + 1))).filter (· ∈ Sb)).card : ℝ) ≤
      Sb.card := by
    have h1 : ∀ i, (((Ico (a i) (a (i + 1))).filter (· ∈ Sb)).card : ℝ) =
        ∑ n ∈ Ico (a i) (a (i + 1)), (if n ∈ Sb then (1 : ℝ) else 0) := by
      intro i; rw [Finset.sum_boole]
    simp_rw [h1]
    rw [← cfOrb_sum_Ico_mono a hamono _ (J + 1), Finset.sum_boole]
    exact_mod_cast card_le_card (fun n hn => (mem_filter.1 hn).2)
  have hgeo : ∑ i ∈ range (J + 1), α * (Y₀ * 2 ^ i) ≤ 2 * α * X := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hg : ∑ i ∈ range (J + 1), (2 : ℝ) ^ i = 2 ^ (J + 1) - 1 := by
      rw [geom_sum_eq (by norm_num)]; norm_num
    rw [hg]
    have hY : Y₀ * 2 ^ (J + 1) = 2 * X := by rw [hY₀, pow_succ]; field_simp
    nlinarith
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hsmall ((norm_sum_le _ _).trans (sum_le_sum hb))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  linarith

end GelfondSarnak.PisotNumeration
