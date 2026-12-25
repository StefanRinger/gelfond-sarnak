import GelfondSarnak.AutomaticOrbits.AperiodicStatements
import GelfondSarnak.Automata.ResetWord
import GelfondSarnak.PisotNumeration.CFOrbConst

/-!
# One product, by telescoping about the orbit means

Paper: proof of `b:aperiodic-orbit` ("Telescope each product about its orbit means. Every term
with one `C_{A_*}` and other ordinary automatic outputs is of the form of Proposition
`b:fixed-dilation-correlation`. … For the product of orbit means apply the two-ends
approximation").

* `aper_telescope`: `∏ A − ∏ V = ∑_* (A_* − V_*) ∏_{a < *} V_a ∏_{a > *} A_a`.
* `aperProduct_of : AperBalancedStatement → AperStructuredStatement → AperProductStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- The telescoping identity, with the structured factors before the selected one. -/
theorem aper_telescope {t : ℕ} (A V : Fin t → ℂ) :
    ∏ a, A a - ∏ a, V a = ∑ sel : Fin t, (A sel - V sel) *
      ∏ a ∈ Finset.univ.erase sel,
        (if decide (a.val < sel.val) = true then V a else A a) := by
  set T : ℕ → ℂ := fun k => ∏ a : Fin t, (if a.val < k then V a else A a) with hT
  have h0 : T 0 = ∏ a, A a := by simp [hT]
  have ht : T t = ∏ a, V a := by
    simp only [hT]
    exact Finset.prod_congr rfl fun a _ => if_pos a.isLt
  rw [← h0, ← ht, ← Finset.sum_range_sub', Finset.sum_range]
  refine Finset.sum_congr rfl fun sel _ => ?_
  simp only [hT]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ sel),
    ← Finset.mul_prod_erase Finset.univ (fun a : Fin t => if a.val < sel.val + 1 then V a else A a)
      (Finset.mem_univ sel)]
  have hrest : ∏ a ∈ Finset.univ.erase sel, (if a.val < sel.val + 1 then V a else A a) =
      ∏ a ∈ Finset.univ.erase sel, (if a.val < sel.val then V a else A a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : a ≠ sel := Finset.ne_of_mem_erase ha
    have hne' : a.val ≠ sel.val := fun h => hne (Fin.ext h)
    by_cases h : a.val < sel.val
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have hdec : ∏ a ∈ Finset.univ.erase sel,
      (if decide (a.val < sel.val) = true then V a else A a) =
      ∏ a ∈ Finset.univ.erase sel, (if a.val < sel.val then V a else A a) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [decide_eq_true_eq]
  rw [hrest, hdec, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
  ring

/-- `intEval P n ≥ 0` for `n ≥ 1` when `P ≥ 0` on the positive integers. -/
theorem aper_intEval_nonneg {P : Polynomial ℚ} (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ intEval P n :=
  Int.floor_nonneg.mpr (hPn n hn)

/-- Paper: proof of `b:aperiodic-orbit`, one product of automatic outputs in independent
bases, from the centred terms (`b:fixed-dilation-correlation` with Lemma `a:katai`) and the
product of orbit means (two ends and aperiodicity). The frames are the fixed reset frames
`Automaton.resetFrame`. -/
theorem aperProduct_of (hB : AperBalancedStatement) (hS : AperStructuredStatement) :
    AperProductStatement := by
  intro t q hq hind S _ _ M o ho hzero P hP hdeg hPn u hu hap Cb hCb ε hε
  set F : ∀ a, ResetFrame (M a) := fun a => (M a).resetFrame (by have := hq a; omega) with hF
  have hlc : 0 < P.leadingCoeff := cfOrb_leading_pos hdeg hPn
  set s := P.natDegree with hs
  set str : Fin t → Fin t → Bool := fun sel a => decide (a.val < sel.val) with hstr
  have hεt : 0 < ε / (2 * (t + 1)) := by positivity
  have hXB := fun sel : Fin t => hB t q hq hind S M F sel (str sel) o ho hzero P hP hdeg hlc u hu
    hap.1 ((s : ℝ) + 1) (by positivity) (ε / (2 * (t + 1))) hεt
  choose XB hXB using hXB
  obtain ⟨XS, hXS⟩ := hS t q hq S M F o ho hzero P hP hdeg hlc hPn u hu hap Cb hCb (ε / 2)
    (by positivity)
  refine ⟨max (max XS (∑ sel, |XB sel|)) (max Cb 1), fun X hX b hb m₁ m₂ hm₁ hm₂ => ?_⟩
  have hXS' : XS ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXB' : ∀ sel, XB sel ≤ X := fun sel =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun w _ => abs_nonneg (XB w))
      (Finset.mem_univ sel)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hX)))
  have hXCb : Cb ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX1 : 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX0 : 0 < X := by linarith
  -- the shifts as integers
  set b' : Fin t → ℤ := fun a => (b a : ℤ) with hb'
  have hb'X : ∀ a, |((b' a : ℤ) : ℝ)| ≤ X ^ ((s : ℝ) + 1) := by
    intro a
    have h1 : |((b' a : ℤ) : ℝ)| = (b a : ℝ) := by
      simp only [hb', Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [h1, show (s : ℝ) + 1 = ((s + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_succ]
    calc (b a : ℝ) ≤ Cb * X ^ s := hb a
      _ ≤ X * X ^ s := mul_le_mul_of_nonneg_right hXCb (by positivity)
      _ = X ^ s * X := by ring
  -- the telescoping at each `n`
  have hpt : ∀ n ∈ Finset.Icc m₁ m₂,
      ∏ a, (M a).lsdOutput (hq a) (o a) ((intEval P n).toNat + b a) =
        ∏ a, autStructuredMean (F a) (hq a) (o a) ((intEval P n).toNat + b a) +
        ∑ sel, fdProduct hq F sel (str sel) o P b' n := by
    intro n hn
    have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.1 hn).1
    have hnn := aper_intEval_nonneg hPn hn1
    have harg : ∀ a, (intEval P n + b' a).toNat = (intEval P n).toNat + b a := by
      intro a
      simp only [hb']
      omega
    have hall : ∀ a, 0 ≤ intEval P n + b' a := fun a => by simp only [hb']; omega
    rw [← sub_eq_iff_eq_add', aper_telescope]
    refine Finset.sum_congr rfl fun sel _ => ?_
    unfold fdProduct
    rw [if_pos hall]
    simp only [harg, autBalanced, hstr]
  have hsplit : ∑ n ∈ Finset.Icc m₁ m₂, u n *
        ∏ a, (M a).lsdOutput (hq a) (o a) ((intEval P n).toNat + b a) =
      ∑ n ∈ Finset.Icc m₁ m₂, u n *
        ∏ a, autStructuredMean (F a) (hq a) (o a) ((intEval P n).toNat + b a) +
      ∑ sel, ∑ n ∈ Finset.Icc m₁ m₂, u n * fdProduct hq F sel (str sel) o P b' n := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hpt n hn, mul_add, Finset.mul_sum]
  rw [hsplit]
  have h1 := hXS X hXS' b hb m₁ m₂ hm₁ hm₂
  have h2 : ∀ sel, ‖∑ n ∈ Finset.Icc m₁ m₂, u n * fdProduct hq F sel (str sel) o P b' n‖ ≤
      ε / (2 * (t + 1)) * X := fun sel => hXB sel X (hXB' sel) b' hb'X m₁ m₂ hm₁ hm₂
  calc _ ≤ ε / 2 * X + ∑ _sel : Fin t, ε / (2 * (t + 1)) * X :=
        (norm_add_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun sel _ => h2 sel)))
    _ = ε / 2 * X + t * (ε / (2 * (t + 1)) * X) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ε * X := by
        have ht : (t : ℝ) * (ε / (2 * (t + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        nlinarith

end GelfondSarnak.AutomaticOrbits
