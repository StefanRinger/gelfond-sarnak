import GelfondSarnak.PisotNumeration.CXFnwElim
import GelfondSarnak.PisotNumeration.CNegLowHyp
import GelfondSarnak.PisotNumeration.CFLocSel
import GelfondSarnak.PisotNumeration.CMatKFinal

/-!
# The lower elimination with the negative retained window

Paper, Lemma `c:negative-window`, "Lower elimination" (Lemma `c:pisot-lower-elimination`
in the centred finite-state case with the negative retained window):

* `cxfnw_lowerValue_branches`, `cxfnw_lowerElim_of_unit`: as in the proof of
  `c:pisot-lower-elimination` (first paragraph), every bounded discarded and central factor is
  the average of two unit-modulus factors, so the unit-modulus case implies the general one (the
  retained entries are unchanged);
* `cxfnw_lowerElim_theorem : CXFnwLowerElimTheorem`, from Barge's weak finiteness and
  `c:matrix-cube` (`cmat_cube_theorem`, proved), with no further input.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The branch `e` of a factor: unit-modulus branches of the discarded functions of the windows
`r ∈ S` (positive) and `r ∈ S'` (negative) and of the central function; the retained entry is
unchanged. -/
def cxfnwBranch {nτ : ℕ} (S S' : Finset ℕ) (F : CXFnwFactors nτ Q)
    (e : (S → Bool) × (S' → Bool) × Bool) : CXFnwFactors nτ Q where
  disc := fun r w => if h : r ∈ S then cloc_um (e.1 ⟨r, h⟩) (F.disc r w) else 1
  ndisc := fun r w => if h : r ∈ S' then cloc_um (e.2.1 ⟨r, h⟩) (F.ndisc r w) else 1
  cent := fun ws => cloc_um e.2.2 (F.cent ws)
  ent := F.ent

theorem cxfnwBranch_unit {nτ : ℕ} (S S' : Finset ℕ) {F : CXFnwFactors nτ Q} (hF : F.Bounded)
    (e : (S → Bool) × (S' → Bool) × Bool) : (cxfnwBranch S S' F e).Unit := by
  refine ⟨fun r w => ?_, fun r w => ?_, fun w => cloc_norm_um _ (hF.2.2 w)⟩
  · simp only [cxfnwBranch]
    split_ifs
    · exact cloc_norm_um _ (hF.1 r w)
    · simp
  · simp only [cxfnwBranch]
    split_ifs
    · exact cloc_norm_um _ (hF.2.1 r w)
    · simp

/-- The lower value is the average of the values of its branches. -/
theorem cxfnw_lowerValue_branches (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (i : Fin ng) (F : CXFnwFactors nτ Q) (v : ℝ) :
    cxfnwLowerValue Fr g₀ ε N τ i F v =
      ∑ e : (cxfnwPosSet β ε N → Bool) × (cxfnwNegSet β g₀ ε N i → Bool) × Bool,
        (1 / 2 : ℂ) ^ ((cxfnwPosSet β ε N).card + (cxfnwNegSet β g₀ ε N i).card + 1) *
          cxfnwLowerValue Fr g₀ ε N τ i
            (cxfnwBranch (cxfnwPosSet β ε N) (cxfnwNegSet β g₀ ε N i) F e) v := by
  classical
  set S := cxfnwPosSet β ε N with hS
  set S' := cxfnwNegSet β g₀ ε N i with hS'
  set W := csampW β ε N
  set word : ℕ → List ℕ := fun r => clocWord β v (r * W) W
  set nword : ℕ → List ℕ := fun r => cnegNegWord β v r W
  set cw := fun a => cnegCentWord β ε N (v + (τ a : ℝ))
  set ret : ℂ := if i = g₀ then cxfnwEntry Fr ε N F.ent v else 1
  have hdisc : ∏ r ∈ S, F.disc r (word r) =
      ∑ x : S → Bool, ∏ r : S, (1 / 2 : ℂ) * cloc_um (x r) (F.disc r (word r)) := by
    rw [← Finset.prod_coe_sort]; exact cneg_prod_um _
  have hndisc : ∏ r ∈ S', F.ndisc r (nword r) =
      ∑ x : S' → Bool, ∏ r : S', (1 / 2 : ℂ) * cloc_um (x r) (F.ndisc r (nword r)) := by
    rw [← Finset.prod_coe_sort]; exact cneg_prod_um _
  have hcent : F.cent cw = ∑ b : Bool, (1 / 2 : ℂ) * cloc_um b (F.cent cw) := by
    rw [Fintype.sum_bool]; exact cloc_um_avg _
  have hval : cxfnwLowerValue Fr g₀ ε N τ i F v = (∏ r ∈ S, F.disc r (word r)) *
      (∏ r ∈ S', F.ndisc r (nword r)) * F.cent cw * ret := rfl
  have hbr : ∀ x y b, cxfnwLowerValue Fr g₀ ε N τ i (cxfnwBranch S S' F (x, y, b)) v =
      (∏ r : S, cloc_um (x r) (F.disc r (word r))) *
        (∏ r : S', cloc_um (y r) (F.ndisc r (nword r))) * cloc_um b (F.cent cw) * ret := by
    intro x y b
    show (∏ r ∈ S, (cxfnwBranch S S' F (x, y, b)).disc r (word r)) *
      (∏ r ∈ S', (cxfnwBranch S S' F (x, y, b)).ndisc r (nword r)) *
      (cxfnwBranch S S' F (x, y, b)).cent cw * ret = _
    congr 3
    · rw [← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [cxfnwBranch]; rw [dif_pos r.2]
    · rw [← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [cxfnwBranch]; rw [dif_pos r.2]
  rw [hval, hdisc, hndisc, hcent]
  simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [hbr, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_univ, Fintype.card_coe,
    pow_succ, pow_add]
  ring

/-! ### The reduction -/

/-- Paper, c:pisot-lower-elimination (proof, first paragraph), case (B): the unit-modulus
case implies the statement for bounded factors. -/
theorem cxfnw_lowerElim_of_unit (h : CXFnwLowerElimUnitStatement β) :
    CXFnwLowerElimStatement β := by
  classical
  intro St _ _ Nm Fr
  obtain ⟨ε₀, hε₀, H⟩ := h St Nm Fr
  refine ⟨ε₀, hε₀, fun ε hε hε' ng hng g₀ Cp _ _ grp κ₀ hκ₀ nτ τ mb Cdom C₁ CF => ?_⟩
  obtain ⟨C, c₁, N₀, hc₁, H'⟩ := H ε hε hε' ng hng g₀ Cp grp κ₀ hκ₀ nτ τ mb Cdom C₁ CF
  refine ⟨C, c₁, N₀, hc₁, fun N hN Ω _ mass vel arg hyp F hF hok E₀ hE₀ hcen => ?_⟩
  let S : Finset ℕ := cxfnwPosSet β ε N
  let Sκ : Cp → Finset ℕ := fun κ => cxfnwNegSet β g₀ ε N (grp κ)
  let E : Type := (κ : Cp) → (S → Bool) × (Sκ κ → Bool) × Bool
  let wκ : Cp → ℝ := fun κ => (1 / 2 : ℝ) ^ (S.card + (Sκ κ).card + 1)
  let w : ℝ := ∏ κ, wκ κ
  let Fe : E → Cp → CXFnwFactors nτ St := fun e κ => cxfnwBranch S (Sκ κ) (F κ) (e κ)
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun κ _ => by positivity
  have hwsum : ∑ _e : E, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [E, w, wκ, Fintype.card_pi, Fintype.card_prod, Fintype.card_bool]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun κ _ => ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, one_div, inv_pow]
    have h2 : (2 : ℝ) ^ S.card * (2 ^ (Sκ κ).card * 2) = 2 ^ (S.card + (Sκ κ).card + 1) := by
      ring
    rw [h2, mul_inv_cancel₀ (by positivity)]
  have hexp : ∀ ω t, ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg ω κ t) =
      ∑ e : E, (w : ℂ) * ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (Fe e κ) (arg ω κ t) := by
    intro ω t
    simp_rw [cxfnw_lowerValue_branches Fr g₀ ε N τ (grp _) (F _) (arg ω _ t)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [w, wκ]
    push_cast
    rfl
  have hω : ∀ ω, ‖cupMean (csampT β ε N) fun t =>
      ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg ω κ t)‖ ≤
      ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
        ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (Fe e κ) (arg ω κ t)‖ := by
    intro ω
    simp_rw [hexp ω, cloc_cupMean_sum, cloc_cupMean_const_mul]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hbound : ∀ e : E, cxfnwLowerMean Fr g₀ ε N τ grp (Fe e) mass arg ≤
      C * csampQ β ε N ^ (-c₁) := fun e =>
    H' N hN Ω mass vel arg hyp (Fe e) (fun κ => cxfnwBranch_unit _ _ (hF κ) _) hok E₀ hE₀ hcen
  calc cxfnwLowerMean Fr g₀ ε N τ grp F mass arg
      ≤ ∑ ω, mass ω * ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
          ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (Fe e κ) (arg ω κ t)‖ :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (hyp.mass_nonneg ω)
    _ = ∑ e : E, w * cxfnwLowerMean Fr g₀ ε N τ grp (Fe e) mass arg := by
        unfold cxfnwLowerMean
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ ∑ _e : E, w * (C * csampQ β ε N ^ (-c₁)) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hbound e) hw0
    _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul]


variable (β) in
/-- Paper: c:negative-window (lower elimination), from Barge's weak finiteness and
c:matrix-cube in canonical form. -/
theorem cxfnw_lowerElim (hW : WeakFiniteness) (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    (hcan : CMatCubeStatementCan β) : CXFnwLowerElimStatement β :=
  cxfnw_lowerElim_of_unit (cxfnw_lowerElim_unit hW hP hint hcan)

/-- Paper: c:negative-window, "Lower elimination": Lemma c:pisot-lower-elimination in the
centred finite-state case with the negative retained window `[K_-, K_- + W)`,
`K_- = −W⌈log_Q N/(5ν)⌉`, with Barge's weak finiteness as the only hypothesis
(`c:matrix-cube` is `cmat_cube_theorem`). -/
theorem cxfnw_lowerElim_theorem : CXFnwLowerElimTheorem := by
  intro hW β _ hP hβ
  exact cxfnw_lowerElim β hW hP (fun n h => hβ n h.symm)
    (cfloc_can_of_theorem cmat_cube_theorem hW β hP hβ)

end GelfondSarnak.PisotNumeration
