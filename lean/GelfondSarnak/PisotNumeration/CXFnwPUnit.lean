import GelfondSarnak.PisotNumeration.CXFnwPElim
import GelfondSarnak.PisotNumeration.CXFnwUnit
import GelfondSarnak.PisotNumeration.CXFnwTree

/-!
# The case-(B) lower elimination at a positive retained window

Paper, c:pisot-lower-elimination in case (B) with a retained centred automaton entry at the
positive retained window:

* `cxfnwP_lowerValue_branches`, `cxfnwP_lowerElim_of_unit`: every bounded discarded and central
  factor is the average of two unit-modulus factors (`cxfnwBranch`), so the unit-modulus case
  implies the general one;
* `cxfnwP_lowerElim_theorem`: `CXFnwPLowerElimStatement` from Barge's weak finiteness alone
  (`c:matrix-cube` is `cmat_cube_theorem`);
* the upper tree (c:pisot-local, proof): the copies at the vertices of the upper tree carry
  conjugated discarded and central functions at odd parity and the same retained entry
  (`cxfnwVertexF`), and the integrated lower mean of the copies is that of the histories
  (`cxfnwP_lowerMean_eq`). The data produced by the upper tree satisfy `CNegLowerHyp` by
  `cneg_tree_lowerHyp` (case (B)), which does not depend on the lower factors.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The lower value is the average of the values of its branches. -/
theorem cxfnwP_lowerValue_branches (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (i : Fin ng) (F : CXFnwFactors nτ Q) (v : ℝ) :
    cxfcmPLowerValue Fr g₀ ε N τ i F v =
      ∑ e : (clocDiscSet β g₀ ε N i → Bool) × (cnegNegSet β ε N → Bool) × Bool,
        (1 / 2 : ℂ) ^ ((clocDiscSet β g₀ ε N i).card + (cnegNegSet β ε N).card + 1) *
          cxfcmPLowerValue Fr g₀ ε N τ i
            (cxfnwBranch (clocDiscSet β g₀ ε N i) (cnegNegSet β ε N) F e) v := by
  classical
  set S := clocDiscSet β g₀ ε N i with hS
  set S' := cnegNegSet β ε N with hS'
  set W := csampW β ε N
  set word : ℕ → List ℕ := fun r => clocWord β v (r * W) W
  set nword : ℕ → List ℕ := fun r => cnegNegWord β v r W
  set cw := fun a => cnegCentWord β ε N (v + (τ a : ℝ))
  set ret : ℂ := if i = g₀ then cxfcmPEntry Fr ε N F.ent v else 1
  have hdisc : ∏ r ∈ S, F.disc r (word r) =
      ∑ x : S → Bool, ∏ r : S, (1 / 2 : ℂ) * cloc_um (x r) (F.disc r (word r)) := by
    rw [← Finset.prod_coe_sort]; exact cneg_prod_um _
  have hndisc : ∏ r ∈ S', F.ndisc r (nword r) =
      ∑ x : S' → Bool, ∏ r : S', (1 / 2 : ℂ) * cloc_um (x r) (F.ndisc r (nword r)) := by
    rw [← Finset.prod_coe_sort]; exact cneg_prod_um _
  have hcent : F.cent cw = ∑ b : Bool, (1 / 2 : ℂ) * cloc_um b (F.cent cw) := by
    rw [Fintype.sum_bool]; exact cloc_um_avg _
  have hval : cxfcmPLowerValue Fr g₀ ε N τ i F v = (∏ r ∈ S, F.disc r (word r)) *
      (∏ r ∈ S', F.ndisc r (nword r)) * F.cent cw * ret := rfl
  have hbr : ∀ x y b, cxfcmPLowerValue Fr g₀ ε N τ i (cxfnwBranch S S' F (x, y, b)) v =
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
theorem cxfnwP_lowerElim_of_unit (h : CXFnwPLowerElimUnitStatement β) :
    CXFnwPLowerElimStatement β := by
  classical
  intro St _ _ Nm Fr
  obtain ⟨ε₀, hε₀, H⟩ := h St Nm Fr
  refine ⟨ε₀, hε₀, fun ε hε hε' ng hng g₀ Cp _ _ grp κ₀ hκ₀ nτ τ mb Cdom C₁ CF => ?_⟩
  obtain ⟨C, c₁, N₀, hc₁, H'⟩ := H ε hε hε' ng hng g₀ Cp grp κ₀ hκ₀ nτ τ mb Cdom C₁ CF
  refine ⟨C, c₁, N₀, hc₁, fun N hN Ω _ mass vel arg hyp F hF hok E₀ hE₀ hcen => ?_⟩
  let Sκ : Cp → Finset ℕ := fun κ => clocDiscSet β g₀ ε N (grp κ)
  let S' : Finset ℕ := cnegNegSet β ε N
  let E : Type := (κ : Cp) → (Sκ κ → Bool) × (S' → Bool) × Bool
  let wκ : Cp → ℝ := fun κ => (1 / 2 : ℝ) ^ ((Sκ κ).card + S'.card + 1)
  let w : ℝ := ∏ κ, wκ κ
  let Fe : E → Cp → CXFnwFactors nτ St := fun e κ => cxfnwBranch (Sκ κ) S' (F κ) (e κ)
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun κ _ => by positivity
  have hwsum : ∑ _e : E, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [E, w, wκ, Fintype.card_pi, Fintype.card_prod, Fintype.card_bool]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun κ _ => ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, one_div, inv_pow]
    have h2 : (2 : ℝ) ^ (Sκ κ).card * (2 ^ S'.card * 2) = 2 ^ ((Sκ κ).card + S'.card + 1) := by
      ring
    rw [h2, mul_inv_cancel₀ (by positivity)]
  have hexp : ∀ ω t, ∏ κ, cxfcmPLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg ω κ t) =
      ∑ e : E, (w : ℂ) * ∏ κ, cxfcmPLowerValue Fr g₀ ε N τ (grp κ) (Fe e κ) (arg ω κ t) := by
    intro ω t
    simp_rw [cxfnwP_lowerValue_branches Fr g₀ ε N τ (grp _) (F _) (arg ω _ t)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [w, wκ]
    push_cast
    rfl
  have hω : ∀ ω, ‖cupMean (csampT β ε N) fun t =>
      ∏ κ, cxfcmPLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg ω κ t)‖ ≤
      ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
        ∏ κ, cxfcmPLowerValue Fr g₀ ε N τ (grp κ) (Fe e κ) (arg ω κ t)‖ := by
    intro ω
    simp_rw [hexp ω, cloc_cupMean_sum, cloc_cupMean_const_mul]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hbound : ∀ e : E, cxfnwPLowerMean Fr g₀ ε N τ grp (Fe e) mass arg ≤
      C * csampQ β ε N ^ (-c₁) := fun e =>
    H' N hN Ω mass vel arg hyp (Fe e) (fun κ => cxfnwBranch_unit _ _ (hF κ) _) hok E₀ hE₀ hcen
  calc cxfnwPLowerMean Fr g₀ ε N τ grp F mass arg
      ≤ ∑ ω, mass ω * ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
          ∏ κ, cxfcmPLowerValue Fr g₀ ε N τ (grp κ) (Fe e κ) (arg ω κ t)‖ :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (hyp.pos.mass_nonneg ω)
    _ = ∑ e : E, w * cxfnwPLowerMean Fr g₀ ε N τ grp (Fe e) mass arg := by
        unfold cxfnwPLowerMean
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ ∑ _e : E, w * (C * csampQ β ε N ^ (-c₁)) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hbound e) hw0
    _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul]


/-- Paper: c:pisot-lower-elimination, case (B), "if a retained centred automaton entry is
used", at the positive retained window `[K, K+W)`, with Barge's weak finiteness as the only
hypothesis (`c:matrix-cube` is `cmat_cube_theorem`). -/
theorem cxfnwP_lowerElim_theorem : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)],
    IsPisot β → (∀ m : ℤ, β ≠ m) → CXFnwPLowerElimStatement β := by
  intro hW β _ hP hβ
  exact cxfnwP_lowerElim_of_unit (cxfnwP_lowerElim_unit hW hP (fun n h => hβ n h.symm)
    (cfloc_can_of_theorem cmat_cube_theorem hW β hP hβ))

/-! ### The upper tree -/

section Tree

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

theorem cxfnwP_lowerValue_conj (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (i : Fin ng) (F : CXFnwFactors nτ Q) (v : ℝ) :
    conj (cxfcmPLowerValue Fr g₀ ε N τ i F v) =
      cxfcmPLowerValue Fr g₀ ε N τ i (cxfnwConjF F) v := by
  unfold cxfcmPLowerValue cxfnwConjF
  simp only [map_mul, map_prod]
  congr 1
  split_ifs
  · unfold cxfcmPEntry
    rw [Complex.conj_ofReal]
  · simp

theorem cxfnwP_lowerValue_vertex (Fr : PisotFrame Nm β) {ng nτ A : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (i : Fin ng) (σ : Fin A → Bool) (F : CXFnwFactors nτ Q) (v : ℝ) :
    cupConj σ (cxfcmPLowerValue Fr g₀ ε N τ i F v) =
      cxfcmPLowerValue Fr g₀ ε N τ i (cxfnwVertexF σ F) v := by
  unfold cupConj cxfnwVertexF
  split_ifs
  · exact cxfnwP_lowerValue_conj Fr g₀ ε N τ i F v
  · rfl

theorem cxfnwP_lowerValue_norm_le (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (i : Fin ng) {F : CXFnwFactors nτ Q} (hF : F.Bounded) (v : ℝ) :
    ‖cxfcmPLowerValue Fr g₀ ε N τ i F v‖ ≤ 1 := by
  unfold cxfcmPLowerValue
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖∏ r ∈ clocDiscSet β g₀ ε N i,
      F.disc r (clocWord β v (r * csampW β ε N) (csampW β ε N))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hF.1 _ _)
  have h1' : ‖∏ r ∈ cnegNegSet β ε N,
      F.ndisc r (cnegNegWord β v r (csampW β ε N))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hF.2.1 _ _)
  have h3 : ‖(if i = g₀ then cxfcmPEntry Fr ε N F.ent v else 1)‖ ≤ 1 := by
    split_ifs
    · exact cxfnwP_entry_norm_le Fr ε N _ _
    · simp
  have h2 := hF.2.2 (fun a => cnegCentWord β ε N (v + (τ a : ℝ)))
  have := mul_le_mul (mul_le_mul (mul_le_mul h1 h1' (norm_nonneg _) zero_le_one) h2
    (norm_nonneg _) (by norm_num)) h3 (norm_nonneg _) (by norm_num)
  simpa using this

section Omega

variable {sh : CSampLocalShape β} (data : CSampLocalData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι))
  (p : Fin data.count → Prop) [DecidablePred p]

/-- The integrated lower mean of the vertex copies is the integrated lower mean of the
histories. -/
theorem cxfnwP_lowerMean_eq (Fr : PisotFrame Nm β) (ε N : ℝ) {nτ : ℕ} (τ : Fin nτ → ℕ)
    (F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q) :
    cxfnwPLowerMean Fr sh.g₀ ε N τ (fun κ : clocCp A sh => κ.2.1)
        (fun κ => cxfnwVertexF κ.1 (F κ.2.1 κ.2.2)) (clocΩmass data B hist p)
        (clocΩarg data B hist) =
      ∑ ι, (if p ι then data.mass ι else 0) * (hist ι).mean (fun b pairs =>
        cupLowerMean (csampT β ε N) (data.datum ι).step (data.datum ι).P
          (fun i j => cxfcmPLowerValue Fr sh.g₀ ε N τ i (F i j))
          ((hist ι).point b pairs)) := by
  unfold cxfnwPLowerMean
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← clocΩmass_sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold cupLowerMean
  congr 2
  funext t
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [cloc_cupConj_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cloc_cupConj_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [cxfnwP_lowerValue_vertex]
  rfl

end Omega

end Tree

end GelfondSarnak.PisotNumeration
