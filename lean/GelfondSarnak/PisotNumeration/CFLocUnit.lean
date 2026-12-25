import GelfondSarnak.PisotNumeration.CFLocElim

/-!
# The centred lower elimination for bounded factors

Paper, c:pisot-lower-elimination (proof, first paragraph), centred finite-state case: "First
apply the pointwise two-term unit-modulus decomposition … to every discarded function, including
the central function of words and the integer remainder. Each branch is a function of exactly
the same complete readout; retained functions are unchanged."

* `cflocBranch`: the branches (the retained entry is unchanged);
* `cfloc_lowerElim_of_unit`: the unit-modulus case implies `CFLocLowerElimStatement`;
* `cfloc_lowerElim`: Paper, c:pisot-lower-elimination, centred finite-state case, from
  Barge's weak finiteness and c:matrix-cube.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata
open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-! ### Branches -/

/-- The branch `e` of a centred factor: unit-modulus branches of the discarded functions of the
windows `r ∈ S` and of the central function; the retained entry is unchanged. -/
def cflocBranch {nτ : ℕ} (S : Finset ℕ) (F : CFLocFactors nτ Q) (e : (S → Bool) × Bool) :
    CFLocFactors nτ Q :=
  ⟨(clocBranch S F.sc e).disc, (clocBranch S F.sc e).cent, F.ent⟩

theorem cflocBranch_sc {nτ : ℕ} (S : Finset ℕ) (F : CFLocFactors nτ Q) (e : (S → Bool) × Bool) :
    (cflocBranch S F e).sc = clocBranch S F.sc e := rfl

theorem cflocBranch_unit {nτ : ℕ} (S : Finset ℕ) {F : CFLocFactors nτ Q} (hF : F.Bounded)
    (e : (S → Bool) × Bool) : (cflocBranch S F e).Unit :=
  clocBranch_unit S (F := F.sc) hF e

/-- The centred lower value is the average of the values of its branches. -/
theorem cfloc_lowerValue_branches (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng)
    (ε N : ℝ) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) (F : CFLocFactors nτ Q) (v : ℝ) :
    cflocLowerValue c Fr g₀ ε N τ D₁ L i F v =
      ∑ e : (clocDiscSet β g₀ ε N i → Bool) × Bool,
        (1 / 2 : ℂ) ^ ((clocDiscSet β g₀ ε N i).card + 1) *
          cflocLowerValue c Fr g₀ ε N τ D₁ L i (cflocBranch (clocDiscSet β g₀ ε N i) F e) v := by
  rw [cfloc_lowerValue_eq, cloc_lowerValue_branches, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cfloc_lowerValue_eq, cflocBranch_sc]
  simp only [cflocBranch]
  ring

variable (β) in
/-- Paper, c:pisot-lower-elimination (proof, first paragraph), centred finite-state case: the
unit-modulus case implies the statement for bounded factors. -/
theorem cfloc_lowerElim_of_unit (h : CFLocLowerElimUnitStatement β) :
    CFLocLowerElimStatement β := by
  classical
  intro c hc St _ _ Nm Fr
  obtain ⟨ε₀, hε₀, H⟩ := h c hc St Nm Fr
  refine ⟨ε₀, hε₀, fun ε hε hε' ng hng g₀ Cp _ _ grp κ₀ hκ₀ nτ τ D₁ hD₁ hD₁c mb Cdom C₁ CF => ?_⟩
  obtain ⟨C, c₁, N₀, hc₁, H'⟩ := H ε hε hε' ng hng g₀ Cp grp κ₀ hκ₀ nτ τ D₁ hD₁ hD₁c mb Cdom C₁ CF
  refine ⟨C, c₁, N₀, hc₁, fun N hN L hL Ω _ mass vel arg hyp F hF hok E₀ hE₀ hcen => ?_⟩
  -- the sign space and the branches
  let Sκ : Cp → Finset ℕ := fun κ => clocDiscSet β g₀ ε N (grp κ)
  let E : Type := (κ : Cp) → (Sκ κ → Bool) × Bool
  let wκ : Cp → ℝ := fun κ => (1 / 2 : ℝ) ^ ((Sκ κ).card + 1)
  let w : ℝ := ∏ κ, wκ κ
  let Fe : E → Cp → CFLocFactors nτ St := fun e κ => cflocBranch (Sκ κ) (F κ) (e κ)
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun κ _ => by positivity
  have hwsum : ∑ _e : E, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [E, w, wκ, Fintype.card_pi, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun κ _ => ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_succ, ← mul_pow]
    norm_num
  have hexp : ∀ ω t, ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (F κ) (arg ω κ t) =
      ∑ e : E, (w : ℂ) * ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (Fe e κ)
        (arg ω κ t) := by
    intro ω t
    simp_rw [cfloc_lowerValue_branches c Fr g₀ ε N τ D₁ L (grp _) (F _) (arg ω _ t)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [w, wκ]
    push_cast
    rfl
  have hω : ∀ ω, ‖cupMean (csampT β ε N) fun t =>
      ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (F κ) (arg ω κ t)‖ ≤
      ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
        ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (Fe e κ) (arg ω κ t)‖ := by
    intro ω
    simp_rw [hexp ω, cloc_cupMean_sum, cloc_cupMean_const_mul]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hbound : ∀ e : E, cflocLowerMean c Fr g₀ ε N τ D₁ L grp (Fe e) mass arg ≤
      C * csampQ β ε N ^ (-c₁) := fun e =>
    H' N hN L hL Ω mass vel arg hyp (Fe e) (fun κ => cflocBranch_unit _ (hF κ) _)
      (fun κ hκ => hok κ hκ) E₀ hE₀ hcen
  calc cflocLowerMean c Fr g₀ ε N τ D₁ L grp F mass arg
      ≤ ∑ ω, mass ω * ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
          ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (Fe e κ) (arg ω κ t)‖ :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (hyp.mass_nonneg ω)
    _ = ∑ e : E, w * cflocLowerMean c Fr g₀ ε N τ D₁ L grp (Fe e) mass arg := by
        unfold cflocLowerMean
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ ∑ _e : E, w * (C * csampQ β ε N ^ (-c₁)) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hbound e) hw0
    _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul]

/-- Paper: c:pisot-lower-elimination, case (P), centred finite-state case, from Barge's weak
finiteness and c:matrix-cube (canonical form). -/
theorem cfloc_lowerElim (hW : WeakFiniteness) (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    (hcan : CMatCubeStatementCan β) : CFLocLowerElimStatement β :=
  cfloc_lowerElim_of_unit β (cfloc_lowerElim_unit hW hP hint hcan)

end GelfondSarnak.PisotNumeration
