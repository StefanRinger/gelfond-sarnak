import GelfondSarnak.PisotNumeration.CQLocLocal
import GelfondSarnak.PisotNumeration.CLocUnit

/-!
# Paired lower elimination: reduction to unit-modulus factors

Paper, proof of Lemma `c:pisot-lower-elimination` (first paragraph), in the paired form used
by Proposition `c:quadratic-local`: "First apply the pointwise two-term unit-modulus
decomposition … to every discarded function, including the central function of words. Each
branch is a function of exactly the same complete readout; retained functions are unchanged.
… It therefore suffices to treat unit-modulus discarded factors."

* `CQLocFactors.Unit`, `cqlowBranch`, `cqlow_lowerValue_branches`;
* `CQLowLowerElimUnitStatement`: `CQLocLowerElimStatement` for unit-modulus factors;
* `cqlow_lowerElim_of_unit`: the unit-modulus case implies `CQLocLowerElimStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paired lower factors of modulus one (discarded and central functions). -/
def CQLocFactors.Unit (F : CQLocFactors) : Prop :=
  (∀ r w w', ‖F.disc r w w'‖ = 1) ∧ ∀ w, ‖F.cent w‖ = 1

open Classical in
/-- The branch `e` of the paired factors: unit-modulus branches of the discarded functions of
the windows `r ∈ S` and of the central function. -/
def cqlowBranch (S : Finset ℕ) (F : CQLocFactors) (e : (S → Bool) × Bool) : CQLocFactors where
  disc := fun r w w' => if h : r ∈ S then cloc_um (e.1 ⟨r, h⟩) (F.disc r w w') else 1
  cent := fun w => cloc_um e.2 (F.cent w)
  θ := F.θ

theorem cqlowBranch_unit (S : Finset ℕ) {F : CQLocFactors} (hF : F.Bounded)
    (e : (S → Bool) × Bool) : (cqlowBranch S F e).Unit := by
  refine ⟨fun r w w' => ?_, fun w => cloc_norm_um _ (hF.2 w)⟩
  simp only [cqlowBranch]
  split_ifs
  · exact cloc_norm_um _ (hF.1 r w w')
  · simp

/-- The paired lower value is the average of the values of its branches. -/
theorem cqlow_lowerValue_branches {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng)
    (F : CQLocFactors) (v : ℝ) :
    cqlocLowerValue β g₀ ε N i F v =
      ∑ e : (clocDiscSet β g₀ ε N i → Bool) × Bool,
        (1 / 2 : ℂ) ^ ((clocDiscSet β g₀ ε N i).card + 1) *
          cqlocLowerValue β g₀ ε N i (cqlowBranch (clocDiscSet β g₀ ε N i) F e) v := by
  classical
  set S := clocDiscSet β g₀ ε N i with hS
  set W := csampW β ε N
  set word : ℕ → List ℕ := fun r => clocWord β v (r * W) W
  set mir : ℕ → List ℕ := fun r => cqlocMirWord β v r W
  set cw := cqlocCentWord β ε N v
  set ret : ℂ := if i = g₀ then
      eR (F.θ * (((clocWord β v (csampK β ε N + W) W).sum : ℝ) +
        ((cqlocMirWord β v ((csampK β ε N + W) / W) W).sum : ℝ)))
    else 1
  have hdisc : ∏ r ∈ S, F.disc r (word r) (mir r) =
      ∑ x : S → Bool, ∏ r : S, (1 / 2 : ℂ) * cloc_um (x r) (F.disc r (word r) (mir r)) := by
    rw [← Finset.prod_coe_sort, ← Fintype.prod_sum
      (fun (r : S) (b : Bool) => (1 / 2 : ℂ) * cloc_um b (F.disc r (word r) (mir r)))]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    exact cloc_um_avg _
  have hcent : F.cent cw = ∑ b : Bool, (1 / 2 : ℂ) * cloc_um b (F.cent cw) := by
    rw [Fintype.sum_bool]; exact cloc_um_avg _
  have hval : cqlocLowerValue β g₀ ε N i F v = (∏ r ∈ S, F.disc r (word r) (mir r)) *
      F.cent cw * ret := rfl
  rw [hval, hdisc, hcent, Finset.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hbr : cqlocLowerValue β g₀ ε N i (cqlowBranch S F (x, b)) v =
      (∏ r : S, cloc_um (x r) (F.disc r (word r) (mir r))) * cloc_um b (F.cent cw) * ret := by
    show (∏ r ∈ S, (cqlowBranch S F (x, b)).disc r (word r) (mir r)) *
      (cqlowBranch S F (x, b)).cent cw * ret = _
    congr 2
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [cqlowBranch, r.2, dite_true]
  rw [hbr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    pow_succ]
  ring

variable (β)

/-- `CQLocLowerElimStatement` for discarded and central factors of modulus one. -/
def CQLowLowerElimUnitStatement : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (ng : ℕ), (ng = 1 ∨ ng = 2) → ∀ (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
      (grp : Cp → Fin ng) (κ₀ : Cp), grp κ₀ = g₀ →
    ∀ (massBound Cdom C₁ CF : ℝ),
      ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ)
          (arg : Ω → Cp → ℤ → ℝ),
          CLocLowerHyp (1 : Fld β) g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg →
          ∀ F : Cp → CQLocFactors, (∀ κ, (F κ).Unit) →
            cqlocLowerMean β g₀ ε N grp F mass arg ≤
              C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2))

variable {β}

/-- Paper, c:pisot-lower-elimination (proof, first paragraph), paired form: the unit-modulus
case implies the statement for bounded factors. -/
theorem cqlow_lowerElim_of_unit (h : CQLowLowerElimUnitStatement β) :
    CQLocLowerElimStatement β := by
  classical
  obtain ⟨ε₀, hε₀, H⟩ := h
  refine ⟨ε₀, hε₀, fun ε hε hε' ng hng g₀ Cp _ _ grp κ₀ hκ₀ mb Cdom C₁ CF => ?_⟩
  obtain ⟨C, c₁, N₀, hc₁, H'⟩ := H ε hε hε' ng hng g₀ Cp grp κ₀ hκ₀ mb Cdom C₁ CF
  refine ⟨C, c₁, N₀, hc₁, fun N hN Ω _ mass vel arg hyp F hF => ?_⟩
  let Sκ : Cp → Finset ℕ := fun κ => clocDiscSet β g₀ ε N (grp κ)
  let E : Type := (κ : Cp) → (Sκ κ → Bool) × Bool
  let wκ : Cp → ℝ := fun κ => (1 / 2 : ℝ) ^ ((Sκ κ).card + 1)
  let w : ℝ := ∏ κ, wκ κ
  let Fe : E → Cp → CQLocFactors := fun e κ => cqlowBranch (Sκ κ) (F κ) (e κ)
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun κ _ => by positivity
  have hwsum : ∑ _e : E, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [E, w, wκ, Fintype.card_pi, Fintype.card_prod, Fintype.card_bool]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun κ _ => ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_succ, ← mul_pow]
    norm_num
  have hexp : ∀ ω t, ∏ κ, cqlocLowerValue β g₀ ε N (grp κ) (F κ) (arg ω κ t) =
      ∑ e : E, (w : ℂ) * ∏ κ, cqlocLowerValue β g₀ ε N (grp κ) (Fe e κ) (arg ω κ t) := by
    intro ω t
    simp_rw [cqlow_lowerValue_branches g₀ ε N (grp _) (F _) (arg ω _ t)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [w, wκ]
    push_cast
    rfl
  have hω : ∀ ω, ‖cupMean (csampT β ε N) fun t =>
      ∏ κ, cqlocLowerValue β g₀ ε N (grp κ) (F κ) (arg ω κ t)‖ ≤
      ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
        ∏ κ, cqlocLowerValue β g₀ ε N (grp κ) (Fe e κ) (arg ω κ t)‖ := by
    intro ω
    simp_rw [hexp ω, cloc_cupMean_sum, cloc_cupMean_const_mul]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hbound : ∀ e : E, cqlocLowerMean β g₀ ε N grp (Fe e) mass arg ≤
      C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2)) := fun e =>
    H' N hN Ω mass vel arg hyp (Fe e) fun κ => cqlowBranch_unit _ (hF κ) _
  calc cqlocLowerMean β g₀ ε N grp F mass arg
      ≤ ∑ ω, mass ω * ∑ e : E, w * ‖cupMean (csampT β ε N) fun t =>
          ∏ κ, cqlocLowerValue β g₀ ε N (grp κ) (Fe e κ) (arg ω κ t)‖ :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (hyp.mass_nonneg ω)
    _ = ∑ e : E, w * cqlocLowerMean β g₀ ε N grp (Fe e) mass arg := by
        unfold cqlocLowerMean
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ ∑ _e : E, w * (C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2))) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hbound e) hw0
    _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul]

end GelfondSarnak.PisotNumeration
