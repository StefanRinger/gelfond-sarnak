import GelfondSarnak.PisotNumeration.COstLBoundU
import GelfondSarnak.PisotNumeration.CLocUnit
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Ostrowski local estimate: the lower bound `c:ostrowski-lower-bound`

The reduction of bounded discarded factors to factors of modulus one: every `z` with `|z| ≤ 1` is
the average of two unit-modulus numbers (`cloc_um`), so the product of the discarded factors is
the average of `2^{|X|}` products of unit-modulus factors; Jensen's inequality for `x ↦ x^{2^J}`
and the unit case `costl_lowerBound_unit` give `COstLowerBoundStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak

/-- The branch `β` of the discarded factors of the copies. -/
def costlBranch (H : ℕ) {Cp : Type} (F : Cp → COstLFactors) (β : Cp × Fin (H + 1) → Bool)
    (κ : Cp) : COstLFactors where
  disc := fun r w => if hr : r < H + 1 then cloc_um (β (κ, ⟨r, hr⟩)) ((F κ).disc r w) else 1
  θ := (F κ).θ

lemma costl_branch_unit (H : ℕ) {Cp : Type} {F : Cp → COstLFactors} (hF : ∀ κ, (F κ).Bounded)
    (β : Cp × Fin (H + 1) → Bool) (κ : Cp) (r : ℕ) (w : List ℕ) :
    ‖(costlBranch H F β κ).disc r w‖ = 1 := by
  simp only [costlBranch]
  split_ifs
  · exact cloc_norm_um _ (hF κ r w)
  · simp

/-- A product over `S ⊆ [0, H]` as a product over `Fin (H + 1)`. -/
lemma costl_prod_fin {H : ℕ} {S : Finset ℕ} (hS : S ⊆ range (H + 1)) (f : ℕ → ℂ) :
    ∏ r ∈ S, f r = ∏ i : Fin (H + 1), (if (i : ℕ) ∈ S then f i else 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i ∈ S then f i else 1) (H + 1), prod_ite_mem,
    inter_eq_right.2 hS]

/-- Paper, c:ostrowski-local (proof): the branch expansion of the discarded factors. -/
lemma costl_branch_expand {ng : ℕ} (g₀ : Fin ng) (ε : ℝ) {Cp : Type} [Fintype Cp]
    [DecidableEq Cp] (grp : Cp → Fin ng) (d : Cp → ℕ → ℂ) :
    ∏ κ, ∏ r ∈ costlDisc g₀ ε (grp κ), d κ r =
      ∑ β : Cp × Fin (costlH ε + 1) → Bool, (1 / 2 : ℂ) ^ Fintype.card (Cp × Fin (costlH ε + 1)) *
        ∏ κ, ∏ r ∈ costlDisc g₀ ε (grp κ),
          (if hr : r < costlH ε + 1 then cloc_um (β (κ, ⟨r, hr⟩)) (d κ r) else 1) := by
  classical
  set H := costlH ε
  have hS : ∀ κ, costlDisc g₀ ε (grp κ) ⊆ range (H + 1) := by
    intro κ r hr
    unfold costlDisc at hr
    have := (mem_Icc.1 (mem_filter.1 hr).1).2
    exact mem_range.2 (by omega)
  have hconv : ∀ (f : Cp → ℕ → ℂ), ∏ κ, ∏ r ∈ costlDisc g₀ ε (grp κ), f κ r =
      ∏ x : Cp × Fin (H + 1), (if (x.2 : ℕ) ∈ costlDisc g₀ ε (grp x.1) then f x.1 x.2 else 1) := by
    intro f
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun κ _ => costl_prod_fin (hS κ) (f κ)
  rw [hconv]
  have hsplit : ∀ x : Cp × Fin (H + 1),
      (if (x.2 : ℕ) ∈ costlDisc g₀ ε (grp x.1) then d x.1 x.2 else 1) =
        ∑ b : Bool, (1 / 2 : ℂ) * (if (x.2 : ℕ) ∈ costlDisc g₀ ε (grp x.1) then
          cloc_um b (d x.1 x.2) else 1) := by
    intro x
    rw [Fintype.sum_bool]
    split_ifs
    · exact cloc_um_avg _
    · ring
  simp_rw [hsplit]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [prod_mul_distrib, prod_const, card_univ, hconv]
  congr 1
  refine prod_congr rfl fun x _ => ?_
  have hlt : (x.2 : ℕ) < H + 1 := x.2.isLt
  simp only [dif_pos hlt]

/-- Paper, c:ostrowski-lower-bound. -/
theorem costl_lowerBound : COstLowerBoundStatement := by
  intro a A hb ε hε0 hε1 ng g₀ Cp _ _ grp κ₀
  obtain ⟨C, N₀, hC⟩ := costl_lowerBound_unit a A hb ε hε0 hε1 ng g₀ Cp grp κ₀
  refine ⟨C, N₀, fun N hN vel arg hDT haff F hF r _ e he hg hs _ σ hσ1 hσ2 => ?_⟩
  classical
  set H := costlH ε
  set X := Cp × Fin (H + 1)
  set w : ℝ := (1 / 2 : ℝ) ^ Fintype.card X with hw
  set 𝒜 := costcCubeA a (costlh a ε N 1) (fun j => (F (e j)).θ)
    (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) (costlJ g₀ ε) with h𝒜
  -- the branch bounds
  have hbr : ∀ β : X → Bool, ‖cupMean (costlT ε N) (fun t =>
      ∏ κ, costlLowerValue a g₀ ε N (grp κ) (costlBranch H F β κ) (arg κ t))‖ ^
        (2 ^ costlJ g₀ ε) ≤ C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) * 𝒜) := fun β =>
    hC N hN vel arg hDT haff (costlBranch H F β) (costl_branch_unit H hF β) r e he hg hs σ hσ1
      hσ2
  -- the expansion
  have hexp : ∀ t : ℤ, ∏ κ, costlLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t) =
      ∑ β : X → Bool, ((w : ℝ) : ℂ) *
        ∏ κ, costlLowerValue a g₀ ε N (grp κ) (costlBranch H F β κ) (arg κ t) := by
    intro t
    simp only [costlLowerValue, prod_mul_distrib]
    rw [costl_branch_expand g₀ ε grp (fun κ r => (F κ).disc r (costlWin a ε N r
      (alpha a * arg κ t))), sum_mul]
    refine sum_congr rfl fun β _ => ?_
    rw [hw]
    push_cast
    rw [mul_assoc]
    rfl
  have hmean : cupMean (costlT ε N) (fun t =>
      ∏ κ, costlLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t)) =
      ∑ β : X → Bool, ((w : ℝ) : ℂ) * cupMean (costlT ε N) (fun t =>
        ∏ κ, costlLowerValue a g₀ ε N (grp κ) (costlBranch H F β κ) (arg κ t)) := by
    simp_rw [hexp]
    rw [cloc_cupMean_sum]
    exact sum_congr rfl fun β _ => cloc_cupMean_const_mul _ _ _
  have hw0 : 0 ≤ w := by positivity
  have hwsum : ∑ _β : X → Bool, w = 1 := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hw]
    push_cast
    rw [← mul_pow]; norm_num
  have hnorm : ‖cupMean (costlT ε N) (fun t =>
      ∏ κ, costlLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t))‖ ≤
      ∑ β : X → Bool, w * ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costlLowerValue a g₀ ε N (grp κ) (costlBranch H F β κ) (arg κ t))‖ := by
    rw [hmean]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun β _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hjen := Real.pow_arith_mean_le_arith_mean_pow (s := (univ : Finset (X → Bool)))
    (fun _ => w) (fun β => ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costlLowerValue a g₀ ε N (grp κ) (costlBranch H F β κ) (arg κ t))‖)
    (fun _ _ => hw0) hwsum (fun _ _ => norm_nonneg _) (2 ^ costlJ g₀ ε)
  calc ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costlLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ costlJ g₀ ε) ≤
      (∑ β : X → Bool, w * ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costlLowerValue a g₀ ε N (grp κ) (costlBranch H F β κ) (arg κ t))‖) ^
          (2 ^ costlJ g₀ ε) := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ ≤ ∑ β : X → Bool, w * ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costlLowerValue a g₀ ε N (grp κ) (costlBranch H F β κ) (arg κ t))‖ ^
          (2 ^ costlJ g₀ ε) := hjen
    _ ≤ ∑ _β : X → Bool, w * (C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) * 𝒜)) :=
        sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hbr β) hw0
    _ = C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) * 𝒜) := by
        rw [← sum_mul, hwsum, one_mul]

end GelfondSarnak.PisotNumeration.COst
