import GelfondSarnak.PisotNumeration.CUpUnitModulus
import GelfondSarnak.PisotNumeration.CUpTCube
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Reduction to unit-modulus upper factors

Paper: c:upper-tree. Every upper factor of modulus at most one is the average of two
unit-modulus grid functions of the same denominator; the original mean is the average of the
`2^{|ι| |S|}` branch means, and Jensen reduces the main inequality to unit-modulus factors with
the same history.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

/-- A product of bounded values over a finite type is the average of its unit branches. -/
theorem cupT_prod_branch_average {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → ℂ) :
    ∏ k, z k = (2 : ℂ)⁻¹ ^ Fintype.card κ * ∑ ε : κ → Bool, ∏ k, cupUnitBranch (ε k) (z k) := by
  have h : ∀ k, z k = (2 : ℂ)⁻¹ * ∑ b : Bool, cupUnitBranch b (z k) := by
    intro k
    rw [Fintype.sum_bool]
    conv_lhs => rw [cupUnitBranch_average (z k)]
    ring
  calc ∏ k, z k = ∏ k, ((2 : ℂ)⁻¹ * ∑ b : Bool, cupUnitBranch b (z k)) :=
        Finset.prod_congr rfl (fun k _ => h k)
    _ = (2 : ℂ)⁻¹ ^ Fintype.card κ * ∏ k, ∑ b : Bool, cupUnitBranch b (z k) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ = _ := by rw [Finset.prod_univ_sum]; rfl

theorem cupT_cupMean_smul_sum {α : Type*} [Fintype α] (M : ℕ) (c : ℂ) (g : α → ℤ → ℂ) :
    cupMean M (fun x => c * ∑ a, g a x) = c * ∑ a, cupMean M (g a) := by
  unfold cupMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => by ring))

/-- Jensen over the branches of a finite type. -/
theorem cupT_branch_jensen {κ : Type*} [Fintype κ] [DecidableEq κ] (M : (κ → Bool) → ℂ) (n : ℕ) :
    ‖(2 : ℂ)⁻¹ ^ Fintype.card κ * ∑ ε, M ε‖ ^ n ≤
      ((2 : ℝ)⁻¹ ^ Fintype.card κ) * ∑ ε, ‖M ε‖ ^ n := by
  have hw : ∀ ε ∈ (Finset.univ : Finset (κ → Bool)), (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ Fintype.card κ :=
    fun _ _ => by positivity
  have hw1 : ∑ _ε : κ → Bool, (2 : ℝ)⁻¹ ^ Fintype.card κ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
    (fun _ => (2 : ℝ)⁻¹ ^ Fintype.card κ) (fun ε => ‖M ε‖) hw hw1 (fun _ _ => norm_nonneg _) n
  have htri : ‖(2 : ℂ)⁻¹ ^ Fintype.card κ * ∑ ε, M ε‖ ≤
      ∑ ε, (2 : ℝ)⁻¹ ^ Fintype.card κ * ‖M ε‖ := by
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  calc ‖(2 : ℂ)⁻¹ ^ Fintype.card κ * ∑ ε, M ε‖ ^ n
      ≤ (∑ ε, (2 : ℝ)⁻¹ ^ Fintype.card κ * ‖M ε‖) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) htri n
    _ ≤ ∑ ε, (2 : ℝ)⁻¹ ^ Fintype.card κ * ‖M ε‖ ^ n := hj
    _ = ((2 : ℝ)⁻¹ ^ Fintype.card κ) * ∑ ε, ‖M ε‖ ^ n := by rw [Finset.mul_sum]

/-- Paper: c:upper-tree, the reduction to unit-modulus upper factors: a bound for the
`n`-th power of every branch mean bounds the `n`-th power of the original mean. -/
theorem cupT_unit_reduction {ι : Type} [Fintype ι] {ng nS d : ℕ} (N2 T dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ) (grp : ι → Fin ng)
    (v : ι → Fin d → ℝ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ)
    (Fl : Fin ng → Fin nS → ℝ → ℂ) (n : ℕ) (bound : ℝ)
    (h : ∀ ε : ι × Fin nS → Bool, ‖cupOriginalMean N2 T dst tw P grp v
      (fun b j y => cupUnitBranch (ε (b, j)) (f b j y)) Fl‖ ^ n ≤ bound) :
    ‖cupOriginalMean N2 T dst tw P grp v f Fl‖ ^ n ≤ bound := by
  have hexp : cupOriginalMean N2 T dst tw P grp v f Fl =
      (2 : ℂ)⁻¹ ^ Fintype.card (ι × Fin nS) * ∑ ε : ι × Fin nS → Bool,
        cupOriginalMean N2 T dst tw P grp v
          (fun b j y => cupUnitBranch (ε (b, j)) (f b j y)) Fl := by
    unfold cupOriginalMean
    rw [← cupT_cupMean_smul_sum]
    congr 1; funext x
    rw [← cupT_cupMean_smul_sum]
    congr 1; funext t
    have hp : ∀ g : ι → Fin nS → (Fin d → ℝ) → ℂ,
        ∏ b, ∏ j, g b j (fun m => (P (grp b) j).eval ((x : ℝ) + dst * t) * v b m) =
        ∏ k : ι × Fin nS, g k.1 k.2 (fun m => (P (grp k.1) k.2).eval ((x : ℝ) + dst * t) *
          v k.1 m) := fun g => (Fintype.prod_prod_type (fun k : ι × Fin nS => g k.1 k.2
            (fun m => (P (grp k.1) k.2).eval ((x : ℝ) + dst * t) * v k.1 m))).symm
    rw [hp f, cupT_prod_branch_average (fun k : ι × Fin nS => f k.1 k.2
      (fun m => (P (grp k.1) k.2).eval ((x : ℝ) + dst * t) * v k.1 m))]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    rw [hp (fun b j y => cupUnitBranch (ε (b, j)) (f b j y))]
    exact mul_left_comm _ _ _
  rw [hexp]
  refine (cupT_branch_jensen _ n).trans ?_
  have hsum : ∑ ε : ι × Fin nS → Bool, ‖cupOriginalMean N2 T dst tw P grp v
      (fun b j y => cupUnitBranch (ε (b, j)) (f b j y)) Fl‖ ^ n ≤
      ∑ _ε : ι × Fin nS → Bool, bound := Finset.sum_le_sum (fun ε _ => h ε)
  have hcard : ((2 : ℝ)⁻¹ ^ Fintype.card (ι × Fin nS)) *
      ∑ _ε : ι × Fin nS → Bool, bound = bound := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, ← mul_pow]; norm_num
  calc _ ≤ ((2 : ℝ)⁻¹ ^ Fintype.card (ι × Fin nS)) * ∑ _ε : ι × Fin nS → Bool, bound :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = bound := hcard

end GelfondSarnak.PisotNumeration
