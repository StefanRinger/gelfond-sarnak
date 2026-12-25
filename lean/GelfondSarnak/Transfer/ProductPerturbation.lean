module

public import GelfondSarnak.Fourier.TentBasic

@[expose] public section

/-! Relative product perturbations with an explicit positive majorant. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- Products retain a common positive coordinate majorant. -/
theorem abs_prod_le_majorant {ι : Type*} (s : Finset ι) (a g : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ i ∈ s, 0 ≤ g i)
    (ha : ∀ i ∈ s, |a i| ≤ C * g i) :
    |∏ i ∈ s, a i| ≤ C ^ s.card * ∏ i ∈ s, g i := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i ∈ s, C * g i := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) ha
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- Paper: b:sp-move.
A genuine telescoping estimate preserves the pointwise product majorant,
so subsequent averaging keeps the original enlarged weight. -/
theorem product_perturbation_bound {ι : Type*} (s : Finset ι) (a b g : ι → ℝ)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hg : ∀ i ∈ s, 0 ≤ g i)
    (ha : ∀ i ∈ s, |a i| ≤ C * g i)
    (hb : ∀ i ∈ s, |b i| ≤ C * g i)
    (hab : ∀ i ∈ s, |a i - b i| ≤ C * ε * g i) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤
      (s.card : ℝ) * C ^ s.card * ε * ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hgi := hg i (Finset.mem_insert_self _ _)
    have hai := ha i (Finset.mem_insert_self _ _)
    have hbi := hb i (Finset.mem_insert_self _ _)
    have habi := hab i (Finset.mem_insert_self _ _)
    have hgs (j : ι) (hj : j ∈ s) := hg j (Finset.mem_insert_of_mem hj)
    have has (j : ι) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    have hbs (j : ι) (hj : j ∈ s) := hb j (Finset.mem_insert_of_mem hj)
    have habs (j : ι) (hj : j ∈ s) := hab j (Finset.mem_insert_of_mem hj)
    have hind := ih hgs has hbs habs
    have hprod := abs_prod_le_majorant s b g hC hgs hbs
    have hpg : 0 ≤ ∏ j ∈ s, g j := Finset.prod_nonneg hgs
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ = |a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) +
          (a i - b i) * ∏ j ∈ s, b j| := by congr 1; ring
      _ ≤ |a i| * |(∏ j ∈ s, a j) - ∏ j ∈ s, b j| +
          |a i - b i| * |∏ j ∈ s, b j| := by
        simpa only [abs_mul] using abs_add_le
          (a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)) ((a i - b i) * ∏ j ∈ s, b j)
      _ ≤ (C * g i) * ((s.card : ℝ) * C ^ s.card * ε * ∏ j ∈ s, g j) +
          (C * ε * g i) * (C ^ s.card * ∏ j ∈ s, g j) := by
        apply add_le_add
        · exact mul_le_mul hai hind (abs_nonneg _) (mul_nonneg hC hgi)
        · exact mul_le_mul habi hprod (abs_nonneg _) (by positivity)
      _ = _ := by ring

end
end GelfondSarnak.Transfer
