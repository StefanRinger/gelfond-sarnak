import GelfondSarnak.PisotNumeration.COstLSlot

/-!
# Ostrowski local estimate: bookkeeping for the lower bound

The rearrangement of the lower values into the retained factor and the slot factors, the
enumeration of the slots, and elementary facts on the arguments (test 2) and the draws.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak

variable {a : ℕ → ℕ} {A : ℕ}

/-- The slot products: `∏_κ ∏_{r ∈ Disc(grp κ)} f κ r = ∏_{(i,r) slot} ∏_{grp κ = i} f κ r`. -/
lemma costl_prod_slots {ng : ℕ} (g₀ : Fin ng) (ε : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (f : Cp → ℕ → ℂ) :
    ∏ κ, ∏ r ∈ costlDisc g₀ ε (grp κ), f κ r =
      ∏ s ∈ costlSlots g₀ ε, ∏ κ ∈ univ.filter (fun κ => grp κ = s.1), f κ s.2 := by
  classical
  unfold costlDisc costlSlots
  simp_rw [prod_filter]
  rw [prod_product]
  have e1 : ∀ (i : Fin ng) (r : ℕ), (if ¬ (i = g₀ ∧ r = 1) then
      ∏ κ, (if grp κ = i then f κ r else 1) else 1) =
      ∏ κ, (if grp κ = i then (if ¬ (grp κ = g₀ ∧ r = 1) then f κ r else 1) else 1) := by
    intro i r
    by_cases hc : i = g₀ ∧ r = 1
    · rw [if_neg (not_not.2 hc)]
      refine (prod_eq_one fun κ _ => ?_).symm
      by_cases hκ : grp κ = i
      · rw [if_pos hκ, hκ, if_neg (not_not.2 hc)]
      · rw [if_neg hκ]
    · rw [if_pos hc]
      refine Finset.prod_congr rfl fun κ _ => ?_
      by_cases hκ : grp κ = i
      · rw [if_pos hκ, if_pos hκ, hκ, if_pos hc]
      · rw [if_neg hκ, if_neg hκ]
  simp_rw [e1]
  rw [prod_comm]
  conv_rhs => rw [prod_comm]
  refine prod_congr rfl fun r _ => ?_
  conv_rhs => rw [prod_comm]
  refine prod_congr rfl fun κ _ => ?_
  rw [prod_ite_eq, if_pos (mem_univ _)]

/-- The enumeration of the slots by `Fin J`. -/
def costlSlot {ng : ℕ} (g₀ : Fin ng) (ε : ℝ) (j : Fin (costlJ g₀ ε)) : Fin ng × ℕ :=
  ((costlSlots g₀ ε).equivFin.symm j).1

lemma costl_slot_mem {ng : ℕ} (g₀ : Fin ng) (ε : ℝ) (j : Fin (costlJ g₀ ε)) :
    costlSlot g₀ ε j ∈ costlSlots g₀ ε :=
  ((costlSlots g₀ ε).equivFin.symm j).2

lemma costl_slot_props {ng : ℕ} (g₀ : Fin ng) (ε : ℝ) (j : Fin (costlJ g₀ ε)) :
    1 ≤ (costlSlot g₀ ε j).2 ∧ (costlSlot g₀ ε j).2 ≤ costlH ε ∧
      ¬ ((costlSlot g₀ ε j).1 = g₀ ∧ (costlSlot g₀ ε j).2 = 1) := by
  have h := costl_slot_mem g₀ ε j
  unfold costlSlots at h
  obtain ⟨h1, h2⟩ := mem_filter.1 h
  obtain ⟨-, h3⟩ := mem_product.1 h1
  obtain ⟨h4, h5⟩ := mem_Icc.1 h3
  exact ⟨h4, h5, h2⟩

lemma costl_prod_enum {ng : ℕ} (g₀ : Fin ng) (ε : ℝ) (G : Fin ng × ℕ → ℂ) :
    ∏ s ∈ costlSlots g₀ ε, G s = ∏ j : Fin (costlJ g₀ ε), G (costlSlot g₀ ε j) := by
  rw [← prod_coe_sort]
  exact (Equiv.prod_comp (costlSlots g₀ ε).equivFin.symm (fun x => G x.1)).symm

/-- The retained factors, enumerated by `e`. -/
lemma costl_prod_retained {ng : ℕ} {g₀ : Fin ng} {Cp : Type} [Fintype Cp] [DecidableEq Cp]
    {grp : Cp → Fin ng} {r : ℕ} {e : Fin r → Cp} (he : Function.Injective e)
    (hg : ∀ j, grp (e j) = g₀) (hs : ∀ κ, grp κ = g₀ → ∃ j, e j = κ) (f : Cp → ℂ) :
    ∏ κ, (if grp κ = g₀ then f κ else 1) = ∏ j, f (e j) := by
  rw [← prod_filter]
  have himg : univ.filter (fun κ => grp κ = g₀) = univ.image e := by
    ext κ
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => hs κ h, fun ⟨j, hj⟩ => hj ▸ hg j⟩
  rw [himg, prod_image fun x _ y _ h => he h]

lemma costl_lvec_int (h : ℕ) (k : Fin 2) : lvec a h k = (lInt a h k : ℝ) := by
  fin_cases k <;> simp [lvec, lInt]

lemma costl_lvec_le (hb : Bounded a A) (h : ℕ) (k : Fin 2) : |lvec a h k| ≤ q a h := by
  have hq : (qPrev a h : ℝ) ≤ q a h := by exact_mod_cast cost_qPrev_le hb h
  fin_cases k <;> simp [lvec]; exact cost_qPrev_le hb h

/-- Test 2 as a decomposition. -/
lemma costl_affine_split {ε N vel : ℝ} {arg : ℤ → ℝ} (haff : COstLAffine a ε N vel arg) {τ : ℤ}
    (hτ : |(τ : ℝ)| ≤ 3 * (costlT ε N : ℝ)) :
    ∃ (η : ℝ) (k : ℤ), |η| ≤ N ^ (-4 : ℝ) ∧ alpha a * arg τ = alpha a * arg 0 + τ * vel + η + k := by
  obtain ⟨η, k, hη, hk⟩ := costl_distZ_split (haff τ hτ)
  exact ⟨η, k, hη, by linarith⟩

lemma costl_draw_abs {P : ℕ} (pp : Fin P × Fin P) : |((drawDifference pp : ℤ) : ℝ)| ≤ P := by
  rw [costl_drawDifference_cast]
  have h1 := pp.1.isLt
  have h2 := pp.2.isLt
  rw [abs_le]
  constructor
  · have : ((pp.1.val + 1 : ℕ) : ℝ) ≥ 1 := by exact_mod_cast Nat.succ_pos _
    have : ((pp.2.val + 1 : ℕ) : ℝ) ≤ P := by exact_mod_cast h2
    linarith
  · have : ((pp.2.val + 1 : ℕ) : ℝ) ≥ 1 := by exact_mod_cast Nat.succ_pos _
    have : ((pp.1.val + 1 : ℕ) : ℝ) ≤ P := by exact_mod_cast h1
    linarith

lemma costl_draw_sum_abs {J P : ℕ} (w : Fin J → Fin P × Fin P) (ω : Finset (Fin J)) :
    |((∑ i ∈ ω, drawDifference (w i) : ℤ) : ℝ)| ≤ J * P := by
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ ω, |((drawDifference (w i) : ℤ) : ℝ)| ≤ ∑ _i ∈ ω, (P : ℝ) :=
        sum_le_sum fun i _ => costl_draw_abs (w i)
    _ = ω.card * P := by rw [sum_const, nsmul_eq_mul]
    _ ≤ J * P := by
        have : (ω.card : ℝ) ≤ J := by
          have := card_le_univ ω
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg P)

end GelfondSarnak.PisotNumeration.COst
