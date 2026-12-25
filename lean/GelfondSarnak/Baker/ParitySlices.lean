import GelfondSarnak.Baker.Plan
import LambertDigits.Transcendence.LinearForms.KummerAlgebra

/-!
# Eight parity slices of the coefficients of the three-logarithm auxiliary function

Paper: `cllt:sparse` (Baker core). CW 1977, §4, Step 2, Kummer part
(pp. 189–190), for `n = 3`, `p = 2`. Generalizes
`LambertDigits/Transcendence/LinearForms/ParityIntersection.lean` and the parity
sums of `KummerAlgebra.lean` from four slices (two indices) to eight slices (three
indices `i, j, l`).

Everything here is purely combinatorial: support transition `J → J + 1`, preservation of the
coefficient bound, existence of a nonzero slice and the exact reindexing of weighted sums.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms

/-- Parity class of a triple of indices. -/
abbrev TripleParity := Fin 2 × Fin 2 × Fin 2

/-- The slice of the coefficients with parity class `e`: `c'(t, i, j, l) =
c(t, 2i + e₁, 2j + e₂, 2l + e₃)`, extended by zero outside the original index ranges.
(`cwParitySlice` of `LambertDigits`, three indices.) -/
def tripleParitySlice (P : TripleParameters) (c : TripleCoefficients P) (e : TripleParity) :
    TripleCoefficients P :=
  fun t i j l =>
    if hi : 2 * (i : ℕ) + (e.1 : ℕ) < P.L₁ + 1 then
      if hj : 2 * (j : ℕ) + (e.2.1 : ℕ) < P.L₂ + 1 then
        if hl : 2 * (l : ℕ) + (e.2.2 : ℕ) < P.L₃ + 1 then
          c t ⟨2 * (i : ℕ) + (e.1 : ℕ), hi⟩ ⟨2 * (j : ℕ) + (e.2.1 : ℕ), hj⟩
            ⟨2 * (l : ℕ) + (e.2.2 : ℕ), hl⟩
        else 0
      else 0
    else 0

theorem tripleParitySlice_of_lt (P : TripleParameters) (c : TripleCoefficients P)
    (e : TripleParity) (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1))
    (l : Fin (P.L₃ + 1)) (hi : 2 * (i : ℕ) + (e.1 : ℕ) < P.L₁ + 1)
    (hj : 2 * (j : ℕ) + (e.2.1 : ℕ) < P.L₂ + 1) (hl : 2 * (l : ℕ) + (e.2.2 : ℕ) < P.L₃ + 1) :
    tripleParitySlice P c e t i j l =
      c t ⟨2 * (i : ℕ) + (e.1 : ℕ), hi⟩ ⟨2 * (j : ℕ) + (e.2.1 : ℕ), hj⟩
        ⟨2 * (l : ℕ) + (e.2.2 : ℕ), hl⟩ := by
  unfold tripleParitySlice
  simp only [hi, hj, hl, ↓reduceDIte]

theorem tripleParitySlice_of_not_lt (P : TripleParameters) (c : TripleCoefficients P)
    (e : TripleParity) (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1))
    (l : Fin (P.L₃ + 1))
    (h : ¬ (2 * (i : ℕ) + (e.1 : ℕ) < P.L₁ + 1 ∧ 2 * (j : ℕ) + (e.2.1 : ℕ) < P.L₂ + 1 ∧
      2 * (l : ℕ) + (e.2.2 : ℕ) < P.L₃ + 1)) :
    tripleParitySlice P c e t i j l = 0 := by
  unfold tripleParitySlice
  split_ifs with hi hj hl
  · exact absurd ⟨hi, hj, hl⟩ h
  · rfl
  · rfl
  · rfl

/-- Halving step of the support: `L < i · 2^{J+1}` implies `L < (2i + ε) · 2^J`. -/
theorem triple_support_halving {L J i ε : ℕ} (h : L < i * 2 ^ (J + 1)) :
    L < (2 * i + ε) * 2 ^ J := by
  calc
    L < i * 2 ^ (J + 1) := h
    _ = (2 * i) * 2 ^ J := by rw [pow_succ]; ring
    _ ≤ (2 * i + ε) * 2 ^ J := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- Each slice has the support of the next stage. -/
theorem tripleParitySlice_support (P : TripleParameters) (J : ℕ) (c : TripleCoefficients P)
    (hc : tripleSupport P J c) (e : TripleParity) :
    tripleSupport P (J + 1) (tripleParitySlice P c e) := by
  intro t i j l hijl
  unfold tripleParitySlice
  split_ifs with hi hj hl
  · apply hc
    rcases hijl with h | h | h
    · exact Or.inl (triple_support_halving h)
    · exact Or.inr (Or.inl (triple_support_halving h))
    · exact Or.inr (Or.inr (triple_support_halving h))
  · rfl
  · rfl
  · rfl

theorem tripleParitySlice_coefficient_bound (P : TripleParameters) (c : TripleCoefficients P)
    (K : ℝ) (hK : 0 ≤ K) (hc : tripleCoefficientBound P c K) (e : TripleParity) :
    tripleCoefficientBound P (tripleParitySlice P c e) K := by
  intro t i j l
  unfold tripleParitySlice
  split_ifs with hi hj hl
  · exact hc t _ _ _
  · simpa using hK
  · simpa using hK
  · simpa using hK

/-- Parity class of an index triple. -/
def tripleParityOf {L₁ L₂ L₃ : ℕ} (i : Fin (L₁ + 1)) (j : Fin (L₂ + 1)) (l : Fin (L₃ + 1)) :
    TripleParity :=
  (cwParityIndex (i : ℕ), cwParityIndex (j : ℕ), cwParityIndex (l : ℕ))

/-- Quotient and remainder recover every original coefficient. -/
theorem tripleParitySlice_recovers (P : TripleParameters) (c : TripleCoefficients P)
    (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)) :
    tripleParitySlice P c (tripleParityOf i j l) t (cwHalfIndex i) (cwHalfIndex j)
      (cwHalfIndex l) = c t i j l := by
  have hi : 2 * (cwHalfIndex i : ℕ) + (cwParityIndex (i : ℕ) : ℕ) < P.L₁ + 1 := by
    rw [cwParityIndex_decompose]; exact i.isLt
  have hj : 2 * (cwHalfIndex j : ℕ) + (cwParityIndex (j : ℕ) : ℕ) < P.L₂ + 1 := by
    rw [cwParityIndex_decompose]; exact j.isLt
  have hl : 2 * (cwHalfIndex l : ℕ) + (cwParityIndex (l : ℕ) : ℕ) < P.L₃ + 1 := by
    rw [cwParityIndex_decompose]; exact l.isLt
  rw [tripleParitySlice_of_lt P c (tripleParityOf i j l) t _ _ _ hi hj hl]
  congr 1
  · exact Fin.ext (cwParityIndex_decompose i)
  · exact Fin.ext (cwParityIndex_decompose j)
  · exact Fin.ext (cwParityIndex_decompose l)

/-- One of the eight slices is nonzero; it keeps the bound and has the next support. -/
theorem triple_exists_nonzero_parity_slice (P : TripleParameters) (J : ℕ)
    (c : TripleCoefficients P) (K : ℝ) (hsupport : tripleSupport P J c)
    (hc : tripleNonzero P c) (hbound : tripleCoefficientBound P c K) :
    ∃ e : TripleParity,
      tripleSupport P (J + 1) (tripleParitySlice P c e) ∧
      tripleNonzero P (tripleParitySlice P c e) ∧
      tripleCoefficientBound P (tripleParitySlice P c e) K := by
  obtain ⟨t, i, j, l, h⟩ := hc
  have hK : 0 ≤ K := (abs_nonneg (c t i j l : ℝ)).trans (hbound t i j l)
  refine ⟨tripleParityOf i j l, tripleParitySlice_support P J c hsupport _, ?_,
    tripleParitySlice_coefficient_bound P c K hK hbound _⟩
  refine ⟨t, cwHalfIndex i, cwHalfIndex j, cwHalfIndex l, ?_⟩
  rw [tripleParitySlice_recovers]
  exact h

/-- The parity map `(i, j, l) ↦ (parity class, halved indices)` is injective. -/
theorem tripleParity_map_injective (L₁ L₂ L₃ : ℕ) :
    Function.Injective (fun x : Fin (L₁ + 1) × Fin (L₂ + 1) × Fin (L₃ + 1) =>
      ((tripleParityOf x.1 x.2.1 x.2.2 : TripleParity),
        (cwHalfIndex x.1, cwHalfIndex x.2.1, cwHalfIndex x.2.2))) := by
  intro x y hxy
  simp only [Prod.mk.injEq, tripleParityOf] at hxy
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hxy
  have e1 := cwParityIndex_decompose x.1
  have e2 := cwParityIndex_decompose x.2.1
  have e3 := cwParityIndex_decompose x.2.2
  have f1 := cwParityIndex_decompose y.1
  have f2 := cwParityIndex_decompose y.2.1
  have f3 := cwParityIndex_decompose y.2.2
  rw [h1, h4] at e1
  rw [h2, h5] at e2
  rw [h3, h6] at e3
  refine Prod.ext (Fin.ext (e1.symm.trans f1)) (Prod.ext (Fin.ext (e2.symm.trans f2))
    (Fin.ext (e3.symm.trans f3)))

/-- Every weighted coefficient sum splits exactly into the eight slices. -/
theorem triple_sum_parity_slices {F : Type*} [Ring F] (P : TripleParameters)
    (c : TripleCoefficients P) (wt : (Fin P.R × Fin P.M) → ℕ → ℕ → ℕ → F) :
    (∑ t, ∑ i : Fin (P.L₁ + 1), ∑ j : Fin (P.L₂ + 1), ∑ l : Fin (P.L₃ + 1),
      (c t i j l : F) * wt t (i : ℕ) (j : ℕ) (l : ℕ)) =
    ∑ e : TripleParity, ∑ t, ∑ i : Fin (P.L₁ + 1), ∑ j : Fin (P.L₂ + 1),
      ∑ l : Fin (P.L₃ + 1),
        (tripleParitySlice P c e t i j l : F) *
          wt t (2 * (i : ℕ) + (e.1 : ℕ)) (2 * (j : ℕ) + (e.2.1 : ℕ))
            (2 * (l : ℕ) + (e.2.2 : ℕ)) := by
  classical
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  let ι := Fin (P.L₁ + 1) × Fin (P.L₂ + 1) × Fin (P.L₃ + 1)
  let f : ι → F := fun x => (c t x.1 x.2.1 x.2.2 : F) * wt t (x.1 : ℕ) (x.2.1 : ℕ) (x.2.2 : ℕ)
  let g : TripleParity × ι → F := fun y =>
    (tripleParitySlice P c y.1 t y.2.1 y.2.2.1 y.2.2.2 : F) *
      wt t (2 * (y.2.1 : ℕ) + (y.1.1 : ℕ)) (2 * (y.2.2.1 : ℕ) + (y.1.2.1 : ℕ))
        (2 * (y.2.2.2 : ℕ) + (y.1.2.2 : ℕ))
  let m : ι → TripleParity × ι := fun x =>
    ((tripleParityOf x.1 x.2.1 x.2.2 : TripleParity),
      (cwHalfIndex x.1, cwHalfIndex x.2.1, cwHalfIndex x.2.2))
  have hz : ∀ y ∉ Set.range m, g y = 0 := by
    intro y hy
    have hs : tripleParitySlice P c y.1 t y.2.1 y.2.2.1 y.2.2.2 = 0 := by
      apply tripleParitySlice_of_not_lt
      rintro ⟨hi, hj, hl⟩
      apply hy
      refine ⟨(⟨_, hi⟩, ⟨_, hj⟩, ⟨_, hl⟩), ?_⟩
      have a1 := y.1.1.isLt
      have a2 := y.1.2.1.isLt
      have a3 := y.1.2.2.isLt
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        apply Fin.ext <;> simp only [m, tripleParityOf, cwParityIndex, cwHalfIndex] <;> omega
    simp only [g, hs, Int.cast_zero, zero_mul]
  have hf : ∀ x, f x = g (m x) := by
    intro x
    simp only [f, g, m]
    rw [tripleParitySlice_recovers]
    simp only [tripleParityOf, cwParityIndex_decompose]
  have hsum := Fintype.sum_of_injective m (tripleParity_map_injective _ _ _) f g hz hf
  have h1 : ∑ x : ι, f x = ∑ i : Fin (P.L₁ + 1), ∑ j : Fin (P.L₂ + 1), ∑ l : Fin (P.L₃ + 1),
      (c t i j l : F) * wt t (i : ℕ) (j : ℕ) (l : ℕ) := by
    simp only [f, ι, Fintype.sum_prod_type]
  have h2 : ∑ y : TripleParity × ι, g y = ∑ e : TripleParity, ∑ i : Fin (P.L₁ + 1),
      ∑ j : Fin (P.L₂ + 1), ∑ l : Fin (P.L₃ + 1),
        (tripleParitySlice P c e t i j l : F) *
          wt t (2 * (i : ℕ) + (e.1 : ℕ)) (2 * (j : ℕ) + (e.2.1 : ℕ))
            (2 * (l : ℕ) + (e.2.2 : ℕ)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    simp only [g, ι, Fintype.sum_prod_type]
  rw [← h1, ← h2]
  exact hsum

end GelfondSarnak.Baker
