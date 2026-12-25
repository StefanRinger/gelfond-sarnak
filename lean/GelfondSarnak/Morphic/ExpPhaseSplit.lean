import GelfondSarnak.Morphic.ExpPhaseTaylor

/-!
# Splitting long exponential tiles

Paper, Appendix E, proof of Lemma `d:exponential-phase`, first paragraph: "Fix `R > 1`. Split
each exponential tile longer than `KRs`; retain exponential children of length in `[Rs, KRs]`,
split larger ones, and discard all others, including polynomial children of any length."

Here `T = KRs`. A child at level `i` is discarded when it is polynomial or shorter than `T/K`.
The discarded mass created when splitting a tile at level `i + 1` is measured relative to the
parent by `discardMass T K i` (`ψ_T(i)`, summed over all exponential parents longer than `T`).
`split_phase` proves by induction on the level: every exponential tile longer than `T` has
phase sum at most `(η + ∑_{i<k} ψ_T(i)) L_k`, if every retained tile has phase sum at most
`η L`. (The paper's count "the number of parents of type `a` at level `k` is at most the original
length divided by `L_k(a)`" is replaced by this relative bookkeeping.)
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- A list sum as a sum over all elements of a finite type, weighted by multiplicities. -/
theorem list_sum_map_eq_count_sum {α : Type*} [Fintype α] [DecidableEq α] (l : List α)
    (f : α → ℝ) : (l.map f).sum = ∑ x, (l.count x : ℝ) * f x := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [List.count_eq_zero.mpr (fun h => hx (List.mem_toFinset.mpr h))]
  simp

section PhaseBound

variable {t δ N : ℝ}

/-- Phase bounds add along a concatenation. -/
theorem phaseBound_flatMap {α : Type*} (l : List α) (f : α → List ℂ) (B : α → ℝ)
    (h : ∀ x ∈ l, PhaseBound t δ N (B x) (f x)) :
    PhaseBound t δ N ((l.map B).sum) (l.flatMap f) := by
  induction l with
  | nil => simpa using (phaseBound_nil : PhaseBound t δ N 0 [])
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

end PhaseBound

namespace MorphicPresentation

variable (Q : MorphicPresentation)

open scoped Classical in
/-- `ψ_T(i)`: the mass discarded when the exponential tiles at level `i + 1` longer than `T` are
split, relative to the parent's length, summed over parents and children. A child at level `i`
is discarded when it is polynomial or shorter than `T/K`. -/
def discardMass (T K : ℝ) (i : ℕ) : ℝ :=
  ∑ c : Q.Letter, ∑ c' : Q.Letter, ((Q.subst c).count c' : ℝ) *
    (if ¬ Q.IsPolyLetter c ∧ T < Q.tileLength (i + 1) c ∧
        (Q.IsPolyLetter c' ∨ (Q.tileLength i c' : ℝ) < T / K) then
      (Q.tileLength i c' : ℝ) / Q.tileLength (i + 1) c else 0)

variable {Q}

theorem discardMass_nonneg (T K : ℝ) (i : ℕ) : 0 ≤ Q.discardMass T K i := by
  unfold discardMass
  refine Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun c' _ => mul_nonneg (by positivity) ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- Paper, Appendix E, proof of Lemma `d:exponential-phase`, the splitting: if every retained
exponential tile (length in `[T/K, T]`) has phase sum at most `ηL`, then every exponential tile
longer than `T` has phase sum at most `(η + ∑_{i<k} ψ_T(i)) L_k`. -/
theorem split_phase (hob : Q.OneBounded) {t δ N T K η : ℝ} (hη : 0 ≤ η)
    (hT0 : ∀ c, (Q.tileLength 0 c : ℝ) ≤ T)
    (hret : ∀ i c, ¬ Q.IsPolyLetter c → T / K ≤ Q.tileLength i c →
      (Q.tileLength i c : ℝ) ≤ T → PhaseBound t δ N (η * Q.tileLength i c) (Q.tile i c)) :
    ∀ k c, ¬ Q.IsPolyLetter c → T < Q.tileLength k c →
      PhaseBound t δ N ((η + ∑ i ∈ range k, Q.discardMass T K i) * Q.tileLength k c)
        (Q.tile k c) := by
  classical
  intro k
  induction k with
  | zero => intro c _ hc; exact absurd (hT0 c) (not_le.mpr hc)
  | succ k ih =>
    intro c hc hTc
    set S : ℝ := ∑ i ∈ range k, Q.discardMass T K i with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => discardMass_nonneg T K i
    -- the bound for one child
    set D : Q.Letter → ℝ := fun c' => if Q.IsPolyLetter c' ∨ (Q.tileLength k c' : ℝ) < T / K
      then (Q.tileLength k c' : ℝ) else 0 with hD
    set B : Q.Letter → ℝ := fun c' => (η + S) * Q.tileLength k c' + D c' with hB
    have hchild : ∀ c' ∈ Q.subst c, PhaseBound t δ N (B c') (Q.tile k c') := by
      intro c' _
      have hL0 : (0 : ℝ) ≤ Q.tileLength k c' := Nat.cast_nonneg _
      by_cases hdisc : Q.IsPolyLetter c' ∨ (Q.tileLength k c' : ℝ) < T / K
      · refine phaseBound_of_length_le (mem_tile_norm_le Q hob k c') ?_
        have : D c' = Q.tileLength k c' := by simp only [hD]; exact ite_eq_left_of_eq_true _ _ (eq_true hdisc)
        simp only [hB, this]
        have : 0 ≤ (η + S) * Q.tileLength k c' := by positivity
        show ((Q.tile k c').length : ℝ) ≤ _
        change (Q.tileLength k c' : ℝ) ≤ _
        linarith
      · push Not at hdisc
        obtain ⟨hpoly, hlong⟩ := hdisc
        have hD0 : D c' = 0 := by
          simp only [hD]
          refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
          push Not
          exact ⟨hpoly, hlong⟩
        by_cases hshort : (Q.tileLength k c' : ℝ) ≤ T
        · refine (hret k c' hpoly hlong hshort).mono ?_
          simp only [hB, hD0, add_zero]
          nlinarith
        · push Not at hshort
          refine (ih c' hpoly hshort).mono ?_
          simp only [hB, hD0, add_zero, le_refl]
    have hbound := phaseBound_flatMap (Q.subst c) (Q.tile k) B hchild
    rw [← tile_succ] at hbound
    refine hbound.mono ?_
    -- summing the children
    have hLsum : ((Q.subst c).map fun c' => (Q.tileLength k c' : ℝ)).sum =
        Q.tileLength (k + 1) c := by
      rw [tileLength_succ]
      push_cast
      rw [List.map_map]
      rfl
    have hsplit : ((Q.subst c).map B).sum =
        (η + S) * Q.tileLength (k + 1) c + ((Q.subst c).map D).sum := by
      simp only [hB]
      rw [List.sum_map_add, List.sum_map_mul_left, hLsum]
    rw [hsplit, Finset.sum_range_succ]
    have hLpos : (0 : ℝ) < Q.tileLength (k + 1) c := lt_of_le_of_lt (by
      have := hT0 c
      have : (0 : ℝ) ≤ Q.tileLength 0 c := Nat.cast_nonneg _
      linarith) hTc
    -- the discarded children are counted in `ψ_T(k)`
    have hDle : ((Q.subst c).map D).sum ≤ Q.discardMass T K k * Q.tileLength (k + 1) c := by
      rw [list_sum_map_eq_count_sum, ← div_le_iff₀ hLpos]
      have hterm : ∑ c', ((Q.subst c).count c' : ℝ) * D c' / Q.tileLength (k + 1) c =
          ∑ c', ((Q.subst c).count c' : ℝ) *
            (if ¬ Q.IsPolyLetter c ∧ T < Q.tileLength (k + 1) c ∧
              (Q.IsPolyLetter c' ∨ (Q.tileLength k c' : ℝ) < T / K) then
              (Q.tileLength k c' : ℝ) / Q.tileLength (k + 1) c else 0) := by
        refine Finset.sum_congr rfl fun c' _ => ?_
        simp only [hD]
        by_cases h : Q.IsPolyLetter c' ∨ (Q.tileLength k c' : ℝ) < T / K
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨hc, hTc, h⟩)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h h'.2.2))]
          ring
      rw [Finset.sum_div, hterm]
      unfold discardMass
      exact Finset.single_le_sum (f := fun c => ∑ c' : Q.Letter, ((Q.subst c).count c' : ℝ) *
        (if ¬ Q.IsPolyLetter c ∧ T < Q.tileLength (k + 1) c ∧
          (Q.IsPolyLetter c' ∨ (Q.tileLength k c' : ℝ) < T / K) then
          (Q.tileLength k c' : ℝ) / Q.tileLength (k + 1) c else 0))
        (fun c _ => Finset.sum_nonneg fun c' _ => mul_nonneg (by positivity) (by
          split_ifs
          · positivity
          · exact le_rfl)) (Finset.mem_univ c)
    nlinarith

end MorphicPresentation

end

end GelfondSarnak.Morphic
