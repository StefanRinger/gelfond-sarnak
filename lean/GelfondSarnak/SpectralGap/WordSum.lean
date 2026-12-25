import GelfondSarnak.Spectral.FourierAlgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Local sums along finite words

For a bounded function `g` of lists which only sees the first `l` letters, `woSum g z V` is the
sum over all starting positions `r` in `V` of `g (V.drop r) * z ^ r`. It is additive under
concatenation up to `2 * l`, which gives the recurrence `e:word-recurrence` and the bound of
prefixes by complete words of lower level (`e:two-tile-cover`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {α : Type*}

/-- The sum `∑_r g (V.drop r) z ^ r` over the starting positions of `V`. -/
def woSum (g : List α → ℂ) (z : ℂ) : List α → ℂ
  | [] => 0
  | a :: V => g (a :: V) + z * woSum g z V

/-- One-bounded functions of lists which only depend on the first `l` letters. -/
structure WoLocal (l : ℕ) (g : List α → ℂ) : Prop where
  bound : ∀ L, ‖g L‖ ≤ 1
  loc : ∀ L, g L = g (L.take l)

theorem woSum_eq_sum (g : List α → ℂ) (z : ℂ) (V : List α) :
    woSum g z V = ∑ r ∈ Finset.range V.length, g (V.drop r) * z ^ r := by
  induction V with
  | nil => simp [woSum]
  | cons a V ih =>
    rw [woSum, List.length_cons, Finset.sum_range_succ', ih, Finset.mul_sum, add_comm]
    simp only [List.drop_succ_cons, List.drop_zero, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring

theorem wo_norm_sum_le {z : ℂ} (hz : ‖z‖ = 1) (c : ℕ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) (n : ℕ) :
    ‖∑ r ∈ Finset.range n, c r * z ^ r‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ Finset.range n, ‖c r * z ^ r‖ ≤ ∑ r ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ => by simpa [hz] using hc r
    _ = n := by simp

theorem norm_woSum_le {l : ℕ} {g : List α → ℂ} (hg : WoLocal l g) {z : ℂ} (hz : ‖z‖ = 1)
    (V : List α) : ‖woSum g z V‖ ≤ V.length := by
  rw [woSum_eq_sum]
  exact wo_norm_sum_le hz _ (fun r => hg.bound _) _

/-- Concatenation: only the starts within distance `l` of the cut are affected. -/
theorem woSum_append {l : ℕ} {g : List α → ℂ} (hg : WoLocal l g) {z : ℂ} (hz : ‖z‖ = 1)
    (U V : List α) :
    ‖woSum g z (U ++ V) - (woSum g z U + z ^ U.length * woSum g z V)‖ ≤ 2 * l := by
  suffices h : ‖woSum g z (U ++ V) - (woSum g z U + z ^ U.length * woSum g z V)‖ ≤
      2 * (min U.length l : ℕ) by
    refine h.trans ?_
    gcongr
    exact min_le_right _ _
  induction U with
  | nil => simp [woSum]
  | cons a U ih =>
    have hsplit : woSum g z (a :: U ++ V) -
        (woSum g z (a :: U) + z ^ (a :: U).length * woSum g z V) =
        (g (a :: (U ++ V)) - g (a :: U)) +
          z * (woSum g z (U ++ V) - (woSum g z U + z ^ U.length * woSum g z V)) := by
      simp only [List.cons_append, woSum, List.length_cons]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, one_mul]
    by_cases hl : l ≤ (a :: U).length
    · have he : g (a :: (U ++ V)) = g (a :: U) := by
        rw [hg.loc (a :: (U ++ V)), hg.loc (a :: U), ← List.cons_append,
          List.take_append_of_le_length hl]
      rw [he, sub_self, norm_zero, zero_add]
      refine ih.trans ?_
      gcongr
      exact Nat.le_succ _
    · have h2 : ‖g (a :: (U ++ V)) - g (a :: U)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hg.bound (a :: (U ++ V)), hg.bound (a :: U)])
      have h3 : min (a :: U).length l = min U.length l + 1 := by
        simp only [List.length_cons] at hl ⊢
        omega
      rw [h3]
      push_cast
      push_cast at ih
      linarith

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Paper: e:word-recurrence. Sum over a concatenation of tiles. -/
theorem woSum_flatMap {l : ℕ} {g : List α → ℂ} (hg : WoLocal l g) {z : ℂ} (hz : ‖z‖ = 1)
    (W : A → List α) (w : List A) :
    ‖woSum g z (w.flatMap W) -
      ∑ k, wordFourier (fun k => z ^ (W k).length) w k * woSum g z (W k)‖ ≤
        2 * l * w.length := by
  induction w with
  | nil => simp [woSum, wordFourier]
  | cons a w ih =>
    have h1 := woSum_append hg hz (W a) (w.flatMap W)
    have hs : ∑ k, wordFourier (fun k => z ^ (W k).length) (a :: w) k * woSum g z (W k) =
        woSum g z (W a) + z ^ (W a).length *
          ∑ k, wordFourier (fun k => z ^ (W k).length) w k * woSum g z (W k) := by
      simp only [wordFourier, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      simp
    rw [List.flatMap_cons, hs]
    have hd : woSum g z (W a ++ w.flatMap W) - (woSum g z (W a) + z ^ (W a).length *
          ∑ k, wordFourier (fun k => z ^ (W k).length) w k * woSum g z (W k)) =
        (woSum g z (W a ++ w.flatMap W) -
          (woSum g z (W a) + z ^ (W a).length * woSum g z (w.flatMap W))) +
        z ^ (W a).length * (woSum g z (w.flatMap W) -
          ∑ k, wordFourier (fun k => z ^ (W k).length) w k * woSum g z (W k)) := by ring
    rw [hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, List.length_cons]
    push_cast
    linarith

theorem wo_prefix_append {P X Y : List α} (h : P <+: X ++ Y) :
    P <+: X ∨ ∃ P', P = X ++ P' ∧ P' <+: Y := by
  rcases le_total P.length X.length with hl | hl
  · exact Or.inl (List.prefix_of_prefix_length_le h (List.prefix_append X Y) hl)
  · obtain ⟨P', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append X Y) h hl
    exact Or.inr ⟨P', rfl, (List.prefix_append_right_inj X).mp h⟩

omit [Fintype A] [DecidableEq A] in
/-- Paper: e:two-tile-cover. A prefix of a tiled word is a union of complete tiles and one
prefix of a tile. -/
theorem woSum_prefix_flatMap {l : ℕ} {g : List α → ℂ} (hg : WoLocal l g) {z : ℂ} (hz : ‖z‖ = 1)
    (W : A → List α) {Y Q : ℝ} (hY : ∀ k, ‖woSum g z (W k)‖ ≤ Y)
    (hQ0 : 0 ≤ Q) (hQ : ∀ k P, P <+: W k → ‖woSum g z P‖ ≤ Q) (w : List A) (P : List α)
    (hP : P <+: w.flatMap W) :
    ‖woSum g z P‖ ≤ w.length * (Y + 2 * l) + Q := by
  induction w generalizing P with
  | nil =>
    have : P = [] := by simpa using hP
    subst this
    simpa [woSum] using hQ0
  | cons a w ih =>
    have hY0 : 0 ≤ Y := (norm_nonneg _).trans (hY a)
    rw [List.flatMap_cons] at hP
    rcases wo_prefix_append hP with h | ⟨P', rfl, h⟩
    · refine (hQ a P h).trans ?_
      have : 0 ≤ ((a :: w).length : ℝ) * (Y + 2 * l) := by positivity
      linarith
    · have h1 := woSum_append hg hz (W a) P'
      have h2 := ih P' h
      have h3 := norm_add_le (woSum g z (W a ++ P') -
        (woSum g z (W a) + z ^ (W a).length * woSum g z P'))
        (woSum g z (W a) + z ^ (W a).length * woSum g z P')
      rw [sub_add_cancel] at h3
      have h4 := norm_add_le (woSum g z (W a)) (z ^ (W a).length * woSum g z P')
      rw [norm_mul, norm_pow, hz, one_pow, one_mul] at h4
      have h5 := hY a
      rw [List.length_cons]
      push_cast
      linarith

/-- An infix is a difference of two prefixes. -/
theorem woSum_infix {l : ℕ} {g : List α → ℂ} (hg : WoLocal l g) {z : ℂ} (hz : ‖z‖ = 1)
    {Q : ℝ} {U V : List α} (hQ : ∀ P, P <+: U → ‖woSum g z P‖ ≤ Q) (hV : V <:+: U) :
    ‖woSum g z V‖ ≤ 2 * Q + 2 * l := by
  obtain ⟨X, Y, rfl⟩ := hV
  have h1 := woSum_append hg hz X V
  have h2 := hQ X (by rw [List.append_assoc]; exact List.prefix_append _ _)
  have h3 := hQ (X ++ V) (List.prefix_append _ _)
  have h4 : z ^ X.length * woSum g z V = woSum g z (X ++ V) - woSum g z X -
      (woSum g z (X ++ V) - (woSum g z X + z ^ X.length * woSum g z V)) := by ring
  have h5 : ‖woSum g z V‖ = ‖z ^ X.length * woSum g z V‖ := by
    rw [norm_mul, norm_pow, hz, one_pow, one_mul]
  rw [h5, h4]
  refine (norm_sub_le _ _).trans ?_
  have h6 := norm_sub_le (woSum g z (X ++ V)) (woSum g z X)
  linarith

omit [Fintype A] [DecidableEq A] in
/-- Paper: e:two-tile-cover. A nonempty word not longer than any tile meets at most two
consecutive tiles. -/
theorem wo_two_tiles (W : A → List α) {V : List α} (hV : V ≠ [])
    (hlen : ∀ k, V.length ≤ (W k).length) (w : List A) (h : V <:+: w.flatMap W) :
    ∃ c c', V <:+: W c ++ W c' := by
  induction w with
  | nil => exact absurd (by simpa using h) hV
  | cons a w ih =>
    rw [List.flatMap_cons, List.infix_append_iff] at h
    rcases h with h | h | ⟨l₁, l₂, rfl, h1, h2⟩
    · exact ⟨a, a, h.trans (List.prefix_append _ _).isInfix⟩
    · exact ih h
    · cases w with
      | nil =>
        have : l₂ = [] := by simpa using h2
        subst this
        exact ⟨a, a, by simpa using h1.isInfix.trans (List.prefix_append _ (W a)).isInfix⟩
      | cons a' w =>
        refine ⟨a, a', List.infix_append_iff.mpr (Or.inr (Or.inr ⟨l₁, l₂, rfl, h1, ?_⟩))⟩
        rw [List.flatMap_cons] at h2
        refine List.prefix_of_prefix_length_le h2 (List.prefix_append _ _) ?_
        have := hlen a'
        rw [List.length_append] at this
        omega

end GelfondSarnak.Spectral
