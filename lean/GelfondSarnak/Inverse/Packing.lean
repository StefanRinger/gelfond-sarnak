module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Finite packing in a real interval

The estimate is formulated for an arbitrary finite index set. Separation
is imposed on its real values, so no additional injectivity assumption
or sorting construction is needed by downstream counting arguments.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

/-- Paper: a:weyl-inverse, a:grid-stability. Separated values in a real interval satisfy the
elementary packing bound. -/
theorem card_mul_gap_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (lower upper gap : ℝ) (hgap : 0 ≤ gap) (hlu : lower ≤ upper)
    (hbound : ∀ i ∈ s, lower ≤ f i ∧ f i ≤ upper)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → gap ≤ |f i - f j|) :
    (s.card : ℝ) * gap ≤ upper - lower + gap := by
  classical
  induction s using Finset.induction_on_max_value f generalizing lower upper with
  | empty => simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; linarith
  | @insert a s ha hmax ih =>
    have hb := hbound a (Finset.mem_insert_self _ _)
    have hsBound : ∀ i ∈ s, lower ≤ f i ∧ f i ≤ f a - gap := by
      intro i hi
      have hib := hbound i (Finset.mem_insert_of_mem hi)
      have hia : i ≠ a := by intro h; exact ha (h ▸ hi)
      have hg := hsep i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self _ _) hia
      rw [abs_of_nonpos (sub_nonpos.2 (hmax i hi))] at hg
      exact ⟨hib.1, by linarith⟩
    have hsSep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → gap ≤ |f i - f j| :=
      fun i hi j hj hij => hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      have hlo : lower ≤ f a - gap := (hsBound i hi).1.trans (hsBound i hi).2
      have hh := ih lower (f a - gap) hlo hsBound hsSep
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      nlinarith
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
      subst s
      simpa using (by linarith : gap ≤ upper - lower + gap)

/-- Paper: a:weyl-inverse, a:grid-stability. Cardinality is at most interval length divided by
separation, plus one. -/
theorem card_le_length_div_gap {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (lower upper gap : ℝ) (hgap : 0 < gap) (hlu : lower ≤ upper)
    (hbound : ∀ i ∈ s, lower ≤ f i ∧ f i ≤ upper)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → gap ≤ |f i - f j|) :
    (s.card : ℝ) ≤ (upper - lower) / gap + 1 := by
  have h := card_mul_gap_le s f lower upper gap hgap.le hlu hbound hsep
  calc
    (s.card : ℝ) ≤ (upper - lower + gap) / gap := (le_div_iff₀ hgap).2 h
    _ = (upper - lower) / gap + 1 := by rw [add_div, div_self hgap.ne']

end GelfondSarnak
