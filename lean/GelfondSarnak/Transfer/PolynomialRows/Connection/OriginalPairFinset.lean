module

public import GelfondSarnak.Differencing.FiniteLaw
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

section OriginalPairFinsetScope

/-! # Exact original pair counts from the unchanged uniform law

The pair reader identifies the product of the original finite multiplier
spaces with the original dyadic interval. The image is injective, so
passing from a probability estimate to a finite exceptional set loses no
pairs and introduces no conditioned law.
-/

set_option autoImplicit false

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical
open scoped BigOperators

/-- The two original dyadic multiplier readers. -/
def originalTypeIIPairReader (M : ℕ) (pair : Fin M × Fin M) : ℕ × ℕ :=
  (M + pair.1.val, M + pair.2.val)

/-- The original readers do not identify distinct sampled pairs. -/
theorem originalTypeIIPairReader_injective (M : ℕ) :
    Function.Injective (originalTypeIIPairReader M) := by
  intro left right h
  apply Prod.ext
  · apply Fin.ext
    have hh := congrArg Prod.fst h
    exact Nat.add_left_cancel hh
  · apply Fin.ext
    have hh := congrArg Prod.snd h
    exact Nat.add_left_cancel hh

/-- The exceptional original pairs, retaining precisely the original event. -/
def originalTypeIIBadPairs (M : ℕ) (bad : ℕ × ℕ → Prop) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin M × Fin M)).filter
    (fun pair => bad (originalTypeIIPairReader M pair))).image (originalTypeIIPairReader M)

/-- Paper: b:sp-II. Membership in the original exceptional set
is exactly the event on the original dyadic rectangle. -/
theorem mem_originalTypeIIBadPairs (M : ℕ) (bad : ℕ × ℕ → Prop) (first second : ℕ) :
    (first, second) ∈ originalTypeIIBadPairs M bad ↔
      first ∈ Finset.Ico M (2 * M) ∧ second ∈ Finset.Ico M (2 * M) ∧ bad (first, second) := by
  constructor
  · intro h
    obtain ⟨pair, hpair, heq⟩ := Finset.mem_image.mp h
    have hbad := (Finset.mem_filter.mp hpair).2
    have hfirst : M + pair.1.val = first := congrArg Prod.fst heq
    have hsecond : M + pair.2.val = second := congrArg Prod.snd heq
    subst first second
    refine ⟨Finset.mem_Ico.mpr ?_, Finset.mem_Ico.mpr ?_, hbad⟩
    · have hlt := pair.1.isLt
      omega
    · have hlt := pair.2.isLt
      omega
  · rintro ⟨hfirst, hsecond, hbad⟩
    obtain ⟨hfirstLower, hfirstUpper⟩ := Finset.mem_Ico.mp hfirst
    obtain ⟨hsecondLower, hsecondUpper⟩ := Finset.mem_Ico.mp hsecond
    let firstIndex : Fin M := ⟨first - M, by omega⟩
    let secondIndex : Fin M := ⟨second - M, by omega⟩
    have hreader : originalTypeIIPairReader M (firstIndex, secondIndex) = (first, second) := by
      apply Prod.ext <;> dsimp only [originalTypeIIPairReader, firstIndex, secondIndex] <;> omega
    apply Finset.mem_image.mpr
    refine ⟨(firstIndex, secondIndex), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hreader⟩
    simpa only [hreader] using hbad

/-- Paper: b:sp-II. The product uniform law has exactly the
normalized cardinality of the unchanged original exceptional pairs. -/
theorem originalTypeIIBadPairs_probability (M : ℕ) (hM : 0 < M) (bad : ℕ × ℕ → Prop) :
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    ((FiniteLaw.uniform (Fin M)).prod (FiniteLaw.uniform (Fin M))).real
      (fun pair => if bad (originalTypeIIPairReader M pair) then 1 else 0) =
      ((originalTypeIIBadPairs M bad).card : ℝ) / (M : ℝ) ^ 2 := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hlaw (f : Fin M × Fin M → ℝ) :
      ((FiniteLaw.uniform (Fin M)).prod (FiniteLaw.uniform (Fin M))).real f =
        (FiniteLaw.uniform (Fin M × Fin M)).real f := by
    simp only [FiniteLaw.real, FiniteLaw.prod, FiniteLaw.uniform,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_inv]
  rw [hlaw, FiniteLaw.uniform_real]
  unfold originalTypeIIBadPairs
  rw [Finset.card_image_of_injective _ (originalTypeIIPairReader_injective M)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Finset.sum_boole,
    pow_two, div_eq_mul_inv, mul_comm]

/-- Paper: b:sp-II. A probability bound gives the corresponding
literal original-pair cardinality bound, with no counting loss. -/
theorem originalTypeIIBadPairs_card_le (M : ℕ) (hM : 0 < M) (bad : ℕ × ℕ → Prop)
    (density : ℝ)
    (hbad : letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      ((FiniteLaw.uniform (Fin M)).prod (FiniteLaw.uniform (Fin M))).real
        (fun pair => if bad (originalTypeIIPairReader M pair) then 1 else 0) ≤ density) :
    ((originalTypeIIBadPairs M bad).card : ℝ) ≤ (M : ℝ) ^ 2 * density := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  rw [originalTypeIIBadPairs_probability M hM bad] at hbad
  simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hMreal)).mp hbad

end
end GelfondSarnak.Transfer.PolynomialRows.Connection

end OriginalPairFinsetScope
