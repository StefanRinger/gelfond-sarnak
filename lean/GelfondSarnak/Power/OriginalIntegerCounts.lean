import GelfondSarnak.Power.IntegerIntervalPieces

/-! # Exact event counts on original signed integer intervals

The original integer interval and its finite natural offset sample have
identical event counts, including empty samples and negative starts. A
closed interval contributes at most its genuine final endpoint beyond
the corresponding half-open interval. No estimate for the event is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: a:fejer, b:sp-analytic. The actual event count on the original signed
integer interval equals the count on its literal finite offset sample, without
renormalization. -/
theorem integer_original_event_count (A : ℤ) (L : ℕ) (event : ℤ → Prop) :
    ((Finset.Ico A (A + (L : ℤ))).filter event).card =
      (Finset.univ.filter (fun p : Fin L => event (A + (p.val : ℤ)))).card := by
  have hsum :
      (∑ n ∈ Finset.Ico A (A + (L : ℤ)), if event n then (1 : ℕ) else 0) =
        ∑ p : Fin L, if event (A + (p.val : ℤ)) then (1 : ℕ) else 0 := by
    rw [integer_Ico_eq_image_range A (A + (L : ℤ)) (by omega)]
    have hspan : (A + (L : ℤ) - A).toNat = L := by
      simp only [add_sub_cancel_left, Int.toNat_natCast]
    rw [hspan]
    calc
      _ = ∑ n ∈ Finset.range L,
          if event (A + (n : ℤ)) then (1 : ℕ) else 0 := by
        apply Finset.sum_image
        intro n _ m _ heq
        have hcast : (n : ℤ) = m := add_left_cancel heq
        exact_mod_cast hcast
      _ = _ := by simp only [Finset.sum_range]
  simpa only [Finset.sum_boole, Nat.cast_id] using hsum

/-- Paper: b:sp-analytic. Closing an
original half-open integer interval adds at most its actual final point.
The event is unchanged, and no endpoint ordering assumption is needed. -/
theorem integer_Icc_event_count_le_Ico_add_one (first last : ℤ)
    (event : ℤ → Prop) :
    ((Finset.Icc first last).filter event).card ≤
      ((Finset.Ico first last).filter event).card + 1 := by
  have hsubset : (Finset.Icc first last).filter event ⊆
      (Finset.Ico first last).filter event ∪ {last} := by
    intro n hn
    obtain ⟨hninterval, hnevent⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnlow, hnhigh⟩ := Finset.mem_Icc.mp hninterval
    by_cases heq : n = last
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr heq))
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hnlow, by omega⟩, hnevent⟩))
  calc
    _ ≤ ((Finset.Ico first last).filter event ∪ {last}).card :=
      Finset.card_le_card hsubset
    _ ≤ ((Finset.Ico first last).filter event).card + ({last} : Finset ℤ).card :=
      Finset.card_union_le _ _
    _ = _ := by simp only [Finset.card_singleton]

/-- Paper: b:sp-analytic. The exact
ordered endpoint span identifies a genuine half-open piece with its
original start-and-length sample, including singleton real hulls. -/
theorem integer_Ico_eq_original_span (first last : ℤ) (horder : first ≤ last) :
    Finset.Ico first last =
      Finset.Ico first (first + ((last - first).toNat : ℤ)) := by
  rw [integer_span_toNat_end first last horder]

end GelfondSarnak.PowerTransfer
