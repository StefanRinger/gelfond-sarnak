module

public import GelfondSarnak.Inverse.Counting

@[expose] public section

/-! # A common bounded integer multiplier on many original points -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

/-- Paper: a:weyl-inverse. One of finitely many bounded positive integer values has a large original
fiber. -/
theorem exists_common_bounded_value {ι : Type*} (H : Finset ι) (hne : H.Nonempty)
    (f : ι → ℕ) (Q threshold : ℝ) (hQ : 1 ≤ Q) (hthreshold : 0 ≤ threshold)
    (hf : ∀ i ∈ H, 1 ≤ f i ∧ (f i : ℝ) ≤ Q)
    (hmass : Q * threshold ≤ H.card) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
      threshold ≤ ((H.filter (fun i => f i = q)).card : ℝ) := by
  classical
  have himage : (H.image f).Nonempty := hne.image f
  have hcard := card_le_length_div_gap (H.image f) (fun q : ℕ => (q : ℝ)) 1 Q 1
    (by norm_num) hQ
    (fun q hq => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨by exact_mod_cast (hf i hi).1, (hf i hi).2⟩)
    (fun q hq r hr hqr => by
      have h := integer_separation (n := (q : ℤ)) (m := (r : ℤ)) (by exact_mod_cast hqr)
      simpa only [Int.cast_natCast] using h)
  have hcard' : ((H.image f).card : ℝ) ≤ Q := by simpa using hcard
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (H.image f)
    (fun q => ((H.filter (fun i => f i = q)).card : ℝ)) himage
  have hsum := card_le_image_card_mul H f ((H.filter (fun i => f i = q)).card : ℝ) hmax
  have hmul := mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ ((H.filter (fun i => f i = q)).card : ℝ))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
  refine ⟨f i, (hf i hi).1, (hf i hi).2, ?_⟩
  have hQpos : 0 < Q := by linarith
  nlinarith

end GelfondSarnak
