import GelfondSarnak.Spectral.FourierParseval
import GelfondSarnak.Spectral.AdditiveCocycle

/-!
# Position sums of the Fourier products and their frequencies

Paper: eq:main-cocycle, e:prefix. Every entry of `B_n` is a sum over the positions of
`σ^n(i)` carrying the letter `j` of the character of the prefix count row. Pairing a prefix
count row with an eigenvector `v_α` gives at most `C ∑_{j<n} |α|^j`, which bounds the stable
frequencies and the unstable frequencies after division by `α^n`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {d : ℕ}

/-- The torus character of a natural count row. -/
def gapChar (k : Fin d → ℕ) (z : Fin d → FrequencyCircle) : ℂ := ∏ a, fourier (k a : ℤ) (z a)

/-- The count row of the prefix of length `r`. -/
def gapPre (w : List (Fin d)) (r : ℕ) : Fin d → ℕ := fun a => (w.take r).count a

theorem gapChar_zero (z : Fin d → FrequencyCircle) : gapChar 0 z = 1 := by
  simp [gapChar, fourier_zero]

theorem gapChar_add (k l : Fin d → ℕ) (z : Fin d → FrequencyCircle) :
    gapChar (k + l) z = gapChar k z * gapChar l z := by
  simp [gapChar, fourier_add, Finset.prod_mul_distrib]

theorem gapChar_single (a : Fin d) (z : Fin d → FrequencyCircle) :
    gapChar (Pi.single a 1) z = fourier 1 (z a) := by
  classical
  rw [gapChar, Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb, fourier_zero]
  · simp

theorem norm_gapChar (k : Fin d → ℕ) (z : Fin d → FrequencyCircle) : ‖gapChar k z‖ = 1 := by
  simp [gapChar, norm_prod, Circle.norm_coe]

theorem continuous_gapChar (k : Fin d → ℕ) : Continuous (gapChar k) :=
  continuous_finset_prod _ fun a _ => (fourier (k a : ℤ)).continuous.comp (continuous_apply a)

theorem gapPre_cons_succ (a : Fin d) (w : List (Fin d)) (r : ℕ) :
    gapPre (a :: w) (r + 1) = Pi.single a 1 + gapPre w r := by
  classical
  funext b
  simp only [gapPre, List.take_succ_cons, List.count_cons, Pi.add_apply, Pi.single_apply]
  by_cases h : b = a
  · subst h; simp; ring
  · have : (a == b) = false := by simpa [beq_iff_eq] using Ne.symm h
    simp [h, this]

/-- Paper: eq:main-cocycle. Entries of a Fourier word are position sums of characters. -/
theorem gap_wordFourier_eq (w : List (Fin d)) (j : Fin d) (z : Fin d → FrequencyCircle) :
    wordFourier (fun a => fourier 1 (z a)) w j =
      ∑ r ∈ Finset.range w.length, if w[r]? = some j then gapChar (gapPre w r) z else 0 := by
  induction w with
  | nil => simp [wordFourier]
  | cons a w ih =>
      rw [wordFourier, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        gapPre_cons_succ, gapChar_add, gapChar_single]
      have h0 : gapPre (a :: w) 0 = 0 := by funext b; simp [gapPre]
      rw [h0, gapChar_zero, Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro r _; split_ifs <;> simp

theorem gap_sum_gapPre (w : List (Fin d)) (r : ℕ) :
    ∑ a, gapPre w r a = min r w.length := by
  have := sum_letter_counts (w.take r)
  rw [List.length_take] at this
  exact_mod_cast this

theorem gapPre_injOn (w : List (Fin d)) :
    Set.InjOn (gapPre w) (Finset.range (w.length + 1) : Set ℕ) := by
  intro r hr s hs h
  have h1 := gap_sum_gapPre w r
  have h2 := gap_sum_gapPre w s
  rw [h] at h1
  simp only [Finset.coe_range, Set.mem_Iio] at hr hs
  rw [h1] at h2
  omega

/-- The translation of a character by a real vector. -/
def gapPi (v : Fin d → ℝ) : Fin d → FrequencyCircle := fun a => ((v a : ℝ) : AddCircle (1 : ℝ))

theorem gapPi_add (u v : Fin d → ℝ) : gapPi (u + v) = gapPi u + gapPi v := by
  funext a; simp [gapPi]

theorem gapChar_add_pi (k : Fin d → ℕ) (z : Fin d → FrequencyCircle) (v : Fin d → ℝ) :
    gapChar k (z + gapPi v) =
      gapChar k z * Complex.exp (2 * Real.pi * Complex.I * ∑ a, (k a : ℂ) * (v a : ℂ)) := by
  have hadd : ∀ (n : ℤ) (x y : FrequencyCircle), fourier n (x + y) = fourier n x * fourier n y := by
    intro n x y; simp [fourier_apply, smul_add, AddCircle.toCircle_add]
  simp only [gapChar, Pi.add_apply, hadd, Finset.prod_mul_distrib, gapPi, fourier_coe_apply]
  congr 1
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro a _; push_cast; ring

/-! ### Pairing prefix rows with eigenvectors -/

/-- The value of a vector summed along a word. -/
def gapLam (v : Fin d → ℂ) (w : List (Fin d)) : ℂ := (w.map v).sum

theorem gapLam_append (v : Fin d → ℂ) (u w : List (Fin d)) :
    gapLam v (u ++ w) = gapLam v u + gapLam v w := by simp [gapLam]

theorem gapLam_eq_pre (v : Fin d → ℂ) (w : List (Fin d)) (r : ℕ) :
    gapLam v (w.take r) = ∑ a, (gapPre w r a : ℂ) * v a := by
  simp only [gapLam, gapPre]
  generalize w.take r = u
  induction u with
  | nil => simp
  | cons b u ih =>
      classical
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
      push_cast
      simp only [add_mul, Finset.sum_add_distrib]
      have : ∑ x, ((if (b == x) = true then 1 else 0 : ℕ) : ℂ) * v x = v b := by
        simp [beq_iff_eq]
      push_cast at this
      rw [this, add_comm]

theorem gapLam_flatMap (v : Fin d → ℂ) (L : List (Fin d)) (f : Fin d → List (Fin d)) :
    gapLam v (L.flatMap f) = (L.map fun a => gapLam v (f a)).sum := by
  induction L with
  | nil => simp [gapLam]
  | cons a L ih => simp [List.flatMap_cons, gapLam_append, ih]

/-- An eigenvector pairing transforms by the eigenvalue under the substitution. -/
theorem gapLam_iterate (σ : Substitution (Fin d)) (v : Fin d → ℂ) (α : ℂ)
    (hv : ∀ a, gapLam v (σ a) = α * v a) (n : ℕ) (a : Fin d) :
    gapLam v (iterateSubstitution σ n a) = α ^ n * v a := by
  induction n generalizing a with
  | zero => simp [gapLam]
  | succ n ih =>
      rw [iterateSubstitution_succ, gapLam_flatMap]
      simp only [ih]
      rw [List.sum_map_mul_left]
      change α ^ n * gapLam v (σ a) = _
      rw [hv a, pow_succ]; ring

theorem gapLam_flatMap_iterate (σ : Substitution (Fin d)) (v : Fin d → ℂ) (α : ℂ)
    (hv : ∀ a, gapLam v (σ a) = α * v a) (n : ℕ) (L : List (Fin d)) :
    gapLam v (L.flatMap (iterateSubstitution σ n)) = α ^ n * gapLam v L := by
  rw [gapLam_flatMap]
  simp only [gapLam_iterate σ v α hv n]
  rw [List.sum_map_mul_left]; rfl

/-- A position in a flat map lies in one block. -/
theorem gap_flatMap_position {X Y : Type*} (L : List X) (f : X → List Y) (r : ℕ)
    (hr : r < (L.flatMap f).length) :
    ∃ s, ∃ hs : s < L.length, ∃ r' < (f L[s]).length,
      (L.flatMap f).take r = (L.take s).flatMap f ++ (f L[s]).take r' ∧
        (L.flatMap f)[r]? = (f L[s])[r']? := by
  induction L generalizing r with
  | nil => simp at hr
  | cons x L ih =>
      rw [List.flatMap_cons] at hr ⊢
      by_cases h : r < (f x).length
      · refine ⟨0, by simp, r, by simpa using h, ?_, ?_⟩
        · simp [List.take_append_of_le_length h.le]
        · simp [List.getElem?_append_left h]
      · push Not at h
        have hr' : r - (f x).length < (L.flatMap f).length := by
          rw [List.length_append] at hr; omega
        obtain ⟨s, hs, r', hr'', h1, h2⟩ := ih (r - (f x).length) hr'
        refine ⟨s + 1, by simpa using hs, r', by simpa using hr'', ?_, ?_⟩
        · rw [List.take_append, List.take_of_length_le h, h1]
          simp
        · rw [List.getElem?_append_right h, h2]; simp

/-- Paper: e:prefix. The eigenvector pairing of every prefix row of `σ^n(i)` is bounded by
`C ∑_{j<n} |α|^j`, where `C` bounds the pairings of the prefixes of the images `σ(a)`. -/
theorem gap_prefix_pairing_bound (σ : Substitution (Fin d)) (v : Fin d → ℂ) (α : ℂ)
    (hv : ∀ a, gapLam v (σ a) = α * v a) (C : ℝ)
    (hC : ∀ a s, s < (σ a).length → ‖gapLam v ((σ a).take s)‖ ≤ C) :
    ∀ n (i : Fin d) r, r < (iterateSubstitution σ n i).length →
      ‖gapLam v ((iterateSubstitution σ n i).take r)‖ ≤ C * ∑ j ∈ Finset.range n, ‖α‖ ^ j := by
  intro n
  induction n with
  | zero =>
      intro i r hr
      simp at hr; subst hr; simp [gapLam]
  | succ n ih =>
      intro i r hr
      rw [iterateSubstitution_succ] at hr ⊢
      obtain ⟨s, hs, r', hr', h1, -⟩ := gap_flatMap_position (σ i) _ r hr
      rw [h1, gapLam_append, gapLam_flatMap_iterate σ v α hv]
      calc ‖α ^ n * gapLam v ((σ i).take s) +
            gapLam v ((iterateSubstitution σ n (σ i)[s]).take r')‖
          ≤ ‖α‖ ^ n * C + C * ∑ j ∈ Finset.range n, ‖α‖ ^ j := by
            refine (norm_add_le _ _).trans (add_le_add ?_ (ih _ _ hr'))
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (hC i s hs) (by positivity)
        _ = C * ∑ j ∈ Finset.range (n + 1), ‖α‖ ^ j := by
            rw [Finset.sum_range_succ]; ring

end GelfondSarnak.Spectral
