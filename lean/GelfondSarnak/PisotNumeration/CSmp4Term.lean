import GelfondSarnak.PisotNumeration.CSmp4Digits
import GelfondSarnak.Pisot.CommonUpper

/-!
# Terminal words change rarely

Paper, proof of Proposition `c:arithmetic-sampling`: "On `[Y/2, 3Y]` every `R_ij` is
eventually increasing … The digits from `J_+W` upwards are constant on real intervals of
length at least `c_min β^{J_+W}`. There are therefore `O(1 + X^δ Q^3)` changes … For each
terminal change delete the `y` within `2Y^{3τ}` of it."

The proof follows `card_disagree_le` (Appendix E, common upper words): greedy digit prefixes
are monotone (`upVal_mono`), strictly so when a digit at a place `≥ h` changes
(`upVal_lt_of_digit_ne`), and distinct upper values are `δ`-separated (`exists_spacing`).

* `csmp4_card_change_le`: for a nondecreasing nonnegative sequence `x`, the number of `n < L`
  for which some `x(n + j)`, `j ≤ w`, has a digit at a place `≥ h` different from `x(n)` is at
  most `(w + 1)(((x(L + w) − x(0))/β^h + 1)/δ + 1)`;
* `csmp4_term_eq`: equal digits at the places `≥ h` give equal terminal digit sums.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ}

/-- Paper: c:arithmetic-sampling (the number of terminal changes). -/
theorem csmp4_card_change_le (hβ : 1 < β) {δ : ℝ} (hδ : 0 < δ) (hsp : ∀ l l' : List ℕ,
    (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) → hornerR β l ≠ hornerR β l' →
      δ ≤ |hornerR β l - hornerR β l'|)
    (x : ℕ → ℝ) (hx0 : ∀ n, 0 ≤ x n) (hmono : ∀ n n', n ≤ n' → x n ≤ x n')
    (h w L : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < L ∧ ∃ j ≤ w, ∃ i, h ≤ i ∧ digitAt β (x (n + j)) i ≠ digitAt β (x n) i) :
    (s.card : ℝ) ≤ ((w : ℝ) + 1) * (((x (L + w) - x 0) / β ^ h + 1) / δ + 1) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = max h (topPlace β (x (L + w))) := ⟨_, rfl⟩
  have hLK : h ≤ K := hK ▸ le_max_left _ _
  have hZK : x (L + w) < β ^ (K + 1) :=
    lt_of_lt_of_le (lt_pow_topPlace hβ _) (pow_le_pow_right₀ hβ.le (by omega))
  have hle : ∀ n, n ≤ L + w → x n < β ^ (K + 1) := fun n hn =>
    lt_of_le_of_lt (hmono n (L + w) hn) hZK
  set g : ℕ → ℝ := fun n => upVal β K h (x n) with hg
  have gmono : ∀ n n', n ≤ n' → n' ≤ L + w → g n ≤ g n' := fun n n' hnn hn' =>
    upVal_mono hβ (hx0 n) (hmono n n' hnn) (hle n' hn')
  have hbad : ∀ n ∈ s, g n < g (n + w) := by
    intro n hn
    obtain ⟨hnL, j, hj, i, hi, hne⟩ := hs n hn
    have h1 : g n < g (n + j) :=
      upVal_lt_of_digit_ne hβ hLK (hx0 n) (hmono n (n + j) (Nat.le_add_right _ _))
        (hle _ (by omega)) hi hne
    exact lt_of_lt_of_le h1 (gmono _ _ (by omega) (by omega))
  set v : ℕ → ℝ := fun n => g (n + w) with hv
  have hfib : ∀ n ∈ s, ∀ n' ∈ s, n < n' → v n = v n' → n' < n + (w + 1) := by
    intro n hn n' hn' _ heq
    by_contra hge
    push Not at hge
    have hn'L := (hs n' hn').1
    have h1 : v n ≤ g n' := gmono _ _ (by omega) (by omega)
    have h2 := hbad n' hn'
    rw [heq] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  have hcard1 : s.card ≤ (w + 1) * (s.image v).card := by
    apply Finset.card_le_mul_card_image
    intro y _
    apply card_le_of_close _ (Nat.succ_pos _)
    intro n hn n' hn' hlt
    rw [Finset.mem_filter] at hn hn'
    exact hfib n hn.1 n' hn'.1 hlt (hn.2.trans hn'.2.symm)
  set Xh : ℝ := β ^ h with hXh
  have hX0 : 0 < Xh := pow_pos (by linarith) _
  have hvb : ∀ n, n < L → v n ≤ x (L + w) / Xh ∧ x 0 / Xh - 1 ≤ v n := by
    intro n hn
    have hb := upVal_bounds hβ hLK (hx0 (n + w)) (hle _ (by omega))
    constructor
    · exact hb.1.trans (div_le_div_of_nonneg_right (hmono _ _ (by omega)) hX0.le)
    · refine le_trans ?_ hb.2.le
      have : x 0 / Xh ≤ x (n + w) / Xh :=
        div_le_div_of_nonneg_right (hmono _ _ (Nat.zero_le _)) hX0.le
      linarith
  have hcard2 : ((s.image v).card : ℝ) ≤ ((x (L + w) - x 0) / Xh + 1) / δ + 1 := by
    have hlo : x 0 / Xh - 1 ≤ x (L + w) / Xh := by
      have : x 0 / Xh ≤ x (L + w) / Xh :=
        div_le_div_of_nonneg_right (hmono _ _ (Nat.zero_le _)) hX0.le
      linarith
    have h := card_le_of_spaced (s.image v) hδ hlo ?_ ?_
    · have e : x (L + w) / Xh - (x 0 / Xh - 1) = (x (L + w) - x 0) / Xh + 1 := by
        field_simp; ring
      rwa [e] at h
    · intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
      exact (hvb n (hs n hn).1).symm
    · intro y hy y' hy' hne
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨n', hn', rfl⟩ := Finset.mem_image.1 hy'
      exact upVal_spacing hβ hsp (hx0 _) (hle _ (by have := (hs n hn).1; omega))
        (hx0 _) (hle _ (by have := (hs n' hn').1; omega)) hne
  have hc1 : (s.card : ℝ) ≤ ((w : ℝ) + 1) * ((s.image v).card : ℝ) := by
    exact_mod_cast hcard1
  calc (s.card : ℝ) ≤ ((w : ℝ) + 1) * ((s.image v).card : ℝ) := hc1
    _ ≤ ((w : ℝ) + 1) * (((x (L + w) - x 0) / Xh + 1) / δ + 1) :=
        mul_le_mul_of_nonneg_left hcard2 (by positivity)

/-- The terminal digit sum `∑_{i ≥ h}` read up to any bound beyond the top place. -/
theorem csmp4_term_eq_Ico (hβ : 1 < β) (x : ℝ) (h M : ℕ) (hM : topPlace β x ≤ M) :
    csmp4Term β x h = ∑ i ∈ Ico h M, digitAt β x i := by
  unfold csmp4Term
  rcases le_or_gt h (topPlace β x) with hh | hh
  · rw [← Finset.sum_Ico_consecutive _ hh hM, Finset.sum_eq_zero (s := Ico (topPlace β x) M),
      add_zero]
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact digitAt_eq_zero hβ hi.1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    exact digitAt_eq_zero hβ (by omega)

/-- Equal digits at the places `≥ h` give equal terminal digit sums. -/
theorem csmp4_term_eq (hβ : 1 < β) {x x' : ℝ} {h : ℕ}
    (hagree : ∀ i, h ≤ i → digitAt β x' i = digitAt β x i) :
    csmp4Term β x' h = csmp4Term β x h := by
  rw [csmp4_term_eq_Ico hβ x' h (max (topPlace β x) (topPlace β x')) (le_max_right _ _),
    csmp4_term_eq_Ico hβ x h (max (topPlace β x) (topPlace β x')) (le_max_left _ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  exact hagree i hi.1

end GelfondSarnak.PisotNumeration
