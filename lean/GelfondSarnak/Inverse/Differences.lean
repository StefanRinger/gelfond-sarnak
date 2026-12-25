module

public import GelfondSarnak.Inverse.Counting
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-! # Many popular positive differences of a dense integer set -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: a:weyl-inverse. Ordered pairs with positive difference. -/
def positivePairs (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A.product A).filter (fun p => p.1 < p.2)

/-- Paper: a:weyl-inverse. All positive differences represented by the finite set. -/
def positiveDifferences (A : Finset ℤ) : Finset ℤ :=
  (positivePairs A).image (fun p => p.2 - p.1)

/-- Paper: a:weyl-inverse. Starting points for a fixed difference. -/
def differenceFiber (A : Finset ℤ) (h : ℤ) : Finset ℤ := A.filter (fun n => n + h ∈ A)

/-- Paper: a:weyl-inverse. The pair fiber and the set of its starting points have equal cardinality.
-/
theorem card_pair_difference_fiber (A : Finset ℤ) {h : ℤ} (hh : 0 < h) :
    ((positivePairs A).filter (fun p => p.2 - p.1 = h)).card = (differenceFiber A h).card := by
  classical
  symm
  apply Finset.card_bij (fun n _ => (n, n + h))
  · intro n hn
    obtain ⟨hnA, hplus⟩ := Finset.mem_filter.1 hn
    apply Finset.mem_filter.2
    constructor
    · apply Finset.mem_filter.2
      exact ⟨Finset.mem_product.2 ⟨hnA, hplus⟩, by omega⟩
    · omega
  · intro n hn m hm he
    exact congrArg Prod.fst he
  · intro p hp
    obtain ⟨hpPair, hd⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpA, hlt⟩ := Finset.mem_filter.1 hpPair
    obtain ⟨hn, hm⟩ := Finset.mem_product.1 hpA
    refine ⟨p.1, ?_, ?_⟩
    · apply Finset.mem_filter.2
      exact ⟨hn, by simpa [show p.1 + h = p.2 by omega] using hm⟩
    · exact Prod.ext rfl (by omega)

/-- Paper: a:weyl-inverse. Every represented positive difference is in `(0,2Y]`. -/
theorem positiveDifference_bounds (A : Finset ℤ) (Y : ℝ)
    (hA : ∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    {h : ℤ} (hh : h ∈ positiveDifferences A) : 0 < h ∧ (h : ℝ) ≤ 2 * Y := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hh
  obtain ⟨hpair, hlt⟩ := Finset.mem_filter.1 hp
  obtain ⟨hn, hm⟩ := Finset.mem_product.1 hpair
  have hnB := hA p.1 hn
  have hmB := hA p.2 hm
  constructor
  · omega
  · push_cast
    linarith

/-- Paper: a:weyl-inverse. Exact double counting of all positive pairs by their difference. -/
theorem sum_differenceFiber_card (A : Finset ℤ) :
    (∑ h ∈ positiveDifferences A, ((differenceFiber A h).card : ℝ)) =
      (A.card : ℝ) * (A.card - 1) / 2 := by
  have hh (h : ℤ) (hh : h ∈ positiveDifferences A) : 0 < h := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hh
    have hlt := (Finset.mem_filter.1 hp).2
    omega
  have hc := Finset.card_eq_sum_card_image (fun p : ℤ × ℤ => p.2 - p.1) (positivePairs A)
  have hcr := congrArg (fun n : ℕ => (n : ℝ)) hc
  rw [Nat.cast_sum] at hcr
  calc
    (∑ h ∈ positiveDifferences A, ((differenceFiber A h).card : ℝ)) =
        ∑ h ∈ positiveDifferences A, (((positivePairs A).filter (fun p => p.2 - p.1 = h)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro h hm
      rw [card_pair_difference_fiber A (hh h hm)]
    _ = ((positivePairs A).card : ℝ) := hcr.symm
    _ = (A.card : ℝ) * (A.card - 1) / 2 := by
      rw [show (positivePairs A).card = A.card.choose 2 from Finset.card_product_filter_lt,
        Nat.cast_choose_two]

/-- Paper: a:weyl-inverse. The finite set and its represented differences have the paper's
elementary size bounds. -/
theorem integer_set_difference_card_bounds (A : Finset ℤ) (Y : ℝ) (hY : 1 ≤ Y)
    (hA : ∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) :
    (A.card : ℝ) ≤ 3 * Y ∧ ((positiveDifferences A).card : ℝ) ≤ 2 * Y := by
  have h1 := card_le_length_div_gap A (fun n : ℤ => (n : ℝ)) 0 (2 * Y) 1
    (by norm_num) (by linarith) hA (fun n hn m hm hnm => integer_separation hnm)
  have h2 := card_le_length_div_gap (positiveDifferences A) (fun n : ℤ => (n : ℝ))
    1 (2 * Y) 1 (by norm_num) (by linarith)
    (fun n hn => by
      have hb := positiveDifference_bounds A Y hA hn
      exact ⟨by exact_mod_cast hb.1, hb.2⟩)
    (fun n hn m hm hnm => integer_separation hnm)
  norm_num only [sub_zero, div_one] at h1 h2
  constructor <;> linarith

/-- Paper: a:weyl-inverse. A mass lower bound forces many fibers above a fixed threshold. -/
theorem card_large_fibers_le_mass {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (M N threshold r : ℝ) (hM : 0 < M) (hthreshold : 0 ≤ threshold)
    (hN : (S.card : ℝ) ≤ N) (hf : ∀ i ∈ S, f i ≤ M)
    (hmass : r * M + N * threshold ≤ ∑ i ∈ S, f i) :
    r ≤ ((S.filter (fun i => threshold ≤ f i)).card : ℝ) := by
  classical
  have hp (i : ι) (hi : i ∈ S) : f i ≤ (if threshold ≤ f i then M else 0) + threshold := by
    split_ifs with h
    · linarith [hf i hi]
    · push_neg at h
      linarith
  have hs := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib] at hs
  have he : (∑ i ∈ S, if threshold ≤ f i then M else 0) =
      ((S.filter (fun i => threshold ≤ f i)).card : ℝ) * M := by
    rw [← Finset.sum_filter]
    simp
  rw [he] at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hn := mul_le_mul_of_nonneg_right hN hthreshold
  apply (mul_le_mul_iff_left₀ hM).1
  nlinarith

/-- Paper: a:weyl-inverse. At least `Y/T^4` differences each occur at least `Y/T^4` times. -/
theorem many_popular_differences (A : Finset ℤ) (T Y : ℝ) (hT : 8 ≤ T)
    (hY : 3 * T ≤ Y) (hdense : Y / T ≤ A.card)
    (hA : ∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) :
    Y / T ^ 4 ≤ ((positiveDifferences A).filter
      (fun h => Y / T ^ 4 ≤ (differenceFiber A h).card)).card := by
  have hT0 : 0 < T := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hb := integer_set_difference_card_bounds A Y hY1 hA
  have h3 : 3 ≤ Y / T := (le_div_iff₀ hT0).2 hY
  have hcard3 : (3 : ℝ) ≤ A.card := h3.trans hdense
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Y / T) hdense 2
  have hT2 : (15 : ℝ) ≤ T ^ 2 := by nlinarith
  have hfrac : (5 : ℝ) / T ^ 2 ≤ 1 / 3 := by
    apply (div_le_div_iff₀ (pow_pos hT0 2) (by norm_num)).2
    linarith
  have hmassSmall := mul_le_mul_of_nonneg_left hfrac (sq_nonneg (Y / T))
  have hmassBig : 5 * Y ^ 2 / T ^ 4 ≤ (A.card : ℝ) * (A.card - 1) / 2 := by
    have he : (Y / T) ^ 2 * (5 / T ^ 2) = 5 * Y ^ 2 / T ^ 4 := by field_simp <;> ring
    rw [he] at hmassSmall
    nlinarith
  apply card_large_fibers_le_mass (positiveDifferences A) (fun h => (differenceFiber A h).card)
    (3 * Y) (2 * Y) (Y / T ^ 4) (Y / T ^ 4) (by positivity) (by positivity) hb.2
  · intro h hh
    have hc : ((differenceFiber A h).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_filter_le A (fun n => n + h ∈ A)
    exact hc.trans hb.1
  · rw [sum_differenceFiber_card]
    convert hmassBig using 1 <;> ring

end GelfondSarnak
