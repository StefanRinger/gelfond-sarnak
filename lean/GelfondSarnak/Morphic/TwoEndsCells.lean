import GelfondSarnak.Morphic.CenteredCounting

/-!
# Rows along progressions, the two-ends constancy of the orbit average, and top-digit cells

Paper, proof of Lemma d:integral-pair: "For fixed `t`, use the two-ends construction of
§b:two-ends on the high argument of `G'` … Except when its first or last `t` digits lack the
fixed reset, `V` is determined by the high argument modulo `D₁K^t`, its top `t` digits …"
and "On a part its sum is a finite sum of progression sums of `A − V_A`, bounded by
`O(N^{1−η₁})` in Corollary b:aut-progressions."

`row_progressions` and `rowMean_eq_of_two_ends` restate `Automaton.automatic_progressions` and
`ResetFrame.paddedWordLaw_natural_eq_of_two_end_data` of `Automata/` for complex rows.
`topCut` cuts `[0, N)` into the intervals on which a monotone quotient is constant.
`cell_bound` is the Cauchy–Schwarz estimate of the cell means of a difference split into a
small part and a part with small cell sums.
-/

set_option autoImplicit false

open Filter ComplexConjugate

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

/-! ### Rows as outputs with a finite alphabet -/

section RowOutput

variable {K : ℕ} (hK : 2 ≤ K) {S : Type} [Fintype S] [DecidableEq S] (M : Automaton K S)

open Classical in
/-- A complex row as an output into its finite set of values. -/
def rowOut (Φ : S → ℂ) : S → ↥(Finset.univ.image Φ) :=
  fun s => ⟨Φ s, Finset.mem_image_of_mem Φ (Finset.mem_univ s)⟩

theorem rowOut_zero (Φ : S → ℂ) (hΦ : ∀ s, Φ (M.step ⟨0, by omega⟩ s) = Φ s) (s : S) :
    rowOut Φ (M.step ⟨0, by omega⟩ s) = rowOut Φ s :=
  Subtype.ext (hΦ s)

theorem rowMean_eq_expectation (Φ : S → ℂ) (h : ℕ) :
    rowMean hK M Φ h =
      ((M.resetFrame (by omega)).paddedWordLaw hK ⟨0, by omega⟩ (rowOut Φ)
        (lsdDigits hK h)).expectation Subtype.val := by
  rw [(M.resetFrame (by omega)).paddedWordLaw_expectation hK ⟨0, by omega⟩ (rowOut Φ)
    Subtype.val (lsdDigits hK h)]
  rfl

/-- Paper, Corollary b:aut-progressions for a complex row: the row minus its orbit average
has a power saving on every progression segment inside `[0, K^W)`. -/
theorem row_progressions (Φ : S → ℂ) (hb : ∀ s, ‖Φ s‖ ≤ 1)
    (hΦ : ∀ s, Φ (M.step ⟨0, by omega⟩ s) = Φ s) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ (W start step len : ℕ), 0 < step → (∀ m < len, start + step * m < K ^ W) →
        ‖∑ m ∈ Finset.range len,
          (M.lsdOutput hK Φ (start + step * m) - rowMean hK M Φ (start + step * m))‖ ≤
          constant * ((K : ℝ) ^ W) ^ (1 - saving) := by
  classical
  obtain ⟨s, C, hs, hC, hbound⟩ := M.automatic_progressions hK (rowOut Φ) Subtype.val
    (fun a => by
      obtain ⟨v, hv⟩ := a
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
      exact hb x)
    (rowOut_zero hK M Φ hΦ)
  refine ⟨s, C, hs, hC, fun W start step len hstep hlt => ?_⟩
  refine le_of_eq_of_le ?_ (hbound W start step len hstep hlt)
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [rowMean_eq_expectation]
  rfl

/-- Paper, §b:two-ends for a complex row: on integers with the same residue modulo `D₁K^T`
and the same top `T` digits (of `W`), the orbit average agrees, unless an end lacks the reset. -/
theorem rowMean_eq_of_two_ends (Φ : S → ℂ) (hΦ : ∀ s, Φ (M.step ⟨0, by omega⟩ s) = Φ s)
    (W T h h' : ℕ) (hTW : T + T ≤ W) (hh : h < K ^ W) (hh' : h' < K ^ W)
    (hres : h ≡ h' [MOD (M.resetFrame (by omega)).incrementOrder hK * K ^ T])
    (htop : h / K ^ (W - T) = h' / K ^ (W - T))
    (hlow : h % K ^ T ∉ resetBad (by omega) (M.resetFrame (by omega)).resetDigits T)
    (hhigh : h / K ^ (W - T) ∉ resetBad (by omega) (M.resetFrame (by omega)).resetDigits T) :
    rowMean hK M Φ h = rowMean hK M Φ h' := by
  classical
  rw [rowMean_eq_expectation, rowMean_eq_expectation]
  congr 1
  apply (M.resetFrame (by omega)).paddedWordLaw_natural_eq_of_two_end_data hK (rowOut Φ)
    (rowOut_zero hK M Φ hΦ) W T T h h' hTW hh hh'
  · exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hres
  · exact htop
  · rwa [low_bad_iff]
  · rwa [high_bad_iff (by omega) _ W T h (by omega) hh]

end RowOutput

/-! ### Intervals of constant top digits -/

/-- The first `n` with `i ≤ g n`, capped at `N`. -/
def topCut (g : ℕ → ℕ) (hg : ∀ i, ∃ n, i ≤ g n) (N i : ℕ) : ℕ := min N (Nat.find (hg i))

theorem topCut_mono (g : ℕ → ℕ) (hg : ∀ i, ∃ n, i ≤ g n) (N : ℕ) : Monotone (topCut g hg N) := by
  intro i i' hii'
  unfold topCut
  apply min_le_min le_rfl
  apply Nat.find_mono
  intro n hn
  exact le_trans hii' hn

theorem topCut_zero (g : ℕ → ℕ) (hg : ∀ i, ∃ n, i ≤ g n) (N : ℕ) : topCut g hg N 0 = 0 := by
  unfold topCut
  have : Nat.find (hg 0) = 0 := (Nat.find_eq_zero (hg 0)).2 (Nat.zero_le _)
  rw [this, min_zero]

theorem topCut_eq (g : ℕ → ℕ) (hg : ∀ i, ∃ n, i ≤ g n) (N i : ℕ) (h : ∀ n < N, g n < i) :
    topCut g hg N i = N := by
  unfold topCut
  apply min_eq_left
  by_contra hlt
  push Not at hlt
  have := Nat.find_spec (hg i)
  have := h _ hlt
  omega

/-- On the `i`-th interval the monotone function `g` equals `i`. -/
theorem eq_of_mem_topCut (g : ℕ → ℕ) (hgm : Monotone g) (hg : ∀ i, ∃ n, i ≤ g n) (N i n : ℕ)
    (hn : n < N) (h1 : topCut g hg N i ≤ n) (h2 : n < topCut g hg N (i + 1)) : g n = i := by
  unfold topCut at h1 h2
  have hf1 : Nat.find (hg i) ≤ n := by
    rcases le_total N (Nat.find (hg i)) with h | h
    · rw [min_eq_left h] at h1; omega
    · rwa [min_eq_right h] at h1
  have hf2 : n < Nat.find (hg (i + 1)) := lt_of_lt_of_le h2 (min_le_right _ _)
  have a1 : i ≤ g n := le_trans (Nat.find_spec (hg i)) (hgm hf1)
  have a2 : ¬ (i + 1 ≤ g n) := Nat.find_min (hg (i + 1)) hf2
  omega

/-! ### Cell means of a split difference -/

/-- If `g − v = X + Y` on `[0, N)` with `v` constant (`V i t`) on the cells, the weighted
squared deviation of `V` from the cell means of `g` is at most `2 ∑ ‖X‖² + 2 ∑_cells
‖∑_cell Y‖² / |cell|`. -/
theorem cell_bound (g v X Y : ℕ → ℂ) (c : ℕ → ℕ) (hc : Monotone c) (h0 : c 0 = 0) (B₁ B₂ : ℕ)
    (hB₂ : 1 ≤ B₂) (V : ℕ → ℕ → ℂ)
    (hV : ∀ i < B₁, ∀ t < B₂, ∀ m < cellLen (c (i + 1) - c i) B₂ t,
      v (c i + t + B₂ * m) = V i t)
    (hsplit : ∀ n < c B₁, g n - v n = X n + Y n) :
    ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
        (cellLen (c (i + 1) - c i) B₂ t : ℝ) *
          ‖V i t - cellSum g (c i) (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 ≤
      2 * ∑ n ∈ Finset.range (c B₁), ‖X n‖ ^ 2 + 2 * projSq Y c B₁ B₂ := by
  have hX := projSq_le_sum_sq X c hc h0 B₁ B₂ hB₂
  have key : ∀ i ∈ Finset.range B₁, ∀ t ∈ Finset.range B₂,
      (cellLen (c (i + 1) - c i) B₂ t : ℝ) *
          ‖V i t - cellSum g (c i) (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 ≤
        2 * (‖cellSum X (c i) (c (i + 1) - c i) B₂ t‖ ^ 2 / cellLen (c (i + 1) - c i) B₂ t) +
        2 * (‖cellSum Y (c i) (c (i + 1) - c i) B₂ t‖ ^ 2 / cellLen (c (i + 1) - c i) B₂ t) := by
    intro i hi t ht
    rw [Finset.mem_range] at hi ht
    set ℓ := cellLen (c (i + 1) - c i) B₂ t with hℓ
    rcases Nat.eq_zero_or_pos ℓ with hz | hpos
    · rw [hz]; simp
    have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hpos
    have hsum : cellSum g (c i) (c (i + 1) - c i) B₂ t - ℓ * V i t =
        cellSum X (c i) (c (i + 1) - c i) B₂ t + cellSum Y (c i) (c (i + 1) - c i) B₂ t := by
      unfold cellSum
      rw [← hℓ, ← Finset.sum_add_distrib]
      have : (ℓ : ℂ) * V i t = ∑ m ∈ Finset.range ℓ, v (c i + t + B₂ * m) := by
        rw [Finset.sum_congr rfl fun m hm => hV i hi t ht m (Finset.mem_range.mp hm),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      apply hsplit
      have hm' := (lt_cellLen_iff hB₂ ht).1 (Finset.mem_range.mp hm)
      have hc' : c (i + 1) ≤ c B₁ := hc (by omega)
      have hci : c i ≤ c (i + 1) := hc (Nat.le_add_right i 1)
      omega
    have e : V i t - cellSum g (c i) (c (i + 1) - c i) B₂ t / ℓ =
        -((cellSum X (c i) (c (i + 1) - c i) B₂ t + cellSum Y (c i) (c (i + 1) - c i) B₂ t) / ℓ) := by
      have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [← hsum]
      field_simp
      ring
    rw [e, norm_neg, norm_div, Complex.norm_natCast, div_pow]
    set a := cellSum X (c i) (c (i + 1) - c i) B₂ t
    set b := cellSum Y (c i) (c (i + 1) - c i) B₂ t
    have h2 : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    rw [show (ℓ : ℝ) * (‖a + b‖ ^ 2 / (ℓ : ℝ) ^ 2) = ‖a + b‖ ^ 2 / ℓ by field_simp]
    rw [show 2 * (‖a‖ ^ 2 / (ℓ : ℝ)) + 2 * (‖b‖ ^ 2 / ℓ) = (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) / ℓ by ring]
    exact div_le_div_of_nonneg_right h2 hℓR.le
  calc _ ≤ ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
        (2 * (‖cellSum X (c i) (c (i + 1) - c i) B₂ t‖ ^ 2 / cellLen (c (i + 1) - c i) B₂ t) +
        2 * (‖cellSum Y (c i) (c (i + 1) - c i) B₂ t‖ ^ 2 / cellLen (c (i + 1) - c i) B₂ t)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun t ht => key i hi t ht
    _ = 2 * projSq X c B₁ B₂ + 2 * projSq Y c B₁ B₂ := by
        unfold projSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- A cell term is at most `2 ‖cell sum‖` when the summands have modulus at most two. -/
theorem projSq_le_two_mul (Y : ℕ → ℂ) (hY : ∀ n, ‖Y n‖ ≤ 2) (c : ℕ → ℕ) (B₁ B₂ : ℕ) :
    projSq Y c B₁ B₂ ≤ ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
      2 * ‖cellSum Y (c i) (c (i + 1) - c i) B₂ t‖ := by
  unfold projSq
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
  set ℓ := cellLen (c (i + 1) - c i) B₂ t with hℓ
  have hsum : ‖cellSum Y (c i) (c (i + 1) - c i) B₂ t‖ ≤ ℓ * 2 := by
    unfold cellSum
    rw [← hℓ]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range ℓ, ‖Y (c i + t + B₂ * m)‖ ≤ ∑ m ∈ Finset.range ℓ, (2 : ℝ) :=
          Finset.sum_le_sum fun m _ => hY _
      _ = ℓ * 2 := by simp
  rcases Nat.eq_zero_or_pos ℓ with hz | hpos
  · rw [hz]; simp
  · have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hpos
    rw [div_le_iff₀ hℓR]
    have := norm_nonneg (cellSum Y (c i) (c (i + 1) - c i) B₂ t)
    nlinarith

end

end GelfondSarnak.Morphic
