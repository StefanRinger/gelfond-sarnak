import GelfondSarnak.LocalLaws.BergmanAccept

/-!
# The lifted detection rule, arithmetic part (Section `cllt:bgmodel`)

Paper, `pisot-laws.tex`, Section `cllt:bgmodel`, "The lifted detection rule": "For integer
`n ≥ 0`, subtract from the unreduced `(nφ^{−h}, nφ^{−h−1})` the lattice vector
`∑_{i≥h} z_i(F_{i−h}, F_{i−h−1})`. The first form `F_{h+1}x + F_hy` becomes the lower prefix
`∑_{i<h} z_iF_i` by Fibonacci addition. The second form `y − x/φ` equals `−∑_{i≥h} z_iψ^{i−h}`.
Its value belongs to the required interval [...] The two vertical extremes cannot be attained
by a finite tail. [...] evaluating the high word gives exactly (cllt:bgsheet)."

Proof outline:
* Fibonacci addition `F_i = F_{h+1}F_{i−h} + F_hF_{i−h−1}` (`Int.fib_add`) and
  `φF_{h+1} + F_h = φ^{h+1}` give the first form;
* `F_{k−1} − F_k/φ = ψ^k` gives the second form;
* a finite sum `∑_{k ∈ K} ψ^k` lies in `(−1, φ)`: its even part is below `φ` and its odd part
  below `1` (legal tails, `bg_legal_tail_lt`); if `z_{h−1} = 1` then `z_h = 0` and the sum is
  `ψ` times such a sum, hence in `(−1, 1/φ)`;
* the high lattice vector satisfies `(U, V) ↦ (U + V, U + z)` when one more digit is read, and
  `−(V + 3U)` then follows the sheet recurrence `s ↦ 3s − z` modulo `5`.

Main result: `bgSheetLift_holds : BgSheetLiftStatement`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

open Real

/-! ## Filtered list sums -/

theorem bg_filter_sum {M : Type} [AddCommMonoid M] (l : List ℕ) (hl : l.Nodup) (p : ℕ → Prop)
    [DecidablePred p] (f : ℕ → M) :
    ((l.filter fun i => decide (p i)).map f).sum = ∑ i ∈ l.toFinset, if p i then f i else 0 := by
  rw [← List.sum_toFinset f (hl.filter _), List.toFinset_filter, Finset.sum_filter]
  simp only [decide_eq_true_eq]

/-- The coerced list `(l : List ℤ)` in `bgHighLattice` is the list bind `l >>= pure ∘ cast`. -/
theorem bg_list_bind_sum (L : List ℕ) (f : ℤ → ℤ) :
    (List.map f (L >>= fun a => (pure (a : ℤ) : List ℤ))).sum =
      (L.map (fun a : ℕ => f (a : ℤ))).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    show (List.map f ([(a : ℤ)] ++ (L >>= fun a => (pure (a : ℤ) : List ℤ)))).sum = _
    rw [List.map_append, List.sum_append, ih]
    simp

/-- The components of the high lattice vector as sums over the Zeckendorf set. -/
theorem bg_high_U (n g : ℕ) : (bgHighLattice n g).1 = ∑ i ∈ (Nat.zeckendorf n).toFinset,
    if g ≤ i then Int.fib ((i : ℤ) - g) else 0 := by
  refine (bg_list_bind_sum _ _).trans ?_
  exact bg_filter_sum (M := ℤ) (Nat.zeckendorf n) (bg_zeck_nodup n) (fun i => g ≤ i)
    (fun i => Int.fib ((i : ℤ) - g))

theorem bg_high_V (n g : ℕ) : (bgHighLattice n g).2 = ∑ i ∈ (Nat.zeckendorf n).toFinset,
    if g ≤ i then Int.fib ((i : ℤ) - g - 1) else 0 := by
  refine (bg_list_bind_sum _ _).trans ?_
  exact bg_filter_sum (M := ℤ) (Nat.zeckendorf n) (bg_zeck_nodup n) (fun i => g ≤ i)
    (fun i => Int.fib ((i : ℤ) - g - 1))

/-! ## The two forms -/

theorem bg_intfib_conj (k : ℕ) :
    (Int.fib ((k : ℤ) - 1) : ℝ) - (Int.fib (k : ℤ) : ℝ) / goldenRatio = goldenConj ^ k := by
  rcases k with _ | m
  · simp
  · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, Int.fib_natCast,
      Int.fib_natCast]
    have h1 := fib_succ_sub_goldenRatio_mul_fib (m + 1)
    have h2 : (Nat.fib (m + 1 + 1) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have hinv : 1 / goldenRatio = -goldenConj := by rw [one_div, inv_goldenRatio]
    have hc : goldenConj = 1 - goldenRatio := one_sub_goldenConj.symm
    rw [div_eq_mul_one_div, hinv, ← h1, h2, hc]
    push_cast; ring

theorem bg_fib_addition (h i : ℕ) (hi : h ≤ i) :
    (Nat.fib (h + 1) : ℝ) * (Int.fib ((i : ℤ) - h) : ℝ) +
      (Nat.fib h : ℝ) * (Int.fib ((i : ℤ) - h - 1) : ℝ) = (Nat.fib i : ℝ) := by
  have := Int.fib_add ((i : ℤ) - h) h
  rw [show (i : ℤ) - h + h = (i : ℤ) by ring, Int.fib_natCast, Int.fib_natCast,
    show (h : ℤ) + 1 = ((h + 1 : ℕ) : ℤ) by push_cast; ring, Int.fib_natCast] at this
  have h' : ((Nat.fib i : ℤ) : ℝ) = ((Int.fib ((i : ℤ) - h - 1) * (Nat.fib h : ℤ) +
      Int.fib ((i : ℤ) - h) * (Nat.fib (h + 1) : ℤ) : ℤ) : ℝ) := by rw [this]
  push_cast at h'
  rw [h']; ring

theorem bg_phi_fib_one (h : ℕ) :
    (Nat.fib (h + 1) : ℝ) * goldenRatio ^ (-(h : ℤ)) +
      (Nat.fib h : ℝ) * goldenRatio ^ (-(h : ℤ) - 1) = 1 := by
  have key := goldenRatio_mul_fib_succ_add_fib h
  have hp : goldenRatio ^ h ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
  have h1 : goldenRatio ^ (-(h : ℤ)) = (goldenRatio ^ h)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have h2 : goldenRatio ^ (-(h : ℤ) - 1) = (goldenRatio ^ h * goldenRatio)⁻¹ := by
    rw [show -(h : ℤ) - 1 = -((h + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      pow_succ]
  have h0 := goldenRatio_ne_zero
  have hPφ : goldenRatio ^ h * goldenRatio ≠ 0 := mul_ne_zero hp h0
  have e : (goldenRatio ^ h)⁻¹ = goldenRatio * (goldenRatio ^ h * goldenRatio)⁻¹ := by
    rw [mul_inv, mul_comm (goldenRatio ^ h)⁻¹, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  rw [h1, h2, e, show ∀ X : ℝ, (Nat.fib (h + 1) : ℝ) * (goldenRatio * X) + (Nat.fib h : ℝ) * X =
    (goldenRatio * (Nat.fib (h + 1) : ℝ) + (Nat.fib h : ℝ)) * X from fun X => by ring, key,
    pow_succ, mul_inv_cancel₀ hPφ]

/-! ## Finite sums of powers of `ψ` -/

theorem bg_conj_set (K : Finset ℕ) :
    -1 < ∑ k ∈ K, goldenConj ^ k ∧ ∑ k ∈ K, goldenConj ^ k < goldenRatio := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ k ∈ K, k < M + 1 := ⟨K.sup id, fun k hk => by
    have := Finset.le_sup (f := id) hk; simp only [id] at this; omega⟩
  have hq := bg_inv_phi_pos
  have hK : ∑ k ∈ K, goldenConj ^ k = ∑ k ∈ Finset.range (M + 1),
      (((if k ∈ K ∧ Even k then 1 else 0 : ℕ) : ℝ) * goldenRatio⁻¹ ^ k -
        ((if k ∈ K ∧ Odd k then 1 else 0 : ℕ) : ℝ) * goldenRatio⁻¹ ^ k) := by
    have hK0 : ∑ k ∈ K, goldenConj ^ k = ∑ k ∈ Finset.range (M + 1),
        if k ∈ K then goldenConj ^ k else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hk => ⟨hM k hk, hk⟩, fun h => h.2⟩
    rw [hK0]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : goldenConj = -goldenRatio⁻¹ := by rw [inv_goldenRatio]; ring
    by_cases hk : k ∈ K
    · rw [if_pos hk, hc, neg_pow]
      rcases Nat.even_or_odd k with he | ho
      · have : ¬ Odd k := Nat.not_odd_iff_even.2 he
        simp [hk, he, this, he.neg_one_pow]
      · have : ¬ Even k := Nat.not_even_iff_odd.2 ho
        simp [hk, ho, this, ho.neg_one_pow]
    · simp [hk]
  rw [hK, Finset.sum_sub_distrib]
  set gE : ℕ → ℕ := fun k => if k ∈ K ∧ Even k then 1 else 0 with hgE
  set gO : ℕ → ℕ := fun k => if k + 1 ∈ K ∧ Odd (k + 1) then 1 else 0 with hgO
  have hE : ∑ k ∈ Finset.range (M + 1), (gE k : ℝ) * goldenRatio⁻¹ ^ (k + 1) < 1 :=
    bg_legal_tail_lt (M + 1) gE (fun k => by simp only [hgE]; split_ifs <;> simp)
      (fun k hk => by
        simp only [hgE] at hk ⊢
        split_ifs at hk with h1
        · rw [if_neg]; rintro ⟨-, h2⟩; exact (Nat.not_even_iff_odd.2 h1.2.add_one) h2)
  have hO : ∑ k ∈ Finset.range M, (gO k : ℝ) * goldenRatio⁻¹ ^ (k + 1) < 1 :=
    bg_legal_tail_lt M gO (fun k => by simp only [hgO]; split_ifs <;> simp)
      (fun k hk => by
        simp only [hgO] at hk ⊢
        split_ifs at hk with h1
        · rw [if_neg]; rintro ⟨-, h2⟩
          exact (Nat.not_odd_iff_even.2 h1.2.add_one) h2)
  have hE' : ∑ k ∈ Finset.range (M + 1), (gE k : ℝ) * goldenRatio⁻¹ ^ k =
      goldenRatio * ∑ k ∈ Finset.range (M + 1), (gE k : ℝ) * goldenRatio⁻¹ ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    have := goldenRatio_ne_zero
    field_simp
  have hO' : ∑ k ∈ Finset.range (M + 1),
      ((if k ∈ K ∧ Odd k then 1 else 0 : ℕ) : ℝ) * goldenRatio⁻¹ ^ k =
      ∑ k ∈ Finset.range M, (gO k : ℝ) * goldenRatio⁻¹ ^ (k + 1) := by
    rw [Finset.sum_range_succ']
    simp [hgO]
  rw [hE', hO']
  have n1 : 0 ≤ ∑ k ∈ Finset.range (M + 1), (gE k : ℝ) * goldenRatio⁻¹ ^ (k + 1) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le _)
  have n2 : 0 ≤ ∑ k ∈ Finset.range M, (gO k : ℝ) * goldenRatio⁻¹ ^ (k + 1) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le _)
  have hφ := goldenRatio_pos
  constructor
  · nlinarith
  · nlinarith

/-- The sum of the second form as a sum over a set of exponents. -/
theorem bg_tail_set (n h : ℕ) :
    ∑ i ∈ (Nat.zeckendorf n).toFinset, (if h ≤ i then goldenConj ^ (i - h) else 0) =
      ∑ k ∈ ((Nat.zeckendorf n).toFinset.filter fun i => h ≤ i).image (fun i => i - h),
        goldenConj ^ k := by
  rw [Finset.sum_image (fun a ha b hb hab => by
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb; omega), ← Finset.sum_filter]

theorem bg_tail_bounds (n h : ℕ) (hh : 2 ≤ h) (T : ℝ)
    (hT0 : T = ∑ i ∈ (Nat.zeckendorf n).toFinset, (if h ≤ i then goldenConj ^ (i - h) else 0)) :
    -1 < T ∧ T < goldenRatio ∧ (bgZeck n (h - 1) = true → T < 1 / goldenRatio) := by
  have hT := hT0.trans (bg_tail_set n h)
  obtain ⟨K, hKd⟩ : ∃ K : Finset ℕ,
      K = ((Nat.zeckendorf n).toFinset.filter fun i => h ≤ i).image (fun i => i - h) :=
    ⟨_, rfl⟩
  rw [← hKd] at hT
  obtain ⟨h1, h2⟩ := bg_conj_set K
  refine ⟨by rw [hT]; exact h1, by rw [hT]; exact h2, fun hz => ?_⟩
  have hz' : h - 1 ∈ Nat.zeckendorf n := by simpa [bgZeck] using hz
  have hnot : h ∉ Nat.zeckendorf n := by
    have := bg_zeck_adj hz'; rwa [show h - 1 + 1 = h by omega] at this
  have h0 : 0 ∉ K := by
    rw [hKd, Finset.mem_image]
    rintro ⟨i, hi, hi0⟩
    simp only [Finset.mem_filter, List.mem_toFinset] at hi
    have : i = h := by omega
    exact hnot (this ▸ hi.1)
  have hshift : ∑ k ∈ K, goldenConj ^ k = goldenConj * ∑ k ∈ K.image (fun k => k - 1),
      goldenConj ^ k := by
    have hinj : Set.InjOn (fun k : ℕ => k - 1) (K : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a ≠ 0 := fun h' => h0 (h' ▸ ha)
      have hb' : b ≠ 0 := fun h' => h0 (h' ▸ hb)
      simp only at hab; omega
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k ≠ 0 := fun h' => h0 (h' ▸ hk)
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  obtain ⟨g1, -⟩ := bg_conj_set (K.image fun k => k - 1)
  have hψ := goldenConj_neg
  have e1 : goldenConj * -1 = 1 / goldenRatio := by rw [one_div, inv_goldenRatio]; ring
  rw [hT, hshift, ← e1]
  exact mul_lt_mul_of_neg_left g1 hψ

/-! ## The sheet of the high word -/

theorem bgSheetRec_append (σ : ZMod 5) (w : List Bool) (z : Bool) :
    bgSheetRec σ (w ++ [z]) = 3 * bgSheetRec σ w - ((bgBit z : ℤ) : ZMod 5) := by
  induction w generalizing σ with
  | nil => rfl
  | cons a w ih => exact ih _

theorem bg_high_step (n g : ℕ) :
    (bgHighLattice n g).1 = (bgHighLattice n (g + 1)).1 + (bgHighLattice n (g + 1)).2 ∧
      (bgHighLattice n g).2 = (bgHighLattice n (g + 1)).1 + bgBit (bgZeck n g) := by
  rw [bg_high_U, bg_high_U, bg_high_V, bg_high_V, ← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : g + 1 ≤ i
    · rw [if_pos (by omega), if_pos h1, if_pos h1]
      have := Int.fib_add_two ((i : ℤ) - g - 2)
      rw [show (i : ℤ) - g - 2 + 2 = (i : ℤ) - g by ring,
        show (i : ℤ) - g - 2 + 1 = (i : ℤ) - (g + 1 : ℕ) by push_cast; ring] at this
      rw [this, show (i : ℤ) - g - 2 = (i : ℤ) - (g + 1 : ℕ) - 1 by push_cast; ring]; ring
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : g ≤ i
      · rw [if_pos h2, show (i : ℤ) - g = 0 by omega]; rfl
      · rw [if_neg h2]; rfl
  · have hz : (bgBit (bgZeck n g) : ℤ) = ∑ i ∈ (Nat.zeckendorf n).toFinset,
        if i = g then 1 else 0 := by
      rw [Finset.sum_ite_eq']
      simp only [List.mem_toFinset, bgZeck, bgBit]
      by_cases h : g ∈ Nat.zeckendorf n <;> simp [h]
    rw [hz, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : g + 1 ≤ i
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega),
        show (i : ℤ) - g - 1 = (i : ℤ) - (g + 1 : ℕ) by push_cast; ring]; ring
    · rw [if_neg h1]
      by_cases h2 : g = i
      · subst h2; simp
      · rw [if_neg (by omega), if_neg (Ne.symm h2)]; rfl

theorem bg_high_top (n H : ℕ) (hz : ∀ i : ℕ, H < i → bgZeck n i = false) :
    bgHighLattice n (H + 1) = (0, 0) := by
  have h : ∀ i ∈ (Nat.zeckendorf n).toFinset, ¬ H + 1 ≤ i := by
    intro i hi hc
    have := hz i (by omega)
    simp only [bgZeck, decide_eq_false_iff_not] at this
    exact this (List.mem_toFinset.1 hi)
  ext
  · rw [bg_high_U]; exact Finset.sum_eq_zero fun i hi => if_neg (h i hi)
  · rw [bg_high_V]; exact Finset.sum_eq_zero fun i hi => if_neg (h i hi)

theorem bg_sheet_high (n H : ℕ) (hz : ∀ i : ℕ, H < i → bgZeck n i = false) :
    ∀ j : ℕ, j ≤ H →
      bgSheetRec 0 ((bgZeckWord n H).take j) =
        -((((bgHighLattice n (H + 1 - j)).2 + 3 * (bgHighLattice n (H + 1 - j)).1 : ℤ)) :
          ZMod 5) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.sub_zero, bg_high_top n H hz]
    simp [bgSheetRec]
  | succ j ih =>
    intro hj
    have hlen : j < (bgZeckWord n H).length := by
      rw [bgZeckWord, List.length_map, List.length_range]; omega
    rw [List.take_succ, List.getElem?_eq_getElem hlen, Option.toList_some, bgSheetRec_append,
      ih (by omega)]
    have hget : (bgZeckWord n H)[j] = bgZeck n (H - j) := by
      simp [bgZeckWord]
    rw [hget]
    obtain ⟨e1, e2⟩ := bg_high_step n (H + 1 - (j + 1))
    rw [show H + 1 - (j + 1) + 1 = H + 1 - j by omega, show H + 1 - (j + 1) = H - j by omega]
      at e1 e2
    rw [show H + 1 - (j + 1) = H - j by omega, e1, e2]
    push_cast
    have h5 : (5 : ZMod 5) = 0 := rfl
    linear_combination (-(((bgHighLattice n (H + 1 - j)).1 : ℤ) : ZMod 5)) * h5

/-! ## The statement -/

/-- Paper: `cllt:bgmodel`, "The lifted detection rule", the arithmetic part. -/
theorem bgSheetLift_holds : BgSheetLiftStatement := by
  intro n h hh
  dsimp only
  have hnd := bg_zeck_nodup n
  have hn : (n : ℝ) = ∑ i ∈ (Nat.zeckendorf n).toFinset, (Nat.fib i : ℝ) := by
    have := Nat.sum_zeckendorf_fib n
    rw [← List.sum_toFinset _ hnd] at this
    exact_mod_cast this.symm
  have hU : ((bgHighLattice n h).1 : ℝ) = ∑ i ∈ (Nat.zeckendorf n).toFinset,
      if h ≤ i then (Int.fib ((i : ℤ) - h) : ℝ) else 0 := by
    rw [bg_high_U]; push_cast; rfl
  have hV : ((bgHighLattice n h).2 : ℝ) = ∑ i ∈ (Nat.zeckendorf n).toFinset,
      if h ≤ i then (Int.fib ((i : ℤ) - h - 1) : ℝ) else 0 := by
    rw [bg_high_V]; push_cast; rfl
  have hφ0 := goldenRatio_ne_zero
  have hzp : goldenRatio ^ (-(h : ℤ)) / goldenRatio = goldenRatio ^ (-(h : ℤ) - 1) := by
    rw [zpow_sub₀ hφ0, zpow_one]
  have hT := bg_tail_bounds n h hh _ rfl
  have hform : goldenRatio ^ (-(h : ℤ) - 1) * n - (bgHighLattice n h).2 -
      (n * goldenRatio ^ (-(h : ℤ)) - (bgHighLattice n h).1) / goldenRatio =
      -∑ i ∈ (Nat.zeckendorf n).toFinset, (if h ≤ i then goldenConj ^ (i - h) else 0) := by
    have e : (n * goldenRatio ^ (-(h : ℤ)) - (bgHighLattice n h).1) / goldenRatio =
        goldenRatio ^ (-(h : ℤ) - 1) * n - (bgHighLattice n h).1 / goldenRatio := by
      rw [sub_div, ← hzp]; ring
    have e2 : ∀ A B C : ℝ, A - B - (A - C) = C - B := fun A B C => by ring
    rw [e, e2, hU, hV, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : h ≤ i
    · rw [if_pos hi, if_pos hi, if_pos hi, show (i : ℤ) - h = ((i - h : ℕ) : ℤ) by omega,
        ← bg_intfib_conj]
      ring
    · rw [if_neg hi, if_neg hi, if_neg hi]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the first form
    rw [bg_filter_sum _ hnd (fun i => i < h), Nat.cast_sum]
    have e1 : (Nat.fib (h + 1) : ℝ) * (n * goldenRatio ^ (-(h : ℤ)) - (bgHighLattice n h).1) +
        (Nat.fib h : ℝ) * (n * goldenRatio ^ (-(h : ℤ) - 1) - (bgHighLattice n h).2) =
        n * ((Nat.fib (h + 1) : ℝ) * goldenRatio ^ (-(h : ℤ)) +
          (Nat.fib h : ℝ) * goldenRatio ^ (-(h : ℤ) - 1)) -
        ((Nat.fib (h + 1) : ℝ) * (bgHighLattice n h).1 +
          (Nat.fib h : ℝ) * (bgHighLattice n h).2) := by ring
    rw [e1, bg_phi_fib_one, mul_one, hU, hV, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, hn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : h ≤ i
    · rw [if_pos hi, if_pos hi, if_neg (by omega), bg_fib_addition h i hi]; simp
    · rw [if_neg hi, if_neg hi, if_pos (by omega)]; simp
  · -- the second form
    rw [bg_filter_sum _ hnd (fun i => h ≤ i)]
    rw [← hform]; ring
  · -- the lower bound
    rw [show n * goldenRatio ^ (-(h : ℤ) - 1) = goldenRatio ^ (-(h : ℤ) - 1) * n by ring, hform]
    obtain ⟨t1, t2, t3⟩ := hT
    split_ifs with hz
    · have := t3 hz; linarith
    · linarith
  · rw [show n * goldenRatio ^ (-(h : ℤ) - 1) = goldenRatio ^ (-(h : ℤ) - 1) * n by ring, hform]
    linarith [hT.1]
  · intro H hH hz
    have := bg_sheet_high n H hz (H + 1 - h) (by omega)
    rwa [show H + 1 - (H + 1 - h) = h by omega] at this

end GelfondSarnak.LocalLaws
