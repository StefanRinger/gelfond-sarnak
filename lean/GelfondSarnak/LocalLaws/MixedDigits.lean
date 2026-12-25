import GelfondSarnak.LocalLaws.MixedInversion

/-!
# Mixed laws: digits, retained ranges and the truncation to retained digits

Bookkeeping for Section `cllt:mixed-inversion` ("Truncate to the retained digits"):
* the Zeckendorf and ordinary digit sums as sums of digits over all positions;
* the retained ranges `w ≤ h log φ ≤ L − w` and `w ≤ j log q ≤ L − w` are intervals of
  integers;
* the digits outside the retained ranges, and the difference between the centring
  `μ L / log β` and the retained centring, contribute `O(w)` for inputs `y ≪ X^s`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets Filter
open scoped BigOperators

/-! ## The golden ratio -/

theorem mixedPhi_eq_goldenRatio : mixedPhi = Real.goldenRatio := rfl

theorem mixedPhi_sq : mixedPhi ^ 2 = mixedPhi + 1 := by
  rw [mixedPhi_eq_goldenRatio]; exact Real.goldenRatio_sq

/-- `φ^n ≤ F_{n+2}`. -/
theorem mixed_phi_pow_le_fib (n : ℕ) : mixedPhi ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · have : mixedPhi ≤ 2 := by
        unfold mixedPhi
        have : Real.sqrt 5 ≤ 3 := by
          rw [show (3 : ℝ) = Real.sqrt 9 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      simpa [Nat.fib_add_two] using this
    · have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      rw [show n + 2 + 2 = (n + 2) + 2 by ring, Nat.fib_add_two, Nat.cast_add,
        show n + 2 + 1 = n + 1 + 2 by ring]
      have : mixedPhi ^ (n + 2) = mixedPhi ^ (n + 1) + mixedPhi ^ n := by
        rw [pow_succ, pow_succ, mul_assoc, ← sq, mixedPhi_sq]; ring
      rw [this, add_comm (Nat.fib (n + 2) : ℝ)]
      linarith

/-! ## Zeckendorf digits -/

theorem mixed_zeckendorf_nodup (y : ℕ) : (Nat.zeckendorf y).Nodup := by
  have h := Nat.isZeckendorfRep_zeckendorf y
  unfold List.IsZeckendorfRep at h
  have : Trans (fun a b : ℕ => b + 2 ≤ a) (fun a b : ℕ => b + 2 ≤ a)
      (fun a b : ℕ => b + 2 ≤ a) := ⟨fun h1 h2 => by omega⟩
  have hp := (List.isChain_iff_pairwise.mp h)
  have hl := (List.pairwise_append.mp hp).1
  exact hl.imp (fun h => by omega)

theorem mixed_fib_le_of_mem {y i : ℕ} (hi : i ∈ Nat.zeckendorf y) : Nat.fib i ≤ y := by
  have h := Nat.sum_zeckendorf_fib y
  have : Nat.fib i ≤ ((Nat.zeckendorf y).map Nat.fib).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hi)
  omega

theorem mixed_two_le_of_mem {y i : ℕ} (hi : i ∈ Nat.zeckendorf y) : 2 ≤ i := by
  have h := Nat.isZeckendorfRep_zeckendorf y
  unfold List.IsZeckendorfRep at h
  have : Trans (fun a b : ℕ => b + 2 ≤ a) (fun a b : ℕ => b + 2 ≤ a)
      (fun a b : ℕ => b + 2 ≤ a) := ⟨fun h1 h2 => by omega⟩
  have hp := (List.isChain_iff_pairwise.mp h)
  have := (List.pairwise_append.mp hp).2.2 i hi 0 (by simp)
  omega

/-- Every Zeckendorf index `i` of `y` satisfies `φ^{i−2} ≤ y`. -/
theorem mixed_phi_pow_le_of_mem {y i : ℕ} (hi : i ∈ Nat.zeckendorf y) :
    mixedPhi ^ (i - 2) ≤ (y : ℝ) := by
  have h2 := mixed_two_le_of_mem hi
  have := mixed_phi_pow_le_fib (i - 2)
  rw [show i - 2 + 2 = i by omega] at this
  exact this.trans (by exact_mod_cast mixed_fib_le_of_mem hi)

/-- `z(y) = ∑_{i < N} δ_i(y)` when all indices are below `N`. -/
theorem mixed_zeckSum_eq_sum {y N : ℕ} (hN : ∀ i ∈ Nat.zeckendorf y, i < N) :
    zeckSum y = ∑ i ∈ Finset.range N, zeckDigit y i := by
  classical
  unfold zeckSum zeckDigit
  rw [Finset.sum_boole, ← List.toFinset_card_of_nodup (mixed_zeckendorf_nodup y)]
  push_cast
  congr 1
  ext i
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact ⟨hN i h, h⟩
  · intro h; exact h.2

theorem mixed_zeckDigit_le_one (y i : ℕ) : zeckDigit y i ≤ 1 := by
  unfold zeckDigit; split_ifs <;> omega

theorem mixed_zeckDigit_eq_zero {y i : ℕ} (h : ∀ j ∈ Nat.zeckendorf y, j < i) :
    zeckDigit y i = 0 := by
  unfold zeckDigit
  exact ite_eq_right_iff.mpr fun hi => absurd (h i hi) (lt_irrefl _)

/-! ## Ordinary digits -/

theorem mixed_ordDigit_le {q : ℕ} (hq : 2 ≤ q) (y j : ℕ) : ordDigit q y j ≤ q - 1 := by
  unfold ordDigit
  have := Nat.mod_lt (y / q ^ j) (by omega : 0 < q)
  omega

theorem mixed_ordDigit_eq_zero {q y j : ℕ} (hy : y < q ^ j) : ordDigit q y j = 0 := by
  unfold ordDigit
  rw [Nat.div_eq_of_lt hy, Nat.zero_mod]

/-- `s_q(y) = ∑_{j < N} d_j(y)` for `y < q^N`. -/
theorem mixed_digitSum_eq_sum {q : ℕ} (hq : 2 ≤ q) :
    ∀ (N y : ℕ), y < q ^ N → digitSum q y = ∑ j ∈ Finset.range N, ordDigit q y j := by
  intro N
  induction N with
  | zero =>
    intro y hy
    have : y = 0 := by simpa using hy
    simp [this]
  | succ N ih =>
    intro y hy
    rw [Finset.sum_range_succ']
    by_cases hy0 : y = 0
    · subst hy0; simp [ordDigit]
    · have hdig : digitSum q y = y % q + digitSum q (y / q) := by
        unfold GelfondSarnak.digitSum
        rw [Nat.digits_def' (by omega : 1 < q) (Nat.pos_of_ne_zero hy0), List.sum_cons]
      have hy' : y / q < q ^ N := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [pow_succ] at hy; exact hy
      rw [hdig, ih (y / q) hy']
      have : ∀ j ∈ Finset.range N, ordDigit q (y / q) j = ordDigit q y (j + 1) := by
        intro j _
        unfold ordDigit
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [Finset.sum_congr rfl this]
      simp [ordDigit, add_comm]

/-! ## Retained ranges as intervals -/

/-- The retained heights `w ≤ h c ≤ L − w` (`c > 0`, `0 ≤ w ≤ L`) form the integer interval
`[⌈w/c⌉, ⌊(L − w)/c⌋]`. -/
theorem mixed_retained_eq_Icc (c w L : ℝ) (hc : 0 < c) (hw : 0 ≤ w) (hwL : w ≤ L) :
    (Finset.range (⌊L / c⌋₊ + 1)).filter (fun h : ℕ => w ≤ (h : ℝ) * c ∧ (h : ℝ) * c ≤ L - w) =
      Finset.Icc ⌈w / c⌉₊ ⌊(L - w) / c⌋₊ := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  have hLw : 0 ≤ (L - w) / c := div_nonneg (by linarith) hc.le
  rw [Nat.ceil_le, Nat.le_floor_iff hLw, div_le_iff₀ hc, le_div_iff₀ hc]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1, h2⟩
    have : (h : ℝ) ≤ L / c := by rw [le_div_iff₀ hc]; linarith
    have := (Nat.le_floor_iff (div_nonneg (by linarith) hc.le)).mpr this
    omega

theorem mixed_zeckRetained_eq (η L : ℝ) (hw : 0 ≤ mixedW η L) (hwL : mixedW η L ≤ L) :
    zeckRetained η L = Finset.Icc ⌈mixedW η L / Real.log mixedPhi⌉₊
      ⌊(L - mixedW η L) / Real.log mixedPhi⌋₊ :=
  mixed_retained_eq_Icc _ _ _ mixed_log_phi_pos hw hwL

theorem mixed_ordRetained_eq {q : ℕ} (hq : 2 ≤ q) (η L : ℝ) (hw : 0 ≤ mixedW η L)
    (hwL : mixedW η L ≤ L) :
    ordRetained q η L = Finset.Icc ⌈mixedW η L / Real.log (q : ℝ)⌉₊
      ⌊(L - mixedW η L) / Real.log (q : ℝ)⌋₊ :=
  mixed_retained_eq_Icc _ _ _ (mixed_log_q_pos hq) hw hwL

/-! ## Truncation bounds -/

/-- Digits `δ ≤ D` vanishing from `N` on: the digits at indices `h − 1`, `h ∈ [lo, hi]`
(`lo ≥ 1`), differ from the full sum by at most `D((lo − 1) + (N − hi))`. -/
theorem mixed_truncation_nat (δ : ℕ → ℕ) (D N lo hi : ℕ) (hD : ∀ i, δ i ≤ D)
    (hN : ∀ i, N ≤ i → δ i = 0) (hlo : 1 ≤ lo) :
    ∑ h ∈ Finset.Icc lo hi, δ (h - 1) ≤ ∑ i ∈ Finset.range N, δ i ∧
      ∑ i ∈ Finset.range N, δ i ≤ ∑ h ∈ Finset.Icc lo hi, δ (h - 1) +
        D * ((lo - 1) + (N - hi)) := by
  -- shift the retained sum
  have hshift : ∑ h ∈ Finset.Icc lo hi, δ (h - 1) = ∑ i ∈ Finset.Ico (lo - 1) hi, δ i := by
    rcases Nat.lt_or_ge hi lo with hlt | hle
    · rw [Finset.Icc_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
      simp
    · rw [show Finset.Icc lo hi = Finset.Ico (lo - 1 + 1) (hi + 1) by
        ext x; simp; omega]
      rw [← Finset.sum_Ico_add']
      simp
  rw [hshift]
  set M := max N hi with hM
  have hfull : ∑ i ∈ Finset.range N, δ i = ∑ i ∈ Finset.range M, δ i := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive δ (Nat.zero_le N) (le_max_left N hi)]
    have : ∑ i ∈ Finset.Ico N M, δ i = 0 :=
      Finset.sum_eq_zero fun i hi => hN i (Finset.mem_Ico.mp hi).1
    rw [this, add_zero]
  rw [hfull]
  rcases Nat.lt_or_ge hi (lo - 1) with hlt | hle
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty, zero_add, Nat.zero_le, true_and]
    calc ∑ i ∈ Finset.range M, δ i ≤ ∑ _i ∈ Finset.range M, D := Finset.sum_le_sum fun i _ => hD i
      _ = D * M := by simp [mul_comm]
      _ ≤ D * ((lo - 1) + (N - hi)) := by
          apply Nat.mul_le_mul_left
          omega
  · have hsplit : ∑ i ∈ Finset.range M, δ i = ∑ i ∈ Finset.range (lo - 1), δ i +
        ∑ i ∈ Finset.Ico (lo - 1) hi, δ i + ∑ i ∈ Finset.Ico hi M, δ i := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive δ (Nat.zero_le _) hle,
        Finset.sum_Ico_consecutive δ (Nat.zero_le _) (le_max_right N hi)]
    rw [hsplit]
    have h1 : ∑ i ∈ Finset.range (lo - 1), δ i ≤ D * (lo - 1) := by
      calc ∑ i ∈ Finset.range (lo - 1), δ i ≤ ∑ _i ∈ Finset.range (lo - 1), D :=
            Finset.sum_le_sum fun i _ => hD i
        _ = D * (lo - 1) := by simp [mul_comm]
    have h2 : ∑ i ∈ Finset.Ico hi M, δ i ≤ D * (N - hi) := by
      calc ∑ i ∈ Finset.Ico hi M, δ i ≤ ∑ _i ∈ Finset.Ico hi M, D :=
            Finset.sum_le_sum fun i _ => hD i
        _ = D * (M - hi) := by simp [mul_comm]
        _ ≤ D * (N - hi) := by apply Nat.mul_le_mul_left; omega
    constructor
    · omega
    · nlinarith

end GelfondSarnak.LocalLaws

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- The real form of the truncation: the centred full digit sum minus the centred retained sum is
`O(w)`, uniformly for digits `δ ≤ D` vanishing from `N ≤ (L + κ)/c + 3` on. -/
theorem mixed_truncation_real (δ : ℕ → ℕ) (D N : ℕ) (c w L κ μ : ℝ) (hc : 0 < c)
    (hw1 : 1 ≤ w) (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (hD : ∀ i, δ i ≤ D)
    (hN : ∀ i, N ≤ i → δ i = 0) (hNb : (N : ℝ) ≤ (L + κ) / c + 3) :
    |(∑ i ∈ Finset.range N, (δ i : ℝ)) - μ * (L / c) -
        ∑ h ∈ Finset.Icc ⌈w / c⌉₊ ⌊(L - w) / c⌋₊, ((δ (h - 1) : ℝ) - μ)| ≤
      D * (2 * w / c + κ / c + 4) + μ * (2 * w / c + 1) := by
  set lo := ⌈w / c⌉₊ with hlo
  set hi := ⌊(L - w) / c⌋₊ with hhi
  have hwc : 0 < w / c := div_pos (by linarith) hc
  have hlo1 : 1 ≤ lo := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hwc).ne'
  have hlo2 : (lo : ℝ) < w / c + 1 := Nat.ceil_lt_add_one hwc.le
  have hhi2 : (L - w) / c < (hi : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨hA, hB⟩ := mixed_truncation_nat δ D N lo hi hD hN hlo1
  set F := ∑ i ∈ Finset.range N, δ i
  set R := ∑ h ∈ Finset.Icc lo hi, δ (h - 1)
  have hF : (∑ i ∈ Finset.range N, (δ i : ℝ)) = (F : ℝ) := by push_cast [F]; rfl
  have hR : ∑ h ∈ Finset.Icc lo hi, ((δ (h - 1) : ℝ) - μ) =
      (R : ℝ) - μ * ((Finset.Icc lo hi).card : ℝ) := by
    rw [Finset.sum_sub_distrib]
    push_cast [R]
    simp [mul_comm]
  rw [hF, hR]
  -- the truncation
  have hlo' : ((lo - 1 : ℕ) : ℝ) ≤ w / c := by
    rw [Nat.cast_sub hlo1, Nat.cast_one]; linarith
  have hNhi : ((N - hi : ℕ) : ℝ) ≤ (κ + w) / c + 4 := by
    rcases Nat.lt_or_ge N hi with hlt | hge
    · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
      have : 0 ≤ (κ + w) / c := div_nonneg (by linarith) hc.le
      linarith
    · rw [Nat.cast_sub hge]
      have : (L + κ) / c + 3 - ((L - w) / c - 1) = (κ + w) / c + 4 := by
        field_simp; ring
      linarith
  have hFR : (R : ℝ) ≤ F := by exact_mod_cast hA
  have hFR2 : (F : ℝ) - R ≤ D * (2 * w / c + κ / c + 4) := by
    have h := (show ((F : ℕ) : ℝ) ≤ ((R + D * ((lo - 1) + (N - hi)) : ℕ) : ℝ) by
      exact_mod_cast hB)
    push_cast at h
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have : (D : ℝ) * (((lo - 1 : ℕ) : ℝ) + ((N - hi : ℕ) : ℝ)) ≤
        D * (2 * w / c + κ / c + 4) := by
      apply mul_le_mul_of_nonneg_left _ hD0
      have : (κ + w) / c = κ / c + w / c := by ring
      have : 2 * w / c = w / c + w / c := by ring
      linarith
    rw [Nat.cast_sub hlo1, Nat.cast_one] at this
    by_cases hNh : hi ≤ N
    · rw [Nat.cast_sub hNh] at this
      have h' : (F : ℝ) ≤ R + D * ((lo : ℝ) - 1 + ((N : ℝ) - hi)) := by
        have := h
        rwa [Nat.cast_sub hlo1, Nat.cast_one, Nat.cast_sub hNh] at this
      linarith
    · push_neg at hNh
      rw [Nat.sub_eq_zero_of_le hNh.le, Nat.cast_zero] at this
      have h' : (F : ℝ) ≤ R + D * ((lo : ℝ) - 1 + 0) := by
        have := h
        rwa [Nat.cast_sub hlo1, Nat.cast_one, Nat.sub_eq_zero_of_le hNh.le, Nat.cast_zero] at this
      linarith
  -- the count of retained heights
  have hcard : (((Finset.Icc lo hi).card : ℕ) : ℝ) = ((hi + 1 - lo : ℕ) : ℝ) := by
    rw [Nat.card_Icc]
  have hcard1 : (L - 2 * w) / c - 1 ≤ (((Finset.Icc lo hi).card : ℕ) : ℝ) := by
    rw [hcard]
    have : ((hi : ℝ) + 1 - lo) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by
      rcases Nat.lt_or_ge (hi + 1) lo with hlt | hge
      · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
        have : ((hi + 1 : ℕ) : ℝ) < lo := by exact_mod_cast hlt
        push_cast at this; linarith
      · rw [Nat.cast_sub hge]; push_cast; linarith
    have h2 : (L - 2 * w) / c = (L - w) / c - w / c := by field_simp; ring
    linarith
  have hcard2 : (((Finset.Icc lo hi).card : ℕ) : ℝ) ≤ L / c + 1 := by
    rw [hcard]
    rcases Nat.lt_or_ge (hi + 1) lo with hlt | hge
    · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
      have : 0 ≤ L / c := div_nonneg hL hc.le
      linarith
    · rw [Nat.cast_sub hge]; push_cast
      have hlo0 : w / c ≤ lo := Nat.le_ceil _
      have hhi0 : (hi : ℝ) ≤ (L - w) / c ∨ hi = 0 := by
        by_cases h0 : 0 ≤ (L - w) / c
        · left; exact Nat.floor_le h0
        · right; push_neg at h0; exact Nat.floor_eq_zero.mpr (by linarith)
      rcases hhi0 with h | h
      · have : (L - w) / c ≤ L / c := by
          apply div_le_div_of_nonneg_right _ hc.le; linarith
        linarith
      · rw [h]; push_cast
        have : 0 ≤ L / c := div_nonneg hL hc.le
        linarith
  have hdiff : |L / c - (((Finset.Icc lo hi).card : ℕ) : ℝ)| ≤ 2 * w / c + 1 := by
    rw [abs_le]
    have h2 : (L - 2 * w) / c = L / c - 2 * w / c := by field_simp
    have hwc2 : 0 ≤ 2 * w / c := by positivity
    constructor <;> linarith
  have heq : (F : ℝ) - μ * (L / c) - ((R : ℝ) - μ * (((Finset.Icc lo hi).card : ℕ) : ℝ)) =
      ((F : ℝ) - R) - μ * (L / c - (((Finset.Icc lo hi).card : ℕ) : ℝ)) := by ring
  rw [heq]
  calc |((F : ℝ) - R) - μ * (L / c - (((Finset.Icc lo hi).card : ℕ) : ℝ))|
      ≤ |(F : ℝ) - R| + |μ * (L / c - (((Finset.Icc lo hi).card : ℕ) : ℝ))| := abs_sub _ _
    _ ≤ D * (2 * w / c + κ / c + 4) + μ * (2 * w / c + 1) := by
        rw [abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg hμ]
        have := mul_le_mul_of_nonneg_left hdiff hμ
        linarith

end GelfondSarnak.LocalLaws
