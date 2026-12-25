import GelfondSarnak.LocalLaws.FibCellsB

/-!
# Exact Fibonacci geometry: the polygons

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-cells`, (cllt:fibonacci-polygon):
`fibCellsPolygon_holds : FibCellsPolygon`.

In the coordinates `λ₁(y) = F_{h+1} y₀ + F_h y₁`, `λ₂(y) = y₁ - y₀/φ` the cell of a word `w` on
`[a, h)` is the box `[M, M+R) × [b, 1)`. For an integer vector `n` the second coordinate satisfies
`φ^{-h} λ₂(n) = J(n) - (-1)^h λ₁(n)/φ` with an integer `J(n)` (`fib_lam2_castZ`), and
`n ↦ (λ₁(n), J(n))` is a bijection of `ℤ²` (Cassini). The tiling of `ℝ²` by the translates of
the cells therefore reduces to the partition of the circle by the arcs of level `h`
(`fib_read_partition`): for even `h` this is `fib_arc_partition` (arcs `[left, right)`), for odd
`h` the same arcs with the other endpoint convention `(left, right]` (`fib_arcIoc_partition`,
derived from the first by a limiting argument). The integer points `p_h(v)` never lie on an arc
endpoint that matters (`fib_readI_phi`, by the irrationality of `φ`), and on cell interiors the
reading of `L_h(x)` is the circle reading (`fib_polygon_reads_line`).
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### Coordinates adapted to the polygons -/

/-- `λ₁(y) = F_{h+1} y₀ + F_h y₁`. -/
def fibLam1 (h : ℕ) (y : Fin 2 → ℝ) : ℝ := (Nat.fib (h + 1) : ℝ) * y 0 + (Nat.fib h : ℝ) * y 1

/-- `λ₂(y) = y₁ - y₀/φ`. -/
def fibLam2 (y : Fin 2 → ℝ) : ℝ := y 1 - y 0 / φ

/-- `λ₁` on integer vectors. -/
def fibLamZ (h : ℕ) (n : Fin 2 → ℤ) : ℤ := Nat.fib (h + 1) * n 0 + Nat.fib h * n 1

/-- The integer `J(n) = (-1)^h (F_h n₀ + F_{h-1} n₁)` with `φ^{-h} λ₂(n) = J(n) - (-1)^h λ₁(n)/φ`.
-/
def fibJ (h : ℕ) (n : Fin 2 → ℤ) : ℤ := (-1) ^ h * (Nat.fib h * n 0 + Nat.fib (h - 1) * n 1)

lemma fib_phi_inv_eq : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenRatio]; ring

lemma fibLam1_sub (h : ℕ) (y : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
    fibLam1 h (y - fibCastZ n) = fibLam1 h y - fibLamZ h n := by
  simp only [fibLam1, fibLamZ, fibCastZ, Pi.sub_apply]; push_cast; ring

lemma fibLam2_sub (y z : Fin 2 → ℝ) : fibLam2 (y - z) = fibLam2 y - fibLam2 z := by
  simp only [fibLam2, Pi.sub_apply]; ring

lemma fib_lam2_castZ (h : ℕ) (hh : 1 ≤ h) (n : Fin 2 → ℤ) :
    φ⁻¹ ^ h * fibLam2 (fibCastZ n) = fibJ h n - (-1) ^ h * fibLamZ h n * (φ - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  simp only [fibLam2, fibJ, fibLamZ, fibCastZ]
  rw [fib_phi_neg_pow, div_eq_mul_inv _ φ, fib_phi_inv_eq, show k + 1 - 1 = k by omega,
    show k + 1 + 1 = k + 2 by omega]
  push_cast
  have h2 := Real.goldenRatio_sq
  have hf : (Nat.fib (k + 2) : ℝ) = Nat.fib k + Nat.fib (k + 1) := by
    rw [Nat.fib_add_two]; push_cast; ring
  rw [hf]
  linear_combination (-1) ^ (k + 1) * ((n 0 : ℝ) * Nat.fib (k + 1)) * h2

/-- Cassini: `F_{h+1} F_{h-1} - F_h² = (-1)^h`. -/
lemma fib_cassini (k : ℕ) :
    (Nat.fib (k + 2) : ℤ) * Nat.fib k - (Nat.fib (k + 1) : ℤ) ^ 2 = (-1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega]
    have e1 : (Nat.fib (k + 3) : ℤ) = Nat.fib (k + 2) + Nat.fib (k + 1) := by
      rw [show k + 3 = (k + 1) + 2 by omega, Nat.fib_add_two]; push_cast; ring
    have e2 : (Nat.fib (k + 2) : ℤ) = Nat.fib (k + 1) + Nat.fib k := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [e1, pow_succ]
    linear_combination (-1 : ℤ) * ih - (Nat.fib (k + 2) : ℤ) * e2

lemma fib_lamJ_solve (h : ℕ) (hh : 1 ≤ h) (k J' : ℤ) :
    ∃ n : Fin 2 → ℤ, fibLamZ h n = k ∧ fibJ h n = J' := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hc : (Nat.fib (m + 2) : ℤ) * Nat.fib m - (Nat.fib (m + 1) : ℤ) ^ 2 = (-1) ^ (m + 1) :=
    fib_cassini m
  have hs2 : ((-1 : ℤ) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
    rw [← pow_two, ← pow_mul]; exact Even.neg_one_pow ⟨m + 1, by ring⟩
  refine ⟨![(-1) ^ (m + 1) * (Nat.fib m * k - Nat.fib (m + 1) * ((-1) ^ (m + 1) * J')),
    (-1) ^ (m + 1) * (Nat.fib (m + 2) * ((-1) ^ (m + 1) * J') - Nat.fib (m + 1) * k)], ?_, ?_⟩
  · simp only [fibLamZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      show m + 1 + 1 = m + 2 by omega]
    linear_combination ((-1) ^ (m + 1) * k) * hc + k * hs2
  · simp only [fibJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      show m + 1 - 1 = m by omega]
    linear_combination (((-1 : ℤ) ^ (m + 1)) ^ 3 * J') * hc +
      J' * ((-1) ^ (m + 1) * (-1) ^ (m + 1) + 1) * hs2

lemma fib_lamJ_inj (h : ℕ) (hh : 1 ≤ h) (n n' : Fin 2 → ℤ) (h1 : fibLamZ h n = fibLamZ h n')
    (h2 : fibJ h n = fibJ h n') : n = n' := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hc : (Nat.fib (m + 2) : ℤ) * Nat.fib m - (Nat.fib (m + 1) : ℤ) ^ 2 = (-1) ^ (m + 1) :=
    fib_cassini m
  have hs : ((-1 : ℤ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [fibLamZ, fibJ, show m + 1 + 1 = m + 2 by omega, show m + 1 - 1 = m by omega] at h1 h2
  have h2' : (Nat.fib (m + 1) : ℤ) * n 0 + Nat.fib m * n 1 =
      Nat.fib (m + 1) * n' 0 + Nat.fib m * n' 1 := mul_left_cancel₀ hs h2
  have e0 : (-1) ^ (m + 1) * (n 0 - n' 0) = 0 := by
    linear_combination (Nat.fib m : ℤ) * h1 - (Nat.fib (m + 1) : ℤ) * h2' - (n 0 - n' 0) * hc
  have e1 : (-1) ^ (m + 1) * (n 1 - n' 1) = 0 := by
    linear_combination (Nat.fib (m + 2) : ℤ) * h2' - (Nat.fib (m + 1) : ℤ) * h1 - (n 1 - n' 1) * hc
  have f0 := (mul_eq_zero.1 e0).resolve_left hs
  have f1 := (mul_eq_zero.1 e1).resolve_left hs
  funext i; fin_cases i
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

/-! ### The arcs in the second coordinate -/

/-- The condition `b φ^{-h} ≤ t < φ^{-h}` with `b = -φ` (`c = 0`) or `-φ^{-1}` (`c ≠ 0`). -/
def FibArcI (h c : ℕ) (t : ℝ) : Prop :=
  (if c = 0 then -φ else -φ⁻¹) * φ⁻¹ ^ h ≤ t ∧ t < φ⁻¹ ^ h

lemma fib_zpow_one_sub' (h : ℕ) : φ ^ (1 - (h : ℤ)) = φ * φ⁻¹ ^ h := by
  rw [zpow_sub₀ Real.goldenRatio_ne_zero, zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]

lemma fib_zpow_neg_one_sub (h : ℕ) : φ ^ (-1 - (h : ℤ)) = φ⁻¹ * φ⁻¹ ^ h := by
  rw [show -1 - (h : ℤ) = -((h + 1 : ℕ) : ℤ) by push_cast; ring, fib_zpow_neg_nat, pow_succ']

lemma fibArcI_even (h c : ℕ) (he : Even h) (t : ℝ) : FibArcI h c t ↔ t ∈ fibArc h c := by
  unfold FibArcI fibArc fibArcLeft fibArcRight
  simp only [he, ↓reduceIte]
  rw [fib_zpow_neg_nat, fib_zpow_one_sub', fib_zpow_neg_one_sub,
    Set.mem_Ico]
  by_cases hc : c = 0 <;> simp only [hc, ↓reduceIte, neg_mul]

lemma fibArcI_odd (h c : ℕ) (ho : ¬ Even h) (t : ℝ) :
    FibArcI h c t ↔ -t ∈ Set.Ioc (fibArcLeft h c) (fibArcRight h c) := by
  unfold FibArcI fibArcLeft fibArcRight
  simp only [ho, ↓reduceIte]
  rw [fib_zpow_neg_nat, fib_zpow_one_sub', fib_zpow_neg_one_sub,
    Set.mem_Ioc]
  by_cases hc : c = 0 <;> simp only [hc, ↓reduceIte, neg_mul] <;> constructor <;>
    rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma fibArcI_len (h c : ℕ) (hh : 2 ≤ h) : (1 - (if c = 0 then -φ else -φ⁻¹)) * φ⁻¹ ^ h ≤ 1 := by
  have hr0 := fib_r_pos
  have hp : φ⁻¹ ^ h ≤ φ⁻¹ ^ 2 := pow_le_pow_of_le_one hr0.le fib_r_lt_one.le hh
  have e : (1 + φ) * φ⁻¹ ^ 2 = 1 := by
    rw [add_comm, ← Real.goldenRatio_sq, ← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero,
      one_pow]
  have hφ := Real.goldenRatio_pos
  have hp0 := pow_nonneg hr0.le h
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte, sub_neg_eq_add]
    nlinarith
  · simp only [hc, ↓reduceIte, sub_neg_eq_add]
    have : φ⁻¹ ≤ φ := by linarith [fib_r_lt_one, Real.one_lt_goldenRatio]
    nlinarith

lemma fibArcI_unique (h c : ℕ) (hh : 2 ≤ h) (t : ℝ) (N N' : ℤ) (h1 : FibArcI h c (t - N))
    (h2 : FibArcI h c (t - N')) : N = N' := by
  have hl := fibArcI_len h c hh
  unfold FibArcI at h1 h2
  have : |((N - N' : ℤ) : ℝ)| < 1 := by
    push_cast; rw [abs_lt]; constructor <;> nlinarith
  have : |N - N'| < 1 := by exact_mod_cast this
  rw [abs_lt] at this; omega

/-! ### The arcs with the other endpoint convention -/

/-- The arcs of `FibInArc` with the left endpoint excluded and the right one included. -/
def FibInArcIoc (h u : ℕ) (x : ℝ) : Prop :=
  ∃ n : ℤ, x - u * φ - n ∈ Set.Ioc (fibArcLeft h (fibDigit (h - 1) u))
    (fibArcRight h (fibDigit (h - 1) u))

lemma fib_arcIoc_partition (h : ℕ) (hh : 2 ≤ h) (x : ℝ) :
    ∃! u, u < Nat.fib h ∧ FibInArcIoc h u x := by
  set L : ℕ → ℝ := fun u => fibArcLeft h (fibDigit (h - 1) u) with hL
  set R : ℕ → ℝ := fun u => fibArcRight h (fibDigit (h - 1) u) with hR
  have hpos : 0 < Nat.fib h := Nat.fib_pos.2 (by omega)
  -- uniqueness
  have huniq : ∀ u u', u < Nat.fib h → u' < Nat.fib h → FibInArcIoc h u x → FibInArcIoc h u' x →
      u = u' := by
    rintro u u' hu hu' ⟨n, hn1, hn2⟩ ⟨n', hn1', hn2'⟩
    set ε := min (x - u * φ - n - L u) (x - u' * φ - n' - L u') / 2 with hε
    have hε0 : 0 < ε := by
      rw [hε]; have := lt_min (sub_pos.2 hn1) (sub_pos.2 hn1'); linarith
    have hε1 : ε < x - u * φ - n - L u := by
      have := min_le_left (x - u * φ - n - L u) (x - u' * φ - n' - L u'); linarith
    have hε2 : ε < x - u' * φ - n' - L u' := by
      have := min_le_right (x - u * φ - n - L u) (x - u' * φ - n' - L u'); linarith
    have a1 : FibInArc h u (x - ε) := ⟨n, by constructor <;> simp only [hL, hR] at * <;> linarith⟩
    have a2 : FibInArc h u' (x - ε) := ⟨n', by constructor <;> simp only [hL, hR] at * <;> linarith⟩
    exact (fib_arc_partition h hh (x - ε)).unique ⟨hu, a1⟩ ⟨hu', a2⟩
  -- existence
  have hex : ∃ u, u < Nat.fib h ∧ FibInArcIoc h u x := by
    by_contra hno
    push Not at hno
    set nn : ℕ → ℤ := fun u => ⌈x - u * φ - L u⌉ - 1 with hnn
    set tt : ℕ → ℝ := fun u => x - u * φ - nn u with htt
    have ht1 : ∀ u, L u < tt u ∧ tt u ≤ L u + 1 := fun u => by
      simp only [htt, hnn]; push_cast
      constructor
      · linarith [Int.ceil_lt_add_one (x - u * φ - L u)]
      · linarith [Int.le_ceil (x - u * φ - L u)]
    have ht2 : ∀ u, u < Nat.fib h → R u < tt u := fun u hu => by
      by_contra hc; push Not at hc
      exact hno u hu ⟨nn u, (ht1 u).1, hc⟩
    have hne : (range (Nat.fib h)).Nonempty := ⟨0, mem_range.2 hpos⟩
    set δ := (range (Nat.fib h)).inf' hne (fun u => min (tt u - R u) (tt u - L u)) with hδ
    have hδ0 : 0 < δ := by
      rw [hδ, Finset.lt_inf'_iff]
      intro u hu
      exact lt_min (sub_pos.2 (ht2 u (mem_range.1 hu))) (sub_pos.2 (ht1 u).1)
    have hδu : ∀ u, u < Nat.fib h → δ ≤ tt u - R u := fun u hu =>
      (Finset.inf'_le _ (mem_range.2 hu)).trans (min_le_left _ _)
    obtain ⟨u, hu, m, hm1, hm2⟩ := (fib_arc_partition h hh (x - δ / 2)).exists
    have hval : x - δ / 2 - u * φ - m = tt u - δ / 2 + ((nn u - m : ℤ) : ℝ) := by
      simp only [htt]; push_cast; ring
    change L u ≤ x - δ / 2 - u * φ - m at hm1
    change x - δ / 2 - u * φ - m < R u at hm2
    rw [hval] at hm1 hm2
    have h3 := hδu u hu
    have h4 := ht1 u
    rcases lt_trichotomy (nn u - m) 0 with hneg | hzero | hpos'
    · have : ((nn u - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : nn u - m ≤ -1)
      linarith
    · rw [hzero, Int.cast_zero] at hm2; linarith
    · have : (1 : ℝ) ≤ ((nn u - m : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ nn u - m)
      linarith
  obtain ⟨u, hu, hux⟩ := hex
  exact ⟨u, ⟨hu, hux⟩, fun u' ⟨hu', hu'x⟩ => huniq u' u hu' hu hu'x hux⟩

/-! ### The reading of the second coordinate -/

/-- `t ≡ (-1)^h vφ + [b_v φ^{-h}, φ^{-h})` modulo `1`. -/
def FibReadI (h v : ℕ) (t : ℝ) : Prop :=
  ∃ N : ℤ, FibArcI h (fibDigit (h - 1) v) (t - (-1) ^ h * v * φ - N)

lemma fibReadI_even (h v : ℕ) (he : Even h) (t : ℝ) : FibReadI h v t ↔ FibInArc h v t := by
  unfold FibReadI FibInArc
  simp only [fibArcI_even h _ he, he.neg_one_pow, one_mul]

lemma fibReadI_odd (h v : ℕ) (ho : ¬ Even h) (t : ℝ) : FibReadI h v t ↔ FibInArcIoc h v (-t) := by
  unfold FibReadI FibInArcIoc
  have hneg : (-1 : ℝ) ^ h = -1 := (Nat.not_even_iff_odd.1 ho).neg_one_pow
  simp only [fibArcI_odd h _ ho, hneg]
  constructor
  · rintro ⟨N, hN⟩; exact ⟨-N, by push_cast; convert hN using 1; ring⟩
  · rintro ⟨N, hN⟩; exact ⟨-N, by push_cast; convert hN using 1; ring⟩

lemma fib_read_partition (h : ℕ) (hh : 2 ≤ h) (t : ℝ) : ∃! v, v < Nat.fib h ∧ FibReadI h v t := by
  by_cases he : Even h
  · simp only [fibReadI_even h _ he]; exact fib_arc_partition h hh t
  · simp only [fibReadI_odd h _ he]; exact fib_arcIoc_partition h hh (-t)

/-! ### Words on `[a, h)` and value blocks -/

lemma fibWordOf_legal' (a h y : ℕ) : FibLegalOn (fibWordOf a h y) a h := by
  refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · unfold fibWordOf; split_ifs
    · exact fibDigit_le_one _ _
    · omega
  · unfold fibWordOf
    by_cases h1 : a ≤ i ∧ i < h <;> by_cases h2 : a ≤ i + 1 ∧ i + 1 < h <;>
      simp only [h1, h2, ↓reduceIte] <;> simp [fibDigit_not_adj i y]
  · unfold fibWordOf; simp only [show ¬ (a ≤ i ∧ i < h) by omega, ↓reduceIte]

lemma fib_eq_fibLow (h v : ℕ) (hh : 1 ≤ h) (hv : v < Nat.fib h) : fibLow h v = v := by
  have hd := (fib_lt_fib_iff hh).1 hv
  exact fib_sum_digits fun i hi => by
    by_contra hc
    have := hd i (by omega); rw [fibDigit_eq_zero] at this; exact this hi

lemma fibLow_split (a h v : ℕ) (hah : a ≤ h) :
    fibLow h v = fibLow a v + ∑ i ∈ Ico a h, fibDigit i v * Nat.fib i := by
  unfold fibLow; rw [Finset.sum_range_add_sum_Ico _ hah]

lemma fibLow_lt_R (a v : ℕ) (ha : 2 ≤ a) : fibLow a v < Nat.fib (a - fibDigit a v) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (fibDigit_le_one a v) with h0 | h1
  · rw [h0, Nat.sub_zero]; exact fibLow_lt a v (by omega)
  · rw [h1]
    have hd : fibDigit (a - 1) v = 0 := by
      have := fibDigit_not_adj (a - 1) v
      rw [show a - 1 + 1 = a by omega, h1] at this
      have := fibDigit_le_one (a - 1) v; omega
    have : fibLow a v = fibLow (a - 1) v := by
      unfold fibLow
      rw [show a = a - 1 + 1 by omega, Finset.sum_range_succ, show a - 1 + 1 - 1 = a - 1 by omega,
        hd, zero_mul, add_zero]
    rw [this]; exact fibLow_lt (a - 1) v (by omega)

lemma fibWordVal_wordOf (a h v : ℕ) :
    fibWordVal (fibWordOf a h v) a h = ∑ i ∈ Ico a h, fibDigit i v * Nat.fib i := by
  unfold fibWordVal
  refine Finset.sum_congr rfl fun i hi => ?_
  have := mem_Ico.1 hi
  simp only [fibWordOf, this, and_self, ↓reduceIte]

/-- The values `v < F_h` with digits `w` on `[a, h)` lie in `[M_w, M_w + R_w)`. -/
lemma fib_block_of_digits (a h v : ℕ) (ha : 2 ≤ a) (hah : a < h) (hv : v < Nat.fib h) :
    fibWordVal (fibWordOf a h v) a h ≤ v ∧
      v + 1 ≤ fibWordVal (fibWordOf a h v) a h + fibPolyR (fibWordOf a h v) a := by
  have e := fibLow_split a h v hah.le
  rw [fib_eq_fibLow h v (by omega) hv] at e
  rw [fibWordVal_wordOf]
  have hR : fibPolyR (fibWordOf a h v) a = Nat.fib (a - fibDigit a v) := by
    unfold fibPolyR fibWordOf; simp only [le_refl, hah, and_self, ↓reduceIte]
  rw [hR]
  have := fibLow_lt_R a v ha
  omega

/-- Conversely, the integers in `[M_w, M_w + R_w)` are below `F_h` and have the digits `w` on
`[a, h)`. -/
lemma fib_digits_of_block (a h : ℕ) (w : ℕ → ℕ) (ha : 2 ≤ a) (hah : a < h)
    (hw : FibLegalOn w a h) (v : ℕ) (h1 : fibWordVal w a h ≤ v)
    (h2 : v < fibWordVal w a h + fibPolyR w a) : v < Nat.fib h ∧ fibWordOf a h v = w := by
  set M := fibWordVal w a h with hM
  set ρ := v - M with hρ
  have hρR : ρ < Nat.fib (a - w a) := by unfold fibPolyR at h2; omega
  have hρa : ρ < Nat.fib a := lt_of_lt_of_le hρR (Nat.fib_mono (by omega))
  set w'' : ℕ → ℕ := fun i => if i < a then fibDigit i ρ else w i with hw''
  have hleg : FibLegalOn w'' 2 h := by
    refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [hw'']; split_ifs
      · exact fibDigit_le_one _ _
      · exact hw.1 i
    · simp only [hw'']
      by_cases hi1 : i + 1 < a
      · simp only [hi1, show i < a by omega, ↓reduceIte]; exact fibDigit_not_adj i ρ
      · by_cases hi2 : i < a
        · simp only [hi1, hi2, ↓reduceIte]
          rintro ⟨hx, hy⟩
          have hia : i = a - 1 := by omega
          have hwa : w a = 1 := by rw [show i + 1 = a by omega] at hy; exact hy
          rw [hwa] at hρR
          have := (fib_lt_fib_iff (by omega)).1 hρR i (by omega)
          omega
        · simp only [hi1, hi2, ↓reduceIte]; exact hw.2.1 i
    · simp only [hw'']
      rcases hi with hi | hi
      · simp only [show i < a by omega, ↓reduceIte]; exact fibDigit_small hi
      · simp only [show ¬ i < a by omega, ↓reduceIte]; exact hw.2.2 i (Or.inr hi)
  have hval : fibWordVal w'' 2 h = v := by
    unfold fibWordVal
    rw [← Finset.sum_Ico_consecutive _ (show 2 ≤ a by omega) hah.le]
    have e1 : ∑ i ∈ Ico 2 a, w'' i * Nat.fib i = ρ := by
      have hs := fib_eq_fibLow a ρ (by omega) hρa
      unfold fibLow at hs
      rw [← hs, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 2 by omega)
        (show 2 ≤ a by omega)]
      rw [Finset.sum_eq_zero (s := Ico 0 2) (fun i hi => by
        rw [fibDigit_small (mem_Ico.1 hi).2, zero_mul]), zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hw'', (mem_Ico.1 hi).2, ↓reduceIte]
    have e2 : ∑ i ∈ Ico a h, w'' i * Nat.fib i = M := by
      rw [hM]; unfold fibWordVal
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hw'', show ¬ i < a by have := mem_Ico.1 hi; omega, ↓reduceIte]
    rw [e1, e2]; omega
  have hdig := fib_word_digits hleg le_rfl
  rw [hval] at hdig
  refine ⟨?_, ?_⟩
  · rw [fib_lt_fib_iff (by omega)]
    intro i hi; rw [hdig]; exact hleg.2.2 i (Or.inr hi)
  · funext i
    unfold fibWordOf
    by_cases hi : a ≤ i ∧ i < h
    · simp only [hi, and_self, ↓reduceIte, hdig, hw'', show ¬ i < a by omega]
    · simp only [hi, ↓reduceIte]
      exact (hw.2.2 i (by omega)).symm

/-! ### Polygon membership in adapted coordinates -/

lemma fib_mem_polygon (w : ℕ → ℕ) (a h : ℕ) (z : Fin 2 → ℝ) :
    z ∈ fibPolygon w a h ↔ ((fibWordVal w a h : ℝ) ≤ fibLam1 h z ∧
      fibLam1 h z < fibWordVal w a h + fibPolyR w a) ∧
      FibArcI h (w (h - 1)) (φ⁻¹ ^ h * fibLam2 z) := by
  have hr := pow_pos fib_r_pos h
  unfold fibPolygon FibArcI fibPolyB fibLam1 fibLam2
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩
    · rw [mul_comm _ (φ⁻¹ ^ h)]; exact mul_le_mul_of_nonneg_left h3 hr.le
    · calc φ⁻¹ ^ h * (z 1 - z 0 / φ) < φ⁻¹ ^ h * 1 := mul_lt_mul_of_pos_left h4 hr
        _ = φ⁻¹ ^ h := mul_one _
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [mul_comm _ (φ⁻¹ ^ h)] at h3; exact le_of_mul_le_mul_left h3 hr
    · have : φ⁻¹ ^ h * (z 1 - z 0 / φ) < φ⁻¹ ^ h * 1 := by rw [mul_one]; exact h4
      exact lt_of_mul_lt_mul_left this hr.le

/-- The circle point of `y` in the second coordinate. -/
def fibPolyX (h : ℕ) (y : Fin 2 → ℝ) : ℝ :=
  φ⁻¹ ^ h * fibLam2 y + (-1) ^ h * (⌊fibLam1 h y⌋ : ℝ) * φ

lemma fib_polyX_identity (h : ℕ) (hh : 1 ≤ h) (y : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
    φ⁻¹ ^ h * fibLam2 (y - fibCastZ n) =
      fibPolyX h y - (-1) ^ h * ((⌊fibLam1 h y⌋ - fibLamZ h n : ℤ) : ℝ) * φ -
        ((fibJ h n + (-1) ^ h * fibLamZ h n : ℤ) : ℝ) := by
  rw [fibLam2_sub, mul_sub, fib_lam2_castZ h hh n, fibPolyX]
  push_cast; ring

/-- The solutions of the tiling problem. -/
lemma fib_tiling_solution (a h : ℕ) (ha : 2 ≤ a) (hah : a < h) (y : Fin 2 → ℝ) (w : ℕ → ℕ)
    (n : Fin 2 → ℤ) (hw : FibLegalOn w a h) (hy : y - fibCastZ n ∈ fibPolygon w a h) :
    ∃ v : ℕ, v < Nat.fib h ∧ w = fibWordOf a h v ∧ ⌊fibLam1 h y⌋ - fibLamZ h n = v ∧
      FibArcI h (fibDigit (h - 1) v) (fibPolyX h y - (-1) ^ h * (v : ℝ) * φ -
        ((fibJ h n + (-1) ^ h * fibLamZ h n : ℤ) : ℝ)) := by
  rw [fib_mem_polygon, fibLam1_sub] at hy
  obtain ⟨⟨h1, h2⟩, h3⟩ := hy
  set V := ⌊fibLam1 h y⌋ - fibLamZ h n with hV
  have hfl : ⌊fibLam1 h y - fibLamZ h n⌋ = V := by rw [Int.floor_sub_intCast]
  have hV1 : (fibWordVal w a h : ℤ) ≤ V := by
    rw [← hfl]; exact Int.le_floor.2 (by push_cast; exact h1)
  have hV2 : V < (fibWordVal w a h : ℤ) + fibPolyR w a := by
    rw [← hfl]; exact Int.floor_lt.2 (by push_cast; exact h2)
  have hV0 : 0 ≤ V := le_trans (Int.natCast_nonneg _) hV1
  obtain ⟨v, hv⟩ : ∃ v : ℕ, V = v := ⟨V.toNat, (Int.toNat_of_nonneg hV0).symm⟩
  rw [hv] at hV1 hV2
  have hv1 : fibWordVal w a h ≤ v := by exact_mod_cast hV1
  have hv2 : v < fibWordVal w a h + fibPolyR w a := by exact_mod_cast hV2
  obtain ⟨hvh, hwv⟩ := fib_digits_of_block a h w ha hah hw v hv1 hv2
  refine ⟨v, hvh, hwv.symm, hv, ?_⟩
  have hd : w (h - 1) = fibDigit (h - 1) v := by
    rw [← hwv]; unfold fibWordOf; simp only [show a ≤ h - 1 by omega, show h - 1 < h by omega, and_self, ↓reduceIte]
  rw [hd, fib_polyX_identity h (by omega),
    show ⌊fibLam1 h y⌋ - fibLamZ h n = (v : ℤ) by rw [← hV, hv]] at h3
  push_cast at h3 ⊢
  exact h3

/-- Paper: cllt:fibonacci-polygon, the projections of the cells tile `𝕋²` with multiplicity
one. -/
theorem fib_polygon_tiling (a h : ℕ) (ha : 2 ≤ a) (hah : a < h) (y : Fin 2 → ℝ) :
    ∃! p : (ℕ → ℕ) × (Fin 2 → ℤ), FibLegalOn p.1 a h ∧ y - fibCastZ p.2 ∈ fibPolygon p.1 a h := by
  obtain ⟨v, ⟨hv, N, hN⟩, -⟩ := fib_read_partition h (by omega) (fibPolyX h y)
  set k : ℤ := ⌊fibLam1 h y⌋ - v with hk
  obtain ⟨n, hn1, hn2⟩ := fib_lamJ_solve h (by omega) k (N - (-1) ^ h * k)
  refine ⟨(fibWordOf a h v, n), ⟨fibWordOf_legal' a h v, ?_⟩, ?_⟩
  · rw [fib_mem_polygon, fibLam1_sub]
    obtain ⟨hb1, hb2⟩ := fib_block_of_digits a h v ha hah hv
    have hfl := Int.floor_le (fibLam1 h y)
    have hfl2 := Int.lt_floor_add_one (fibLam1 h y)
    have hk' : (fibLamZ h n : ℝ) = ⌊fibLam1 h y⌋ - v := by rw [hn1, hk]; push_cast; ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : ((fibWordVal (fibWordOf a h v) a h : ℕ) : ℝ) ≤ v := by exact_mod_cast hb1
      rw [hk']; linarith
    · have : (v : ℝ) + 1 ≤ ((fibWordVal (fibWordOf a h v) a h : ℕ) : ℝ) +
          (fibPolyR (fibWordOf a h v) a : ℕ) := by exact_mod_cast hb2
      rw [hk']; linarith
    · have hd : fibWordOf a h v (h - 1) = fibDigit (h - 1) v := by
        unfold fibWordOf; simp only [show a ≤ h - 1 by omega, show h - 1 < h by omega, and_self, ↓reduceIte]
      change FibArcI h (fibWordOf a h v (h - 1)) (φ⁻¹ ^ h * fibLam2 (y - fibCastZ n))
      rw [hd, fib_polyX_identity h (by omega), hn1, hn2,
        show ⌊fibLam1 h y⌋ - k = v by rw [hk]; ring]
      have : N - (-1) ^ h * k + (-1) ^ h * k = N := by ring
      rw [this]; push_cast; exact hN
  · rintro ⟨w', n'⟩ ⟨hw', hy'⟩
    obtain ⟨v', hv'h, hw'v, hk2, hN'⟩ := fib_tiling_solution a h ha hah y w' n' hw' hy'
    have hvv : v' = v := (fib_read_partition h (by omega) (fibPolyX h y)).unique
      ⟨hv'h, _, hN'⟩ ⟨hv, N, hN⟩
    subst hvv
    have hkk : fibLamZ h n' = k := by rw [hk]; linarith
    have hNN := fibArcI_unique h _ (by omega) _ _ _ hN' hN
    have hJ : fibJ h n' = fibJ h n := by rw [hn2, hkk] at *; linarith
    have := fib_lamJ_inj h (by omega) n' n (by rw [hkk, hn1]) hJ
    simp only [Prod.mk.injEq]
    exact ⟨hw'v, this⟩

/-! ### The parallelogram description and the area -/

lemma fib_key_id (h : ℕ) :
    φ⁻¹ ^ (h + 1) * (φ * Nat.fib (h + 1) + Nat.fib h) = 1 := by
  rw [Real.goldenRatio_mul_fib_succ_add_fib, ← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero,
    one_pow]

lemma fib_reconstruct (h : ℕ) (y : Fin 2 → ℝ) :
    y = fibLam1 h y • fibP h 1 + ((-fibLam2 y) * φ ^ (-(h : ℤ))) • fibE h := by
  have hk := fib_key_id h
  have hrφ : φ⁻¹ * φ = 1 := inv_mul_cancel₀ Real.goldenRatio_ne_zero
  rw [pow_succ] at hk
  funext i
  fin_cases i
  · simp only [fibLam1, fibLam2, fibP, fibE, Fin.zero_eta, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, fib_zpow_neg_nat]
    rw [div_eq_mul_inv (y 0) φ]
    linear_combination (-(y 0)) * hk + (φ⁻¹ ^ h * y 0 * Nat.fib (h + 1)) * hrφ
  · simp only [fibLam1, fibLam2, fibP, fibE, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, fib_zpow_neg_nat,
      fib_zpow_neg_nat_sub_one]
    rw [div_eq_mul_inv (y 0) φ, pow_succ]
    linear_combination (-(y 1)) * hk + (φ⁻¹ ^ h * y 1 * Nat.fib (h + 1)) * hrφ

lemma fib_lam_param (h : ℕ) (s t : ℝ) :
    fibLam1 h (s • fibP h 1 + (t * φ ^ (-(h : ℤ))) • fibE h) = s ∧
      fibLam2 (s • fibP h 1 + (t * φ ^ (-(h : ℤ))) • fibE h) = -t := by
  have hk := fib_key_id h
  have hrφ : φ⁻¹ * φ = 1 := inv_mul_cancel₀ Real.goldenRatio_ne_zero
  rw [pow_succ] at hk
  simp only [fibLam1, fibLam2, fibP, fibE, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, fib_zpow_neg_nat,
    fib_zpow_neg_nat_sub_one]
  rw [div_eq_mul_inv _ φ, pow_succ]
  constructor
  · linear_combination s * hk - (s * Nat.fib (h + 1) * φ⁻¹ ^ h) * hrφ
  · linear_combination (-t) * hk + (t * φ⁻¹ ^ h * Nat.fib (h + 1)) * hrφ

/-- Paper: cllt:fibonacci-polygon, the parallelogram `[M, M+R) d_h + (-1, -b] φ^{-h} e_h`. -/
lemma fib_polygon_param (w : ℕ → ℕ) (a h : ℕ) :
    fibPolygon w a h = {y | ∃ s t : ℝ, (fibWordVal w a h : ℝ) ≤ s ∧
        s < fibWordVal w a h + fibPolyR w a ∧ -1 < t ∧ t ≤ -fibPolyB w h ∧
        y = s • fibP h 1 + (t * φ ^ (-(h : ℤ))) • fibE h} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hy
    unfold fibPolygon at hy
    obtain ⟨h1, h2, h3, h4⟩ := hy
    refine ⟨fibLam1 h y, -fibLam2 y, h1, h2, ?_, ?_, fib_reconstruct h y⟩
    · unfold fibLam2; linarith
    · unfold fibLam2; linarith
  · rintro ⟨s, t, h1, h2, h3, h4, rfl⟩
    obtain ⟨e1, e2⟩ := fib_lam_param h s t
    unfold fibPolygon
    simp only [Set.mem_ofPred_eq]
    change fibWordVal w a h ≤ fibLam1 h _ ∧ fibLam1 h _ < _ ∧ fibPolyB w h ≤ fibLam2 _ ∧
      fibLam2 _ < 1
    rw [e1, e2]
    exact ⟨h1, h2, by linarith, by linarith⟩

/-- The linear map `y ↦ (λ₁(y), λ₂(y))`. -/
def fibLamMap (h : ℕ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' !![(Nat.fib (h + 1) : ℝ), (Nat.fib h : ℝ); -φ⁻¹, 1]

lemma fibLamMap_apply (h : ℕ) (y : Fin 2 → ℝ) :
    fibLamMap h y 0 = fibLam1 h y ∧ fibLamMap h y 1 = fibLam2 y := by
  simp only [fibLamMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', fibLam1, fibLam2]
  rw [div_eq_mul_inv (y 0) φ]
  refine ⟨trivial, ?_⟩
  ring

lemma fibLamMap_det (h : ℕ) : LinearMap.det (fibLamMap h) = φ ^ h := by
  rw [fibLamMap, LinearMap.det_toLin', Matrix.det_fin_two_of]
  have hk := fib_key_id h
  have hφ := Real.goldenRatio_ne_zero
  have hrφ : φ⁻¹ * φ = 1 := inv_mul_cancel₀ hφ
  rw [pow_succ] at hk
  have this : φ ^ h * φ⁻¹ ^ h = 1 := by rw [← mul_pow, mul_inv_cancel₀ hφ, one_pow]
  linear_combination (φ ^ h) * hk - (φ⁻¹ * (φ * Nat.fib (h + 1) + Nat.fib h)) * this -
    (Nat.fib (h + 1) : ℝ) * hrφ

/-- Paper: cllt:fibonacci-polygon, the area `R(1 - b)φ^{-h}`. -/
lemma fib_polygon_volume (w : ℕ → ℕ) (a h : ℕ) :
    volume (fibPolygon w a h) =
      ENNReal.ofReal (fibPolyR w a * (1 - fibPolyB w h) * φ ^ (-(h : ℤ))) := by
  have hpre : fibPolygon w a h = fibLamMap h ⁻¹' (Set.univ.pi fun i =>
      Set.Ico (![(fibWordVal w a h : ℝ), fibPolyB w h] i)
        (![(fibWordVal w a h : ℝ) + fibPolyR w a, 1] i)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Ico, (fibLamMap_apply h y).1,
      (fibLamMap_apply h y).2]
    unfold fibPolygon fibLam1 fibLam2
    simp only [Set.mem_ofPred_eq, and_assoc]
  have hdet : LinearMap.det (fibLamMap h) ≠ 0 := by
    rw [fibLamMap_det]; exact pow_ne_zero _ Real.goldenRatio_ne_zero
  rw [hpre, Measure.addHaar_preimage_linearMap _ hdet, Real.volume_pi_Ico, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_sub_cancel_left]
  rw [fibLamMap_det, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    fib_zpow_neg_nat, ← inv_pow, abs_of_pos (by positivity)]
  congr 1; ring

/-! ### Integer points and the line `L_h` -/

lemma fib_lam_fibP (h : ℕ) (v : ℝ) : fibLam1 h (fibP h v) = v ∧ fibLam2 (fibP h v) = 0 := by
  have hk := fib_key_id h
  have hrφ : φ⁻¹ * φ = 1 := inv_mul_cancel₀ Real.goldenRatio_ne_zero
  rw [pow_succ] at hk
  simp only [fibLam1, fibLam2, fibP, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, fib_zpow_neg_nat, fib_zpow_neg_nat_sub_one]
  rw [div_eq_mul_inv _ φ, pow_succ]
  constructor
  · linear_combination v * hk - (v * Nat.fib (h + 1) * φ⁻¹ ^ h) * hrφ
  · ring

lemma fib_lam_fibL (h : ℕ) (x : ℝ) :
    fibLam1 h (fibL h x) = 0 ∧ φ⁻¹ ^ h * fibLam2 (fibL h x) = (-1) ^ h * x := by
  have hk := fib_key_id h
  have hrφ : φ⁻¹ * φ = 1 := inv_mul_cancel₀ Real.goldenRatio_ne_zero
  rw [pow_succ] at hk
  simp only [fibLam1, fibLam2, fibL, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [div_eq_mul_inv _ φ]
  constructor
  · ring
  · linear_combination ((-1) ^ h * x) * hk - ((-1) ^ h * x * φ⁻¹ ^ h * Nat.fib (h + 1)) * hrφ

lemma fib_polyX_fibP (h v : ℕ) : fibPolyX h (fibP h v) = (-1) ^ h * v * φ := by
  unfold fibPolyX
  rw [(fib_lam_fibP h v).1, (fib_lam_fibP h v).2, Int.floor_natCast]
  push_cast; ring

lemma fib_polyX_fibL (h : ℕ) (x : ℝ) : fibPolyX h (fibL h x) = (-1) ^ h * x := by
  unfold fibPolyX
  rw [(fib_lam_fibL h x).1, (fib_lam_fibL h x).2, Int.floor_zero]
  push_cast; ring

/-- The integer point `vφ` reads the digits of `v` (both endpoint conventions). -/
lemma fib_readI_phi (h v : ℕ) (hh : 2 ≤ h) : FibReadI h (fibLow h v) ((-1) ^ h * v * φ) := by
  have hA := fibInArc_phi v h hh
  by_cases he : Even h
  · rw [fibReadI_even h _ he, he.neg_one_pow, one_mul, mul_comm]; exact hA
  · rw [fibReadI_odd h _ he]
    have hneg : (-1 : ℝ) ^ h = -1 := (Nat.not_even_iff_odd.1 he).neg_one_pow
    rw [hneg]
    obtain ⟨N, hN1, hN2⟩ := hA
    refine ⟨N, ?_, ?_⟩
    · rcases lt_or_eq_of_le hN1 with hlt | heq
      · convert hlt using 1; ring
      · exfalso
        have hL : fibArcLeft h (fibDigit (h - 1) (fibLow h v)) = -φ⁻¹ ^ h := by
          unfold fibArcLeft; simp only [he, ↓reduceIte, fib_zpow_neg_nat]
        rw [hL, fib_phi_neg_pow, hneg] at heq
        have hu := fibLow_lt h v (by omega)
        set m : ℤ := (v : ℤ) - fibLow h v + Nat.fib h with hm
        have hm0 : m ≠ 0 := by omega
        have : (m : ℝ) * φ = ((N + Nat.fib (h + 1) : ℤ) : ℝ) := by
          rw [hm]; push_cast; linarith
        exact (Real.goldenRatio_irrational.intCast_mul hm0).ne_int _ this
    · convert hN2.le using 1; ring

/-- The cells read the digits of the integer points. -/
lemma fib_polygon_reads_int (a h : ℕ) (ha : 2 ≤ a) (hah : a < h) (v : ℕ) (w : ℕ → ℕ)
    (hw : FibLegalOn w a h) (n : Fin 2 → ℤ) (hy : fibP h v - fibCastZ n ∈ fibPolygon w a h) :
    ∀ i, a ≤ i → i < h → fibDigit i v = w i := by
  obtain ⟨v', hv', hwv, -, hN⟩ := fib_tiling_solution a h ha hah _ w n hw hy
  rw [fib_polyX_fibP] at hN
  have hvv : v' = fibLow h v := (fib_read_partition h (by omega) _).unique ⟨hv', _, hN⟩
    ⟨fibLow_lt h v (by omega), fib_readI_phi h v (by omega)⟩
  intro i hi1 hi2
  rw [hwv, hvv]
  unfold fibWordOf
  simp only [hi1, hi2, and_self, ↓reduceIte, fibDigit_fibLow]

lemma fib_interior_strict (w : ℕ → ℕ) (a h : ℕ) (z : Fin 2 → ℝ)
    (hz : z ∈ interior (fibPolygon w a h)) : fibPolyB w h < fibLam2 z := by
  have hz' := interior_subset hz
  unfold fibPolygon at hz'
  obtain ⟨-, -, h3, -⟩ := hz'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  set e : Fin 2 → ℝ := ![0, -1] with he
  have hen : ‖e‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [he]
  have hmem : z + (ε / 2) • e ∈ fibPolygon w a h := by
    refine hball (Metric.mem_ball.2 ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith
  unfold fibPolygon at hmem
  obtain ⟨-, -, h3', -⟩ := hmem
  simp only [Pi.add_apply, Pi.smul_apply, he, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, add_zero, mul_neg, mul_one] at h3'
  unfold fibLam2
  linarith

/-- The reading on `L_h(x)` agrees with the circle reading in cell interiors. -/
lemma fib_polygon_reads_line (a h : ℕ) (ha : 2 ≤ a) (hah : a < h) (x : ℝ) (w : ℕ → ℕ)
    (hw : FibLegalOn w a h) (n : Fin 2 → ℤ)
    (hy : fibL h x - fibCastZ n ∈ interior (fibPolygon w a h)) :
    ∀ i, a ≤ i → i < h → fibCircDigit i x = w i := by
  have hstrict := fib_interior_strict w a h _ hy
  obtain ⟨v', hv', hwv, hk, hN⟩ :=
    fib_tiling_solution a h ha hah _ w n hw (interior_subset hy)
  have hid := fib_polyX_identity h (by omega) (fibL h x) n
  rw [hk] at hid
  rw [fib_polyX_fibL] at hN hid
  rw [Int.cast_natCast] at hid
  set N := fibJ h n + (-1) ^ h * fibLamZ h n
  have hb : w (h - 1) = fibDigit (h - 1) v' := by
    rw [hwv]; unfold fibWordOf
    simp only [show a ≤ h - 1 by omega, show h - 1 < h by omega, and_self, ↓reduceIte]
  have hr := pow_pos fib_r_pos h
  have hlow : (if fibDigit (h - 1) v' = 0 then -φ else -φ⁻¹) * φ⁻¹ ^ h <
      (-1) ^ h * x - (-1) ^ h * (v' : ℝ) * φ - N := by
    rw [← hid, ← hb]
    have : fibPolyB w h * φ⁻¹ ^ h < fibLam2 (fibL h x - fibCastZ n) * φ⁻¹ ^ h :=
      mul_lt_mul_of_pos_right hstrict hr
    unfold fibPolyB at this
    linarith
  have hArc : FibInArc h v' x := by
    by_cases he : Even h
    · have := (fibArcI_even h _ he _).1 hN
      rw [he.neg_one_pow] at this
      exact ⟨N, by simpa using this⟩
    · have hneg : (-1 : ℝ) ^ h = -1 := (Nat.not_even_iff_odd.1 he).neg_one_pow
      have h2 := hN.2
      rw [hneg] at hlow h2
      refine ⟨-N, ?_, ?_⟩
      · unfold fibArcLeft; simp only [he, ↓reduceIte, fib_zpow_neg_nat]
        push_cast; linarith
      · unfold fibArcRight
        simp only [he, ↓reduceIte, fib_zpow_one_sub', fib_zpow_neg_one_sub]
        by_cases hc : fibDigit (h - 1) v' = 0
        · simp only [hc, ↓reduceIte, neg_mul] at hlow ⊢; push_cast; linarith
        · simp only [hc, ↓reduceIte, neg_mul] at hlow ⊢; push_cast; linarith
  have hcw := fibCircWord_eq (by omega) hv' hArc
  intro i hi1 hi2
  rw [fibCircDigit_eq_word hi2 (by omega), hcw, hwv]
  unfold fibWordOf
  simp only [hi1, hi2, and_self, ↓reduceIte]

/-- Paper: cllt:fibonacci-cells, cllt:fibonacci-polygon. -/
theorem fibCellsPolygon_holds : FibCellsPolygon := by
  intro a h ha hah
  refine ⟨fun w _ => ⟨fib_polygon_param w a h, fib_polygon_volume w a h⟩,
    fib_polygon_tiling a h ha hah, fun v w hw => ⟨?_, ?_⟩,
    fun x w hw ⟨n, hn⟩ => fib_polygon_reads_line a h ha hah x w hw n hn⟩
  · rintro ⟨n, hn⟩; exact fib_polygon_reads_int a h ha hah v w hw n hn
  · intro hdig
    obtain ⟨⟨w', n⟩, ⟨hw', hn⟩, -⟩ := fib_polygon_tiling a h ha hah (fibP h v)
    have h' := fib_polygon_reads_int a h ha hah v w' hw' n hn
    have hww : w' = w := by
      funext i
      by_cases hi : a ≤ i ∧ i < h
      · rw [← h' i hi.1 hi.2, hdig i hi.1 hi.2]
      · rw [show w' i = 0 from hw'.2.2 i (by omega), show w i = 0 from hw.2.2 i (by omega)]
    exact ⟨n, hww ▸ hn⟩

end GelfondSarnak.LocalLaws
