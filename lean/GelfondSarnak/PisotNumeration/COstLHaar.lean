import GelfondSarnak.PisotNumeration.COstLLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ostrowski local estimate: Haar replacement of the common base

Paper, c:ostrowski-local (proof): "Replace the remaining common base `y + tv` by Haar using a
grid of mesh between `Δ` and `2Δ`. Its discrepancy costs `O(Q^{-300}/Δ)`, and boxes meeting a
retained prefix endpoint cost `O(QΔ)`."

`costl_haar_base`: for a `1`-periodic measurable function `G` bounded by one which is constant
between the points of a finite set `Br` (modulo one), and a flow `t ↦ y₀ + t v` with arc
discrepancy `D` on `[1, T]`, the flow mean of `G` differs from `∫_0^1 G` by at most
`n D + #Br (2/n + D)` for every grid `1/n`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

/-- `⌊n {z}⌋ = k` iff `{z − k/n} < 1/n`, for `k < n`. -/
lemma costl_floor_fract_iff {n k : ℕ} (hn : 0 < n) (hk : k < n) (z : ℝ) :
    ⌊(n : ℝ) * Int.fract z⌋₊ = k ↔ Int.fract (z - (k : ℝ) / n) < 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf0 := Int.fract_nonneg z
  have hf1 := Int.fract_lt_one z
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rintro ⟨h1, h2⟩
    refine costl_fract_mem (by positivity) ⟨?_, ?_⟩
    · rw [div_le_iff₀ hn0]; linarith
    · rw [show (k : ℝ) / n + 1 / n = ((k : ℝ) + 1) / n by ring, lt_div_iff₀ hn0]; linarith
  · intro h
    have hk1 : ((k : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hn0]; exact_mod_cast hk
    have hfz : Int.fract z = (k : ℝ) / n + Int.fract (z - (k : ℝ) / n) := by
      rw [Int.fract_eq_iff]
      refine ⟨by have := Int.fract_nonneg (z - (k : ℝ) / n); positivity, ?_,
        ⌊z - (k : ℝ) / n⌋, ?_⟩
      · calc (k : ℝ) / n + Int.fract (z - (k : ℝ) / n) < (k : ℝ) / n + 1 / n := by linarith
          _ = ((k : ℝ) + 1) / n := by ring
          _ ≤ 1 := hk1
      · rw [Int.fract]; ring
    rw [hfz]
    constructor
    · have := Int.fract_nonneg (z - (k : ℝ) / n)
      have e : (n : ℝ) * ((k : ℝ) / n) = k := by field_simp
      nlinarith
    · have e : (n : ℝ) * ((k : ℝ) / n + 1 / n) = k + 1 := by field_simp
      nlinarith

open Classical in
/-- At most one grid interval `(k/n, (k+1)/n)` contains a translate of a given point. -/
lemma costl_bad_card_le_one {n : ℕ} (hn : 0 < n) (e : ℝ) :
    ((range n).filter (fun k : ℕ => ∃ m : ℤ, (k : ℝ) / n < e + m ∧ e + m < ((k : ℝ) + 1) / n)).card
      ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine card_le_one.2 fun k hk k' hk' => ?_
  obtain ⟨hkn, m, h1, h2⟩ := mem_filter.1 hk
  obtain ⟨hkn', m', h1', h2'⟩ := mem_filter.1 hk'
  rw [mem_range] at hkn hkn'
  have hb : ∀ j : ℕ, j < n → (0 : ℝ) ≤ (j : ℝ) / n ∧ ((j : ℝ) + 1) / n ≤ 1 := fun j hj =>
    ⟨by positivity, by rw [div_le_one hn0]; exact_mod_cast hj⟩
  have hmm : m = m' := by
    have a1 : ((m : ℝ) - m') < 1 := by linarith [(hb k hkn).2, (hb k' hkn').1]
    have a2 : ((m' : ℝ) - m) < 1 := by linarith [(hb k' hkn').2, (hb k hkn).1]
    have : (m : ℤ) - m' < 1 := by exact_mod_cast a1
    have : (m' : ℤ) - m < 1 := by exact_mod_cast a2
    omega
  subst hmm
  rw [div_lt_iff₀ hn0] at h1 h1'
  rw [lt_div_iff₀ hn0] at h2 h2'
  have c1 : (k : ℝ) < k' + 1 := by linarith
  have c2 : (k' : ℝ) < k + 1 := by linarith
  have : k < k' + 1 := by exact_mod_cast c1
  have : k' < k + 1 := by exact_mod_cast c2
  omega

open Classical in
/-- Paper, c:ostrowski-local (proof): Haar replacement of the common base. -/
lemma costl_haar_base {T : ℕ} (hT : 0 < T) {v D : ℝ}
    (hdisc : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |(((Icc 1 T).filter (fun t : ℕ => Int.fract ((t : ℝ) * v - b) < ℓ)).card : ℝ) / T - ℓ| ≤
        D)
    (G : ℝ → ℂ) (hG1 : ∀ y, ‖G y‖ ≤ 1) (hGper : ∀ (y : ℝ) (m : ℤ), G (y + m) = G y)
    (hGm : Measurable G) (Br : Finset ℝ)
    (hconst : ∀ x x', x ≤ x' → costlNoEnd Br x x' → G x' = G x) {n : ℕ} (hn : 0 < n)
    (y₀ : ℝ) :
    ‖cupMean T (fun t => G (y₀ + t * v)) - ∫ y in Set.Ico (0 : ℝ) 1, G y‖ ≤
      n * D + Br.card * (2 / n + D) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hdisc 0 0 le_rfl zero_le_one)
  set z : ℕ → ℝ := fun t => y₀ + (t : ℝ) * v with hz
  set kf : ℕ → ℕ := fun t => ⌊(n : ℝ) * Int.fract (z t)⌋₊ with hkf
  have hkf_lt : ∀ t, kf t < n := by
    intro t
    simp only [hkf]
    rw [Nat.floor_lt (by have := Int.fract_nonneg (z t); positivity)]
    have := Int.fract_lt_one (z t)
    nlinarith
  set A : ℕ → Finset ℕ := fun k => (Icc 1 T).filter (fun t => kf t = k) with hA
  have hAcard : ∀ k, k < n →
      |((A k).card : ℝ) / T - 1 / n| ≤ D := by
    intro k hk
    have e : A k = (Icc 1 T).filter (fun t : ℕ =>
        Int.fract ((t : ℝ) * v - ((k : ℝ) / n - y₀)) < 1 / n) := by
      refine filter_congr fun t _ => ?_
      rw [show (t : ℝ) * v - ((k : ℝ) / n - y₀) = z t - (k : ℝ) / n by simp only [hz]; ring]
      exact costl_floor_fract_iff hn hk (z t)
    rw [e]
    exact hdisc _ _ (by positivity) (by rw [div_le_one hn0]; exact_mod_cast hn)
  -- the flow mean as a sum over the grid intervals
  have hsum : cupMean T (fun t => G (y₀ + t * v)) =
      ∑ k ∈ range n, (T : ℂ)⁻¹ * ∑ t ∈ A k, G (z t) := by
    unfold cupMean
    rw [← mul_sum]
    congr 1
    rw [sum_fiberwise_of_maps_to (fun t _ => mem_range.2 (hkf_lt t))]
    refine sum_congr rfl fun t _ => ?_
    simp [hz]
  -- the Haar integral as a sum over the grid intervals
  have hGint : ∀ c d : ℝ, IntervalIntegrable G volume c d := fun c d =>
    ⟨Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ hG1),
      Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ hG1)⟩
  have hint : ∫ y in Set.Ico (0 : ℝ) 1, G y =
      ∑ k ∈ range n, ∫ y in Set.Ioo ((k : ℝ) / n) (((k : ℝ) + 1) / n), G y := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := G)
      (a := fun k : ℕ => (k : ℝ) / n) (n := n) (fun k _ => hGint _ _)
    simp only [Nat.cast_zero, zero_div, div_self hn0.ne', Nat.cast_add, Nat.cast_one] at h
    rw [← h]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_of_le (by gcongr; linarith), integral_Ioc_eq_integral_Ioo]
  -- goodness of a grid interval
  set good : ℕ → Prop := fun k => ∀ e ∈ Br, ∀ m : ℤ,
    ¬ ((k : ℝ) / n < e + m ∧ e + m < ((k : ℝ) + 1) / n) with hgood
  have hconst_k : ∀ k, good k → ∀ x, (k : ℝ) / n ≤ x → x < ((k : ℝ) + 1) / n →
      G x = G ((k : ℝ) / n) := by
    intro k hk x hx1 hx2
    refine hconst _ _ hx1 fun e he m hm => hk e he m ⟨hm.1, lt_of_le_of_lt hm.2 hx2⟩
  -- the per-interval bounds
  have hterm : ∀ k ∈ range n, ‖(T : ℂ)⁻¹ * ∑ t ∈ A k, G (z t) -
      ∫ y in Set.Ioo ((k : ℝ) / n) (((k : ℝ) + 1) / n), G y‖ ≤
        D + (if good k then (0 : ℝ) else 2 / (n : ℝ)) := by
    intro k hk
    have hkn := mem_range.1 hk
    have hvol : (volume : Measure ℝ).real (Set.Ioo ((k : ℝ) / n) (((k : ℝ) + 1) / n)) =
        1 / n := by
      rw [Real.volume_real_Ioo_of_le (by gcongr; linarith)]
      ring
    have hAk := hAcard k hkn
    by_cases hg : good k
    · rw [if_pos hg, add_zero]
      have hsumA : ∑ t ∈ A k, G (z t) = ((A k).card : ℂ) * G ((k : ℝ) / n) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun t ht => ?_
        have hkt : kf t = k := (mem_filter.1 ht).2
        have hfr : (k : ℝ) / n ≤ Int.fract (z t) ∧ Int.fract (z t) < ((k : ℝ) + 1) / n := by
          have := (costl_floor_fract_iff hn hkn (z t)).1 hkt
          have h2 := (Nat.floor_eq_iff (by have := Int.fract_nonneg (z t); positivity)).1 hkt
          constructor
          · rw [div_le_iff₀ hn0]; linarith [h2.1]
          · rw [lt_div_iff₀ hn0]; linarith [h2.2]
        have hper : G (z t) = G (Int.fract (z t)) := by
          have := hGper (Int.fract (z t)) ⌊z t⌋
          rw [Int.fract_add_floor] at this
          exact this
        rw [hper, hconst_k k hg _ hfr.1 hfr.2]
      have hintk : ∫ y in Set.Ioo ((k : ℝ) / n) (((k : ℝ) + 1) / n), G y =
          ((1 / n : ℝ) : ℂ) * G ((k : ℝ) / n) := by
        rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx => hconst_k k hg x hx.1.le hx.2),
          setIntegral_const, hvol, Complex.real_smul]
      rw [hsumA, hintk, ← mul_assoc, ← sub_mul, norm_mul]
      have e : (T : ℂ)⁻¹ * ((A k).card : ℂ) - ((1 / n : ℝ) : ℂ) =
          (((A k).card : ℝ) / T - 1 / n : ℝ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      calc |((A k).card : ℝ) / T - 1 / n| * ‖G ((k : ℝ) / n)‖ ≤ D * 1 :=
            mul_le_mul hAk (hG1 _) (norm_nonneg _) hD0
        _ = D := mul_one D
    · rw [if_neg hg]
      have h1 : ‖(T : ℂ)⁻¹ * ∑ t ∈ A k, G (z t)‖ ≤ 1 / n + D := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have : ‖∑ t ∈ A k, G (z t)‖ ≤ (A k).card := by
          refine (norm_sum_le _ _).trans ?_
          have := sum_le_sum fun t (_ : t ∈ A k) => hG1 (z t)
          simpa using this
        have h2 : ((A k).card : ℝ) / T ≤ 1 / n + D := by linarith [(abs_le.1 hAk).2]
        calc (T : ℝ)⁻¹ * ‖∑ t ∈ A k, G (z t)‖ ≤ (T : ℝ)⁻¹ * (A k).card :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = ((A k).card : ℝ) / T := by ring
          _ ≤ 1 / n + D := h2
      have h2 : ‖∫ y in Set.Ioo ((k : ℝ) / n) (((k : ℝ) + 1) / n), G y‖ ≤ 1 / n := by
        have := norm_setIntegral_le_of_norm_le_const (μ := volume)
          (s := Set.Ioo ((k : ℝ) / n) (((k : ℝ) + 1) / n)) (C := 1) (f := G)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (fun y _ => hG1 y)
        rw [hvol, one_mul] at this
        exact this
      refine (norm_sub_le _ _).trans ?_
      have : (2 : ℝ) / n = 1 / n + 1 / n := by ring
      linarith
  -- the number of bad intervals
  have hbad : ((range n).filter fun k => ¬ good k).card ≤ Br.card := by
    have hsub : (range n).filter (fun k => ¬ good k) ⊆ Br.biUnion fun e => (range n).filter
        (fun k : ℕ => ∃ m : ℤ, (k : ℝ) / n < e + m ∧ e + m < ((k : ℝ) + 1) / n) := by
      intro k hk
      obtain ⟨hkr, hkg⟩ := mem_filter.1 hk
      simp only [hgood, not_forall, not_not] at hkg
      obtain ⟨e, he, m, hm⟩ := hkg
      exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨hkr, m, hm⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ e ∈ Br, ((range n).filter (fun k : ℕ => ∃ m : ℤ,
          (k : ℝ) / n < e + m ∧ e + m < ((k : ℝ) + 1) / n)).card ≤ ∑ _e ∈ Br, 1 :=
          sum_le_sum fun e _ => costl_bad_card_le_one hn e
      _ = Br.card := by simp
  -- assembly
  rw [hsum, hint, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite, sum_const_zero, zero_add,
    sum_const, nsmul_eq_mul]
  have hbadR : (((range n).filter fun k => ¬ good k).card : ℝ) ≤ Br.card := by exact_mod_cast hbad
  have : (((range n).filter fun k => ¬ good k).card : ℝ) * (2 / n) ≤ Br.card * (2 / n) :=
    mul_le_mul_of_nonneg_right hbadR (by positivity)
  have : (0 : ℝ) ≤ Br.card * D := by positivity
  nlinarith

end GelfondSarnak.PisotNumeration.COst
