import GelfondSarnak.LocalLaws.MixedSparseInterface
import GelfondSarnak.LocalLaws.MixedMomentsJ

/-!
# Mixed laws: the algebra of eq. `cllt:jointbaker`

Paper, proof of Lemma `cllt:sparse`, paragraph "A bound for a nonzero partial sum": every sum
of modes is written as `V = φ^{-h₀-2} (X + Y φ) + q^{-j₀} Z` with integers `X, Y, Z` (the
paper writes `φ^{-h₀} A' + q^{-j₀} B''`; the extra factor `φ^{-2}` avoids negative Fibonacci
indices). Here:

* `mixedSpX`, `mixedSpY`, `mixedSpZ`: the integer coefficients of one mode, by the Fibonacci
  formula `φ^{m+1} = F_{m+1} φ + F_m`;
* `mixed_sp_repr`: the representation of one frequency;
* `mixed_sp_zeck_bounds`, `mixed_sp_ord_bound`: `|X|, |Y| ≤ 3 D φ^{h₀-h}`, `|Z| ≤ D q^{j₀-j}`;
* `mixed_sp_norm_lower`: the norm bound `|x + y φ| ≥ 1/(2M)` for nonzero `x + y φ ∈ ℤ[φ]`;
* `mixed_exp_sub_one_lower`: `|e^Λ - 1| ≥ min(|Λ|, 1)/2`;
* `mixed_sp_height`: eq. `cllt:jointheight` for one mode.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset
open scoped goldenRatio

/-- The coefficient of `1` of a Zeckendorf mode relative to the index `h₀`. -/
def mixedSpX (h0 : ℕ) : MixedMode → ℤ
  | .zeck h a b => a * Nat.fib (h0 - h + 1) + b * Nat.fib (h0 - h)
  | .ord _ _ => 0

/-- The coefficient of `φ` of a Zeckendorf mode relative to the index `h₀`. -/
def mixedSpY (h0 : ℕ) : MixedMode → ℤ
  | .zeck h a b => a * Nat.fib (h0 - h + 2) + b * Nat.fib (h0 - h + 1)
  | .ord _ _ => 0

/-- The integer of an ordinary mode relative to the index `j₀`. -/
def mixedSpZ (q j0 : ℕ) : MixedMode → ℤ
  | .zeck _ _ _ => 0
  | .ord j c => c * (q : ℤ) ^ (j0 - j)

/-- The index condition: `h ≤ h₀` for Zeckendorf modes, `j ≤ j₀` for ordinary modes. -/
def MixedSpBelow (h0 j0 : ℕ) : MixedMode → Prop
  | .zeck h _ _ => h ≤ h0
  | .ord j _ => j ≤ j0

theorem mixed_phi_pow_fib (m : ℕ) :
    mixedPhi ^ (m + 1) = mixedPhi * Nat.fib (m + 1) + Nat.fib m := by
  rw [mixedPhi_eq_goldenRatio]; exact (Real.goldenRatio_mul_fib_succ_add_fib m).symm

/-- One frequency in the common representation. -/
theorem mixed_sp_repr (q : ℕ) (hq : 1 ≤ q) (h0 j0 : ℕ) (μ : MixedMode) (hμ : MixedSpBelow h0 j0 μ) :
    μ.freq q = (mixedPhi ^ (h0 + 2))⁻¹ * ((mixedSpX h0 μ : ℝ) + (mixedSpY h0 μ : ℝ) * mixedPhi) +
      ((q : ℝ) ^ j0)⁻¹ * (mixedSpZ q j0 μ : ℝ) := by
  have hp0 : mixedPhi ≠ 0 := mixedPhi_pos.ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rcases μ with ⟨h, a, b⟩ | ⟨j, c⟩
  · simp only [MixedSpBelow] at hμ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hμ
    simp only [MixedMode.freq, mixedSpX, mixedSpY, mixedSpZ, Nat.add_sub_cancel_left,
      Int.cast_zero, mul_zero, add_zero]
    have e1 := mixed_phi_pow_fib (k + 1)
    have e2 := mixed_phi_pow_fib k
    have hsum : ((a * Nat.fib (k + 1) + b * Nat.fib k : ℤ) : ℝ) +
        ((a * Nat.fib (k + 2) + b * Nat.fib (k + 1) : ℤ) : ℝ) * mixedPhi =
        a * mixedPhi ^ (k + 2) + b * mixedPhi ^ (k + 1) := by
      rw [e1, e2]; push_cast; ring
    rw [hsum, show h + k + 2 = h + (k + 2) by ring, pow_add]
    have h1 : mixedPhi ^ (k + 2) = mixedPhi ^ (k + 1) * mixedPhi := pow_succ _ _
    rw [h1]
    have h2 : mixedPhi ^ (k + 1) ≠ 0 := pow_ne_zero _ hp0
    have h3 : mixedPhi ^ h ≠ 0 := pow_ne_zero _ hp0
    field_simp
  · simp only [MixedSpBelow] at hμ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hμ
    simp only [MixedMode.freq, mixedSpX, mixedSpY, mixedSpZ, Nat.add_sub_cancel_left,
      Int.cast_zero, zero_mul, add_zero, mul_zero, zero_add]
    push_cast
    rw [pow_add]
    have h2 : (q : ℝ) ^ j ≠ 0 := pow_ne_zero _ hq0
    have h3 : (q : ℝ) ^ m ≠ 0 := pow_ne_zero _ hq0
    field_simp

theorem mixed_fib_le_pow' (k : ℕ) : (Nat.fib k : ℝ) ≤ mixedPhi ^ k := by
  have h1 : (Nat.fib k : ℝ) ≤ Nat.fib (k + 1) := by exact_mod_cast Nat.fib_le_fib_succ
  have h2 := mixed_fib_succ_le_pow k
  rw [← mixedPhi_eq_goldenRatio] at h2
  linarith

/-- The size of the coefficients of a Zeckendorf mode. -/
theorem mixed_sp_zeck_bounds (h0 h : ℕ) (a b : ℤ) (D : ℝ) (ha : |(a : ℝ)| ≤ D)
    (hb : |(b : ℝ)| ≤ D) :
    |(mixedSpX h0 (.zeck h a b) : ℝ)| ≤ 3 * D * mixedPhi ^ (h0 - h) ∧
      |(mixedSpY h0 (.zeck h a b) : ℝ)| ≤ 3 * D * mixedPhi ^ (h0 - h) := by
  set k := h0 - h
  have hp := mixedPhi_pos
  have hp2 : mixedPhi < 2 := by rw [mixedPhi_eq_goldenRatio]; exact Real.goldenRatio_lt_two
  have f1 : (Nat.fib (k + 1) : ℝ) ≤ mixedPhi ^ k := by
    have := mixed_fib_succ_le_pow k; rwa [← mixedPhi_eq_goldenRatio] at this
  have f0 := mixed_fib_le_pow' k
  have f2 : (Nat.fib (k + 2) : ℝ) ≤ 2 * mixedPhi ^ k := by
    have := mixed_fib_succ_le_pow (k + 1); rw [← mixedPhi_eq_goldenRatio, pow_succ] at this
    have hpk : 0 < mixedPhi ^ k := pow_pos hp k
    nlinarith
  have hD : 0 ≤ D := (abs_nonneg _).trans ha
  have n0 : (0 : ℝ) ≤ Nat.fib k := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ Nat.fib (k + 1) := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ Nat.fib (k + 2) := Nat.cast_nonneg _
  simp only [mixedSpX, mixedSpY]
  push_cast
  constructor
  · calc |(a : ℝ) * Nat.fib (k + 1) + b * Nat.fib k|
        ≤ |(a : ℝ)| * Nat.fib (k + 1) + |(b : ℝ)| * Nat.fib k := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg n1, abs_of_nonneg n0]
      _ ≤ D * mixedPhi ^ k + D * mixedPhi ^ k := by gcongr
      _ ≤ 3 * D * mixedPhi ^ k := by have := pow_pos hp k; nlinarith
  · calc |(a : ℝ) * Nat.fib (k + 2) + b * Nat.fib (k + 1)|
        ≤ |(a : ℝ)| * Nat.fib (k + 2) + |(b : ℝ)| * Nat.fib (k + 1) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg n2, abs_of_nonneg n1]
      _ ≤ D * (2 * mixedPhi ^ k) + D * mixedPhi ^ k := by gcongr
      _ = 3 * D * mixedPhi ^ k := by ring

/-- The size of the integer of an ordinary mode. -/
theorem mixed_sp_ord_bound (q j0 j : ℕ) (c : ℤ) (D : ℝ) (hc : |(c : ℝ)| ≤ D) :
    |(mixedSpZ q j0 (.ord j c) : ℝ)| ≤ D * (q : ℝ) ^ (j0 - j) := by
  simp only [mixedSpZ]
  push_cast
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (j0 - j))]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-! ### The norm bound and the exponential -/

/-- Paper: "If nonzero their absolute values are at least `M^{-1}` by the norm":
`|x + y φ| ≥ 1/(2M)` for integers `|x|, |y| ≤ M` with `x + y φ ≠ 0`. -/
theorem mixed_sp_norm_lower (x y : ℤ) (M : ℝ) (hx : |(x : ℝ)| ≤ M) (hy : |(y : ℝ)| ≤ M)
    (hne : (x : ℝ) + y * mixedPhi ≠ 0) : 1 / (2 * M) ≤ |(x : ℝ) + y * mixedPhi| := by
  rw [mixedPhi_eq_goldenRatio] at hne ⊢
  have hψ1 : |Real.goldenConj| < 1 := by
    rw [abs_lt]; exact ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩
  have hnorm : ((x : ℝ) + y * φ) * ((x : ℝ) + y * Real.goldenConj) =
      ((x ^ 2 + x * y - y ^ 2 : ℤ) : ℝ) := by
    push_cast
    have h1 : φ * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
    have h2 : φ + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
    linear_combination ((y : ℝ) ^ 2) * h1 + ((x : ℝ) * y) * h2
  have hne2 : (x : ℝ) + y * Real.goldenConj ≠ 0 := by
    intro h0
    by_cases hy0 : y = 0
    · rw [hy0] at h0 hne; simp at h0 hne; exact hne h0
    · have : Real.goldenConj = -(x : ℝ) / y := by
        rw [eq_div_iff (by exact_mod_cast hy0)]; linarith
      exact Real.goldenConj_irrational (by rw [this]; exact ⟨-x / y, by push_cast; ring⟩)
  have hint_ne : (x ^ 2 + x * y - y ^ 2 : ℤ) ≠ 0 := by
    intro h0
    have : ((x : ℝ) + y * φ) * ((x : ℝ) + y * Real.goldenConj) = 0 := by
      rw [hnorm, h0]; simp
    rcases mul_eq_zero.1 this with h | h
    · exact hne h
    · exact hne2 h
  have hint1 : (1 : ℝ) ≤ |((x ^ 2 + x * y - y ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hint_ne
  have hconj : |(x : ℝ) + y * Real.goldenConj| ≤ 2 * M := by
    calc |(x : ℝ) + y * Real.goldenConj| ≤ |(x : ℝ)| + |(y : ℝ)| * |Real.goldenConj| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ M + M * 1 := by
          gcongr
          · exact (abs_nonneg _).trans hy
      _ = 2 * M := by ring
  have hpos2 : 0 < |(x : ℝ) + y * Real.goldenConj| := abs_pos.2 hne2
  rw [div_le_iff₀ (by linarith)]
  calc (1 : ℝ) ≤ |((x : ℝ) + y * φ) * ((x : ℝ) + y * Real.goldenConj)| := by rw [hnorm]; exact hint1
    _ = |(x : ℝ) + y * φ| * |(x : ℝ) + y * Real.goldenConj| := abs_mul _ _
    _ ≤ |(x : ℝ) + y * φ| * (2 * M) := mul_le_mul_of_nonneg_left hconj (abs_nonneg _)

/-- `|e^Λ - 1| ≥ min(|Λ|, 1)/2`. -/
theorem mixed_exp_sub_one_lower (x : ℝ) : min |x| 1 / 2 ≤ |Real.exp x - 1| := by
  have key : |x| / (1 + |x|) ≤ |Real.exp x - 1| := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
      have := Real.add_one_le_exp x
      calc x / (1 + x) ≤ x := div_le_self hx (by linarith)
        _ ≤ Real.exp x - 1 := by linarith
    · have hex : Real.exp x < 1 := by
        have := Real.exp_lt_exp.2 hx; rwa [Real.exp_zero] at this
      rw [abs_of_neg hx, abs_of_neg (by linarith)]
      have h1 := Real.add_one_le_exp (-x)
      have hpos := Real.exp_pos x
      have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  refine le_trans ?_ key
  rcases le_or_gt |x| 1 with h | h
  · rw [min_eq_left h, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [abs_nonneg x]
  · rw [min_eq_right h.le, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

/-! ### Eq. `cllt:jointheight` -/

/-- Paper: eq. `cllt:jointheight` for one mode with coefficients bounded by `D ≥ 4`. -/
theorem mixed_sp_height (q : ℕ) (hq : 2 ≤ q) (D : ℕ) (hD : 4 ≤ D) (μ : MixedMode)
    (hμ : μ.CoeffOK D) :
    ((D : ℝ) ^ 2)⁻¹ * Real.exp (-(μ.height q)) ≤ |μ.freq q| ∧
      |μ.freq q| ≤ (D : ℝ) ^ 2 * Real.exp (-(μ.height q)) := by
  have hD4 : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hp := mixedPhi_pos
  have hp1 := mixedPhi_gt_one
  have hp2 : mixedPhi < 2 := by rw [mixedPhi_eq_goldenRatio]; exact Real.goldenRatio_lt_two
  rcases μ with ⟨h, a, b⟩ | ⟨j, c⟩
  · simp only [MixedMode.CoeffOK] at hμ
    obtain ⟨hpos, hle⟩ := hμ
    have ha : |(a : ℝ)| ≤ D := by
      rw [← Int.cast_abs]; exact_mod_cast (le_max_left _ _).trans hle
    have hb : |(b : ℝ)| ≤ D := by
      rw [← Int.cast_abs]; exact_mod_cast (le_max_right _ _).trans hle
    have hexp : Real.exp (-(MixedMode.height q (.zeck h a b))) = (mixedPhi ^ h)⁻¹ := by
      simp only [MixedMode.height]
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hp h)]
    simp only [MixedMode.freq]
    rw [hexp, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hp h))]
    have hph : 0 < (mixedPhi ^ h)⁻¹ := inv_pos.2 (pow_pos hp h)
    -- `a + b/φ = (b + a φ)/φ`
    have hrw : (a : ℝ) + b / mixedPhi = ((b : ℝ) + a * mixedPhi) / mixedPhi := by
      field_simp; ring
    have hne : (b : ℝ) + a * mixedPhi ≠ 0 := by
      intro h0
      have hab : ¬ (a = 0 ∧ b = 0) := by
        rintro ⟨rfl, rfl⟩; simp at hpos
      by_cases ha0 : a = 0
      · rw [ha0] at h0; simp at h0; exact hab ⟨ha0, by exact_mod_cast h0⟩
      · have : mixedPhi = -(b : ℝ) / a := by
          rw [eq_div_iff (by exact_mod_cast ha0)]; linarith
        rw [mixedPhi_eq_goldenRatio] at this
        exact Real.goldenRatio_irrational (by rw [this]; exact ⟨-b / a, by push_cast; ring⟩)
    have hlow := mixed_sp_norm_lower b a D hb ha hne
    constructor
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hph.le
      rw [hrw, abs_div, abs_of_pos hp, le_div_iff₀ hp]
      calc ((D : ℝ) ^ 2)⁻¹ * mixedPhi ≤ ((D : ℝ) ^ 2)⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left hp2.le (by positivity)
        _ ≤ 1 / (2 * D) := by
            have hDpos : (0 : ℝ) < D := by linarith
            rw [show ((D : ℝ) ^ 2)⁻¹ * 2 = 1 / (2 * D) * (4 / D) by field_simp; ring]
            exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one hDpos]; exact hD4)
        _ ≤ _ := hlow
    · rw [mul_comm ((D : ℝ) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ hph.le
      calc |(a : ℝ) + b / mixedPhi| ≤ |(a : ℝ)| + |(b : ℝ)| / mixedPhi := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_div, abs_of_pos hp]
        _ ≤ D + D / 1 := by
            gcongr
        _ ≤ (D : ℝ) ^ 2 := by nlinarith
  · simp only [MixedMode.CoeffOK] at hμ
    obtain ⟨hc1, hcD⟩ := hμ
    have hc1' : (1 : ℝ) ≤ |(c : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hc1
    have hcD' : |(c : ℝ)| ≤ D := by rw [← Int.cast_abs]; exact_mod_cast hcD
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hexp : Real.exp (-(MixedMode.height q (.ord j c))) = ((q : ℝ) ^ j)⁻¹ := by
      simp only [MixedMode.height]
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hq0 j)]
    simp only [MixedMode.freq]
    rw [hexp, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hq0 j))]
    have hqj : 0 < ((q : ℝ) ^ j)⁻¹ := inv_pos.2 (pow_pos hq0 j)
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ hqj.le
      refine le_trans ?_ hc1'
      exact inv_le_one_of_one_le₀ (by nlinarith)
    · refine mul_le_mul_of_nonneg_right ?_ hqj.le
      nlinarith

end GelfondSarnak.LocalLaws
