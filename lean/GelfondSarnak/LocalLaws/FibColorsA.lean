import GelfondSarnak.LocalLaws.FibCellsA
import GelfondSarnak.LocalLaws.FibLocA

/-!
# Fibonacci colors: finite expansions in `ℤ[φ]`

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-colors`: every nonnegative
element of `ℤ[φ]` has a finite legal expansion, and it is unique (`FibColorsExpansion`).

The proof goes through the integers `B_k(c) = ∑_t c_t F_{k+t}` of a finitely supported word
`c : ℤ → ℕ` (cllt:fibonacci-B). Deviation from the paper: existence is obtained, instead of by the
greedy algorithm, by reading the Zeckendorf word of `B_K(x) = a F_K + b F_{K+1}` for one large `K`;
its physical value differs from `x` by `φ^{-K}` times an integer of modulus `< 1`, hence by zero.
Uniqueness follows from the uniqueness of Zeckendorf words, since `B_k(c)` depends only on the
physical value of `c` (by irrationality of `φ`).

* `fibcBk`: `B_k(c)`; `fibc_bk_eq`: it depends only on `fibPhys c`;
* `fibc_bk_add`, `fibc_bk_single`, `fibc_phys_add`, `fibc_phys_single`;
* `fibc_digit_bk`: the Zeckendorf digits of `B_k(w)` are the shifted word `w`;
* `fibc_exists`, `fibc_unique`, `fibColorsExpansion_holds`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-- `B_k(c) = ∑_t c_t F_{k+t}` for a finitely supported word `c` (terms with `k + t < 0` vanish). -/
def fibcBk (k : ℕ) (c : ℤ → ℕ) : ℕ := ∑ᶠ t : ℤ, c t * Nat.fib ((k : ℤ) + t).toNat

/-! ### Finite sums -/

lemma fibc_phys_sum {c : ℤ → ℕ} {s : Finset ℤ} (hs : ∀ t, c t ≠ 0 → t ∈ s) :
    fibPhys c = ∑ t ∈ s, (c t : ℝ) * φ ^ t := by
  unfold fibPhys
  refine finsum_eq_finsetSum_of_support_subset _ fun t ht => ?_
  have : c t ≠ 0 := by
    intro h; apply ht; simp [h]
  exact hs t this

lemma fibc_bk_sum {c : ℤ → ℕ} {s : Finset ℤ} (hs : ∀ t, c t ≠ 0 → t ∈ s) (k : ℕ) :
    fibcBk k c = ∑ t ∈ s, c t * Nat.fib ((k : ℤ) + t).toNat := by
  unfold fibcBk
  refine finsum_eq_finsetSum_of_support_subset _ fun t ht => ?_
  have : c t ≠ 0 := by
    intro h; apply ht; simp [h]
  exact hs t this

lemma fibc_phys_add {c c' : ℤ → ℕ} {s : Finset ℤ} (hs : ∀ t, c t ≠ 0 → t ∈ s)
    (hs' : ∀ t, c' t ≠ 0 → t ∈ s) : fibPhys (c + c') = fibPhys c + fibPhys c' := by
  have h3 : ∀ t, (c + c') t ≠ 0 → t ∈ s := fun t ht => by
    by_cases h : c t = 0
    · exact hs' t (by simpa [h] using ht)
    · exact hs t h
  rw [fibc_phys_sum h3, fibc_phys_sum hs, fibc_phys_sum hs', ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [Pi.add_apply, Nat.cast_add]; ring

lemma fibc_bk_add {c c' : ℤ → ℕ} {s : Finset ℤ} (hs : ∀ t, c t ≠ 0 → t ∈ s)
    (hs' : ∀ t, c' t ≠ 0 → t ∈ s) (k : ℕ) : fibcBk k (c + c') = fibcBk k c + fibcBk k c' := by
  have h3 : ∀ t, (c + c') t ≠ 0 → t ∈ s := fun t ht => by
    by_cases h : c t = 0
    · exact hs' t (by simpa [h] using ht)
    · exact hs t h
  rw [fibc_bk_sum h3, fibc_bk_sum hs, fibc_bk_sum hs', ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [Pi.add_apply]; ring

/-- The word with a single one at `t`. -/
def fibcOne (t : ℤ) : ℤ → ℕ := fun i => if i = t then 1 else 0

lemma fibc_one_supp (t : ℤ) : ∀ i, fibcOne t i ≠ 0 → i ∈ ({t} : Finset ℤ) := fun i hi => by
  unfold fibcOne at hi; split_ifs at hi with h
  · simp [h]
  · exact absurd rfl hi

lemma fibc_phys_one (t : ℤ) : fibPhys (fibcOne t) = φ ^ t := by
  rw [fibc_phys_sum (fibc_one_supp t), sum_singleton]; simp [fibcOne]

lemma fibc_bk_one (k : ℕ) (t : ℤ) : fibcBk k (fibcOne t) = Nat.fib ((k : ℤ) + t).toNat := by
  rw [fibc_bk_sum (fibc_one_supp t), sum_singleton]; simp [fibcOne]

/-! ### `B_k` depends only on the physical value -/

lemma fibc_phi_pow (j : ℕ) : φ ^ j = (Nat.fib j : ℝ) * φ + ((Nat.fib (j + 1) : ℝ) - Nat.fib j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    have h2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    have hf : (Nat.fib (j + 2) : ℝ) = Nat.fib j + Nat.fib (j + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [show j + 1 + 1 = j + 2 by ring, hf]
    linear_combination (Nat.fib j : ℝ) * h2

lemma fibc_irr {p q p' q' : ℤ} (h : (p : ℝ) * φ + q = p' * φ + q') : p = p' ∧ q = q' := by
  have hp : p = p' := by
    by_contra hne
    have hd : ((p - p' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    have : φ = ((q' - q : ℤ) : ℝ) / ((p - p' : ℤ) : ℝ) := by
      rw [eq_div_iff hd]; push_cast; linarith
    exact Real.goldenRatio_irrational.ne_rational _ _ this
  subst hp
  exact ⟨rfl, by exact_mod_cast (by linarith : (q : ℝ) = q')⟩

/-- The two coordinates of `φ^n val(c)` for `c` supported in `[-n, ∞)`. -/
lemma fibc_coords {c : ℤ → ℕ} {s : Finset ℤ} (hs : ∀ t, c t ≠ 0 → t ∈ s) {n : ℕ}
    (hn : ∀ t ∈ s, -(n : ℤ) ≤ t) :
    φ ^ n * fibPhys c = ((∑ t ∈ s, c t * Nat.fib (t + n).toNat : ℕ) : ℝ) * φ +
      (((∑ t ∈ s, c t * Nat.fib ((t + n).toNat + 1) : ℕ) : ℝ) -
        ((∑ t ∈ s, c t * Nat.fib (t + n).toNat : ℕ) : ℝ)) := by
  rw [fibc_phys_sum hs, mul_sum]
  simp only [Nat.cast_sum, Nat.cast_mul]
  rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have htn : (0 : ℤ) ≤ t + n := by have := hn t ht; omega
  have e : φ ^ n * φ ^ t = φ ^ (t + n).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ Real.goldenRatio_ne_zero, ← zpow_natCast,
      Int.toNat_of_nonneg htn, add_comm]
  rw [mul_left_comm, e, fibc_phi_pow]; ring

lemma fibc_bk_coords {c : ℤ → ℕ} {s : Finset ℤ} (hs : ∀ t, c t ≠ 0 → t ∈ s) {n : ℕ}
    (hn : ∀ t ∈ s, -(n : ℤ) ≤ t) {k : ℕ} (hk : n + 1 ≤ k) :
    fibcBk k c = Nat.fib (k - n - 1) * (∑ t ∈ s, c t * Nat.fib (t + n).toNat) +
      Nat.fib (k - n) * (∑ t ∈ s, c t * Nat.fib ((t + n).toNat + 1)) := by
  rw [fibc_bk_sum hs, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have htn : (0 : ℤ) ≤ t + n := by have := hn t ht; omega
  have e : ((k : ℤ) + t).toNat = (k - n - 1) + (t + n).toNat + 1 := by omega
  rw [e, Nat.fib_add, show k - n - 1 + 1 = k - n by omega]; ring

/-- Paper: cllt:fibonacci-B. `B_k(c)` depends only on the physical value of `c`. -/
theorem fibc_bk_eq {c c' : ℤ → ℕ} {s : Finset ℤ} (hs : ∀ t, c t ≠ 0 → t ∈ s)
    (hs' : ∀ t, c' t ≠ 0 → t ∈ s) {n : ℕ} (hn : ∀ t ∈ s, -(n : ℤ) ≤ t)
    (h : fibPhys c = fibPhys c') {k : ℕ} (hk : n + 1 ≤ k) : fibcBk k c = fibcBk k c' := by
  have e1 := fibc_coords hs hn
  have e2 := fibc_coords hs' hn
  rw [h, e2] at e1
  set P := ∑ t ∈ s, c t * Nat.fib (t + n).toNat
  set P' := ∑ t ∈ s, c t * Nat.fib ((t + n).toNat + 1)
  set R := ∑ t ∈ s, c' t * Nat.fib (t + n).toNat
  set R' := ∑ t ∈ s, c' t * Nat.fib ((t + n).toNat + 1)
  have hirr := fibc_irr (p := (R : ℤ)) (q := (R' : ℤ) - R) (p' := (P : ℤ)) (q' := (P' : ℤ) - P)
    (by push_cast; linarith)
  have h1 : R = P := by exact_mod_cast hirr.1
  have h2 : R' = P' := by have := hirr.2; omega
  rw [fibc_bk_coords hs hn hk, fibc_bk_coords hs' hn hk]
  simp only [P, P', R, R'] at h1 h2 ⊢
  rw [h1, h2]

/-! ### Zeckendorf digits of `B_k(w)` -/

/-- Paper: cllt:fibonacci-B. For a finite legal word `w` whose support lies in `[2-k, T-k)`, the
Zeckendorf digits of `B_k(w)` are the shifted word `i ↦ w (i - k)`. -/
theorem fibc_digit_bk {w : ℤ → ℕ} (hw : FibFinWord w) {k T : ℕ}
    (hsupp : ∀ t, w t ≠ 0 → 2 ≤ (k : ℤ) + t ∧ (k : ℤ) + t < T) (i : ℕ) :
    fibDigit i (fibcBk k w) = w ((i : ℤ) - k) := by
  set v : ℕ → ℕ := fun j => w ((j : ℤ) - k)
  have hv0 : ∀ j, (j < 2 ∨ T ≤ j) → v j = 0 := fun j hj => by
    by_contra hne
    have := hsupp _ hne
    omega
  have hlegal : FibLegalOn v 2 T := ⟨fun j => hw.1 _, fun j => by
    have := hw.2.1 ((j : ℤ) - k)
    simp only [v]; rwa [show ((j + 1 : ℕ) : ℤ) - k = (j : ℤ) - k + 1 by push_cast; ring], hv0⟩
  have hval : fibWordVal v 2 T = fibcBk k w := by
    have hs : ∀ t, w t ≠ 0 → t ∈ (Ico 2 T).image (fun j : ℕ => (j : ℤ) - k) := fun t ht => by
      obtain ⟨h1, h2⟩ := hsupp t ht
      refine mem_image.mpr ⟨((k : ℤ) + t).toNat, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [fibc_bk_sum hs, sum_image (fun j _ j' _ h => by simpa using h)]
    unfold fibWordVal
    refine sum_congr rfl fun j _ => ?_
    simp only [v]
    congr 2
    omega
  rw [← hval, fib_word_digits hlegal le_rfl]

/-! ### Legal tails -/

lemma fibc_tail (d : ℕ → ℕ) (hd1 : ∀ i, d i ≤ 1) (hadj : ∀ i, ¬ (d i = 1 ∧ d (i + 1) = 1)) :
    ∀ n a : ℕ, ∑ i ∈ Ico a (a + n), (d i : ℝ) * φ⁻¹ ^ i < φ⁻¹ ^ a * φ := by
  have hr : (0 : ℝ) < φ⁻¹ := fib_r_pos
  have hφ : (1 : ℝ) < φ := Real.one_lt_goldenRatio
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    have hpos : 0 < φ⁻¹ ^ a := pow_pos hr a
    have key' : ∀ b : ℕ, φ⁻¹ ^ b * φ = φ⁻¹ ^ b + φ⁻¹ ^ (b + 1) := fun b => by
      have h2 : φ = 1 + φ⁻¹ := by
        rw [Real.inv_goldenRatio]; unfold Real.goldenRatio Real.goldenConj; ring
      rw [pow_succ]; linear_combination (φ⁻¹ ^ b) * h2
    rcases n with _ | n
    · simp only [add_zero, Ico_self, sum_empty]; positivity
    · rw [show a + (n + 1) = (a + 1) + n by ring, sum_eq_sum_Ico_succ_bot (by omega)]
      have hb := ih n (by omega) (a + 1)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd1 a) with h0 | h1
      · rw [h0]; simp only [Nat.cast_zero, zero_mul, zero_add]
        refine hb.trans ?_
        rw [key' (a + 1), key' a]
        have : φ⁻¹ ^ (a + 1 + 1) < φ⁻¹ ^ a := pow_lt_pow_right_of_lt_one₀ hr fib_r_lt_one
          (by omega)
        have : φ⁻¹ ^ (a + 1) ≤ φ⁻¹ ^ (a + 1) := le_rfl
        nlinarith [pow_pos hr (a + 1)]
      · have hd0 : d (a + 1) = 0 := by
          have := hadj a; have := hd1 (a + 1); omega
        rw [h1, key' a]
        rcases n with _ | n
        · simp only [add_zero, Ico_self, sum_empty, Nat.cast_one, one_mul]
          have := pow_pos hr (a + 1); linarith
        · rw [show a + 1 + (n + 1) = (a + 2) + n by ring, sum_eq_sum_Ico_succ_bot (by omega), hd0]
          simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, zero_add]
          have hb2 := ih n (by omega) (a + 2)
          have : φ⁻¹ ^ (a + 2) * φ = φ⁻¹ ^ (a + 1) := by
            rw [show a + 2 = (a + 1) + 1 by ring, pow_succ, mul_assoc,
              inv_mul_cancel₀ Real.goldenRatio_ne_zero, mul_one]
          linarith

/-! ### Existence and uniqueness -/

lemma fibc_fib_succ (j : ℕ) : (Nat.fib (j + 1) : ℝ) = φ * Nat.fib j + ψ ^ j := by
  have := fib_phi_mul_fib j; linarith

/-- Paper: cllt:fibonacci-colors. Every nonnegative element of `ℤ[φ]` has a finite legal
expansion. -/
theorem fibc_exists (a b : ℤ) (hx : 0 ≤ (a : ℝ) + b * φ) :
    ∃ w : ℤ → ℕ, FibFinWord w ∧ fibPhys w = a + b * φ := by
  rcases hx.lt_or_eq with hx | hx
  swap
  · refine ⟨fun _ => 0, ⟨fun _ => by norm_num, fun _ => by simp, by simp⟩, ?_⟩
    rw [← hx]; simp [fibPhys]
  set x : ℝ := a + b * φ
  set xb : ℝ := a + b * ψ
  have hψ : |ψ| < 1 := by
    rw [fib_abs_psi]; exact fib_r_lt_one
  have hr2 : (0 : ℝ) < φ⁻¹ ^ 2 := by have := fib_r_pos; positivity
  set ε : ℝ := min x (φ⁻¹ ^ 2) / (|xb| + 1)
  have hε : 0 < ε := div_pos (lt_min hx hr2) (by positivity)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hψ
  have hψK : |ψ ^ K * xb| < min x (φ⁻¹ ^ 2) := by
    rw [abs_mul, abs_pow]
    have h1 : |ψ| ^ K * (|xb| + 1) < min x (φ⁻¹ ^ 2) := by
      have := (lt_div_iff₀ (show (0 : ℝ) < |xb| + 1 by positivity)).mp hK; linarith
    have : |ψ| ^ K * |xb| ≤ |ψ| ^ K * (|xb| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (abs_nonneg _) _)
    linarith
  -- the integer `B_K(x)`
  set N : ℤ := fibB K a b with hNdef
  have hbinet := (fibLocB_holds K a b).1
  have hfv : fibVal a b = x := rfl
  have hfc : fibConj a b = xb := rfl
  rw [hfv, hfc] at hbinet
  have hφK : 1 ≤ φ ^ K := one_le_pow₀ Real.one_lt_goldenRatio.le
  have hNpos : (0 : ℝ) < N := by
    rw [hbinet]
    have h1 : x ≤ φ ^ K * x := by nlinarith
    have h2 : ψ ^ K * xb < x := by
      have := (le_abs_self (ψ ^ K * xb)).trans_lt (hψK.trans_le (min_le_left _ _)); exact this
    exact div_pos (by linarith) (by positivity)
  have hN0 : 0 ≤ N := by exact_mod_cast hNpos.le
  set n : ℕ := N.toNat
  have hnN : (n : ℤ) = N := Int.toNat_of_nonneg hN0
  have hnN' : (n : ℝ) = N := by exact_mod_cast hnN
  -- the word
  set w : ℤ → ℕ := fun t => if 0 ≤ t + K then fibDigit (t + K).toNat n else 0 with hwdef
  have hsupp : ∀ t, w t ≠ 0 → t ∈ (range (n + 2)).image (fun i : ℕ => (i : ℤ) - K) := by
    intro t ht
    simp only [hwdef] at ht
    split_ifs at ht with h
    · refine mem_image.mpr ⟨(t + K).toNat, mem_range.mpr ?_, by omega⟩
      by_contra hc
      exact ht (fibDigit_eq_zero_of_ge (by omega))
    · exact absurd rfl ht
  have hfin : FibFinWord w := by
    refine ⟨fun t => ?_, fun t => ?_, ?_⟩
    · simp only [hwdef]; split_ifs
      · exact fibDigit_le_one _ _
      · norm_num
    · simp only [hwdef]
      split_ifs with h1 h2
      · have := fibDigit_not_adj (t + K).toNat n
        rwa [show (t + 1 + K).toNat = (t + K).toNat + 1 by omega]
      · omega
      · simp
      · simp
    · refine ((range (n + 2)).image (fun i : ℕ => (i : ℤ) - K)).finite_toSet.subset ?_
      intro t ht; exact hsupp t ht
  refine ⟨w, hfin, ?_⟩
  -- the physical value
  have hphys : φ ^ K * fibPhys w = ∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * φ ^ i := by
    rw [fibc_phys_sum hsupp, sum_image (fun i _ j _ h => by simpa using h), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hw : w ((i : ℤ) - K) = fibDigit i n := by
      simp only [hwdef]; rw [if_pos (by omega), show ((i : ℤ) - K + K).toNat = i by omega]
    rw [hw, mul_left_comm]
    congr 1
    rw [← zpow_natCast φ K, ← zpow_add₀ Real.goldenRatio_ne_zero, ← zpow_natCast]
    congr 1; ring
  have hd01 : ∀ i, i < 2 → fibDigit i n = 0 := fun i hi => fibDigit_small hi
  have hsumF : ∑ i ∈ range (n + 2), fibDigit i n * Nat.fib i = n :=
    fib_sum_digits fun i hi => fib_zeck_lt hi
  set n₁ : ℕ := ∑ i ∈ range (n + 2), fibDigit i n * Nat.fib (i + 1)
  have hP : ∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * φ ^ i = (n : ℝ) * φ + ((n₁ : ℝ) - n) := by
    have e1 : ((n : ℕ) : ℝ) = ∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * Nat.fib i := by
      exact_mod_cast hsumF.symm
    have e2 : (n₁ : ℝ) = ∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * Nat.fib (i + 1) := by
      simp only [n₁]; push_cast; rfl
    rw [e2, e1]
    rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [fibc_phi_pow]; ring
  set N₁ : ℤ := a * Nat.fib (K + 1) + b * Nat.fib (K + 2)
  have hX : φ ^ K * x = (N : ℝ) * φ + ((N₁ : ℝ) - N) := by
    simp only [x, hNdef, N₁, fibB]; push_cast
    have e3 : φ ^ (K + 1) = (Nat.fib (K + 1) : ℝ) * φ + ((Nat.fib (K + 2) : ℝ) - Nat.fib (K + 1)) :=
      fibc_phi_pow (K + 1)
    have e4 := fibc_phi_pow K
    rw [pow_succ] at e3
    linear_combination (a : ℝ) * e4 + (b : ℝ) * e3
  -- `n₁ = N₁`
  have hn1 : ((n₁ : ℤ) : ℝ) - N₁ = ∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * ψ ^ i - ψ ^ K * xb := by
    have e1 : (n₁ : ℝ) = φ * n + ∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * ψ ^ i := by
      have : ((n : ℕ) : ℝ) = ∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * Nat.fib i := by
        exact_mod_cast hsumF.symm
      rw [this, mul_sum, ← sum_add_distrib]
      simp only [n₁]; push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [fibc_fib_succ]; ring
    have e2 : (N₁ : ℝ) = φ * N + ψ ^ K * xb := by
      simp only [N₁, hNdef, fibB, xb]; push_cast
      rw [show K + 2 = (K + 1) + 1 by ring, fibc_fib_succ (K + 1), fibc_fib_succ K]; ring
    push_cast
    rw [e1, e2, hnN']; ring
  have htail : |∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * ψ ^ i| < φ⁻¹ := by
    have h1 : |∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * ψ ^ i| ≤
        ∑ i ∈ Ico 2 (2 + n), (fibDigit i n : ℝ) * φ⁻¹ ^ i := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [range_eq_Ico, show n + 2 = 2 + n by ring,
        ← sum_Ico_consecutive _ (show 0 ≤ 2 by norm_num) (show 2 ≤ 2 + n by omega)]
      have h0 : ∑ i ∈ Ico 0 2, |(fibDigit i n : ℝ) * ψ ^ i| = 0 :=
        sum_eq_zero fun i hi => by rw [hd01 i (mem_Ico.mp hi).2]; simp
      rw [h0, zero_add]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_pow, fib_abs_psi, abs_of_nonneg (Nat.cast_nonneg _)]
    have h2 := fibc_tail (fun i => fibDigit i n) (fun i => fibDigit_le_one i n)
      (fun i => fibDigit_not_adj i n) n 2
    have h3 : φ⁻¹ ^ 2 * φ = φ⁻¹ := by
      rw [pow_two, mul_assoc, inv_mul_cancel₀ Real.goldenRatio_ne_zero, mul_one]
    linarith
  have hlt : |(((n₁ : ℤ) - N₁ : ℤ) : ℝ)| < 1 := by
    push_cast at hn1 ⊢
    rw [hn1]
    have h4 : |ψ ^ K * xb| < φ⁻¹ ^ 2 := hψK.trans_le (min_le_right _ _)
    calc |∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * ψ ^ i - ψ ^ K * xb|
        ≤ |∑ i ∈ range (n + 2), (fibDigit i n : ℝ) * ψ ^ i| + |ψ ^ K * xb| := abs_sub _ _
      _ < φ⁻¹ + φ⁻¹ ^ 2 := add_lt_add htail h4
      _ = 1 := fib_r_sq
  have hn1N : (n₁ : ℤ) = N₁ := by
    have : |((n₁ : ℤ) - N₁ : ℤ)| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at this; omega
  have hn1N' : (n₁ : ℝ) = N₁ := by exact_mod_cast hn1N
  have hfinal : φ ^ K * fibPhys w = φ ^ K * x := by
    rw [hphys, hP, hX, hnN', hn1N']
  exact mul_left_cancel₀ (by positivity) hfinal

/-- Paper: cllt:fibonacci-colors. A finite legal expansion is unique. -/
theorem fibc_unique {w w' : ℤ → ℕ} (hw : FibFinWord w) (hw' : FibFinWord w')
    (h : fibPhys w = fibPhys w') : w = w' := by
  classical
  set s : Finset ℤ := hw.2.2.toFinset ∪ hw'.2.2.toFinset
  have hs : ∀ t, w t ≠ 0 → t ∈ s := fun t ht => mem_union_left _ (by simpa using ht)
  have hs' : ∀ t, w' t ≠ 0 → t ∈ s := fun t ht => mem_union_right _ (by simpa using ht)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ t ∈ s, -(n : ℤ) ≤ t ∧ t < n := by
    refine ⟨∑ t ∈ s, t.natAbs + 1, fun t ht => ?_⟩
    have := single_le_sum (f := fun t : ℤ => t.natAbs) (fun _ _ => Nat.zero_le _) ht
    constructor <;> omega
  set k : ℕ := n + 2
  have hbk := fibc_bk_eq hs hs' (fun t ht => (hn t ht).1) h (k := k) (by omega)
  have hsupp : ∀ (v : ℤ → ℕ), (∀ t, v t ≠ 0 → t ∈ s) →
      ∀ t, v t ≠ 0 → 2 ≤ (k : ℤ) + t ∧ (k : ℤ) + t < (2 * n + 2 : ℕ) := fun v hv t ht => by
    have := hn t (hv t ht); constructor <;> push_cast <;> omega
  funext t
  by_cases ht : (k : ℤ) + t < 0
  · have h1 : w t = 0 := by
      by_contra hc; have := hsupp w hs t hc; omega
    have h2 : w' t = 0 := by
      by_contra hc; have := hsupp w' hs' t hc; omega
    rw [h1, h2]
  · have e1 := fibc_digit_bk hw (hsupp w hs) ((k : ℤ) + t).toNat
    have e2 := fibc_digit_bk hw' (hsupp w' hs') ((k : ℤ) + t).toNat
    rw [hbk] at e1
    rw [show (((k : ℤ) + t).toNat : ℤ) - k = t by omega] at e1 e2
    rw [← e1, ← e2]

/-- Paper: cllt:fibonacci-colors (first part). -/
theorem fibColorsExpansion_holds : FibColorsExpansion := by
  rintro x ⟨a, b, rfl⟩ hx
  obtain ⟨w, hw, hv⟩ := fibc_exists a b hx
  exact ⟨w, ⟨hw, hv⟩, fun w' ⟨hw', hv'⟩ => fibc_unique hw' hw (hv'.trans hv.symm)⟩

end GelfondSarnak.LocalLaws
