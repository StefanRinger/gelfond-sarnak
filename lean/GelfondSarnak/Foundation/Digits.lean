module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Digit sums and exact reading of integer blocks

The weights are functions on `ℕ`; only their values on the digits below the
base are read. Normalization at zero is an explicit hypothesis whenever
leading zeroes are inserted. Integer remainders use Euclidean division,
including at negative integers.
-/

set_option autoImplicit false

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: def:digit-weights. The ordinary sum of base-`q` digits. -/
def digitSum (q n : ℕ) : ℕ := (q.digits n).sum

/-- Paper: def:digit-weights. A strongly additive digit sum. -/
noncomputable def weightedDigitSum (q : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((q.digits n).map w).sum

/-- Paper: def:window-product. The nonnegative Euclidean remainder. -/
def integerRemainder (Q m : ℕ) (z : ℤ) : ℕ :=
  (z % (Q : ℤ) ^ m).toNat

/-- Paper: def:window-product. The block at zero-based height `h`. -/
def integerBlock (Q h : ℕ) (z : ℤ) : ℕ :=
  ((z / (Q : ℤ) ^ h) % (Q : ℤ)).toNat

/-- Paper: def:digit-weights. Zero has digit sum zero. -/
@[simp] theorem digitSum_zero (q : ℕ) : digitSum q 0 = 0 := by
  simp [digitSum]

/-- Paper: def:digit-weights. Zero has weighted digit sum zero. -/
@[simp] theorem weightedDigitSum_zero (q : ℕ) (w : ℕ → ℝ) :
    weightedDigitSum q w 0 = 0 := by
  simp [weightedDigitSum]

/-- Paper: def:digit-weights. The canonical digits reconstruct the input. -/
theorem ofDigits_digits (q n : ℕ) : Nat.ofDigits q (q.digits n) = n :=
  Nat.ofDigits_digits q n

/-- Paper: def:digit-weights. Every canonical digit is below the base. -/
theorem digit_lt_base {q n d : ℕ} (hq : 2 ≤ q) (hd : d ∈ q.digits n) : d < q :=
  Nat.digits_lt_base (by omega) hd

/-- Paper: def:digit-weights. The digit sum is bounded by the input. -/
theorem digitSum_le (q n : ℕ) : digitSum q n ≤ n :=
  Nat.digit_sum_le q n

/-- Paper: def:digit-weights. A single digit is read without padding. -/
theorem weightedDigitSum_of_lt {q d : ℕ} (w : ℕ → ℝ) (hw : w 0 = 0)
    (hd : d < q) : weightedDigitSum q w d = w d := by
  by_cases hd0 : d = 0
  · simp [hd0, hw]
  · simp [weightedDigitSum, Nat.digits_of_lt q d hd0 hd]

/-- Paper: def:digit-weights. The value outside the digit alphabet is irrelevant. -/
theorem weightedDigitSum_congr {q n : ℕ} (hq : 2 ≤ q) {w v : ℕ → ℝ}
    (h : ∀ d < q, w d = v d) : weightedDigitSum q w n = weightedDigitSum q v n := by
  unfold weightedDigitSum
  apply congrArg List.sum
  exact List.map_congr_left fun d hd => h d (digit_lt_base hq hd)

/-- Paper: def:digit-weights. Peeling off the least significant digit. -/
theorem weightedDigitSum_mod_div {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hw : w 0 = 0) (n : ℕ) :
    weightedDigitSum q w n = w (n % q) + weightedDigitSum q w (n / q) := by
  by_cases hn : n = 0
  · simp [hn, hw]
  · simp [weightedDigitSum, Nat.digits_eq_cons_digits_div (by omega : 1 < q) hn]

/-- Paper: def:digit-weights. A valid digit list may contain leading zeroes. -/
theorem weightedDigitSum_ofDigits {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hw : w 0 = 0) (L : List ℕ) (hL : ∀ d ∈ L, d < q) :
    weightedDigitSum q w (Nat.ofDigits q L) = (L.map w).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hd : d < q := hL d (by simp)
    have ht : ∀ x ∈ L, x < q := fun x hx => hL x (by simp [hx])
    rw [Nat.ofDigits_cons, weightedDigitSum_mod_div hq w hw]
    rw [Nat.add_mul_div_left d (Nat.ofDigits q L) (by omega)]
    simp [Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd, ih ht]

/-- Paper: def:digit-weights. Leading zeroes do not alter a weighted digit sum. -/
theorem weightedDigitSum_append_zeroes {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hw : w 0 = 0) (L : List ℕ) (hL : ∀ d ∈ L, d < q) (k : ℕ) :
    weightedDigitSum q w (Nat.ofDigits q (L ++ List.replicate k 0)) = (L.map w).sum := by
  simpa using weightedDigitSum_ofDigits hq w hw L hL

/-- Paper: def:digit-weights. Scalar weights recover the ordinary digit sum. -/
theorem weightedDigitSum_scalar (q n : ℕ) (θ : ℝ) :
    weightedDigitSum q (fun d => θ * (d : ℝ)) n = θ * (digitSum q n : ℝ) := by
  unfold weightedDigitSum digitSum
  induction q.digits n with
  | nil => simp
  | cons d L ih => simp [ih, mul_add]

/-- Paper: def:digit-weights. Addition of digit weights is linear. -/
theorem weightedDigitSum_add (q n : ℕ) (w v : ℕ → ℝ) :
    weightedDigitSum q (fun d => w d + v d) n =
      weightedDigitSum q w n + weightedDigitSum q v n := by
  unfold weightedDigitSum
  induction q.digits n with
  | nil => simp
  | cons d L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Paper: def:digit-weights. Negating the weights negates their digit sum. -/
theorem weightedDigitSum_neg (q n : ℕ) (w : ℕ → ℝ) :
    weightedDigitSum q (fun d => -w d) n = -weightedDigitSum q w n := by
  unfold weightedDigitSum
  induction q.digits n with
  | nil => simp
  | cons d L ih => simp [ih, add_comm]

/-- Paper: def:digit-weights. Scaling the weights scales their digit sum. -/
theorem weightedDigitSum_mul (q n : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    weightedDigitSum q (fun d => c * w d) n = c * weightedDigitSum q w n := by
  unfold weightedDigitSum
  induction q.digits n with
  | nil => simp
  | cons d L ih => simp [ih, mul_add]

/-- Paper: b:cons-digit-congruence. The standard obstruction modulo `q - 1`. -/
theorem digitSum_modEq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Nat.ModEq (q - 1) (digitSum q n) n := by
  have hbase : Nat.ModEq (q - 1) q 1 := by
    change q % (q - 1) = 1 % (q - 1)
    nth_rw 1 [show q = 1 + (q - 1) by omega]
    simp
  simpa [digitSum, Nat.ofDigits_one, Nat.ofDigits_digits] using
    (Nat.ofDigits_modEq' q 1 (q - 1) hbase (q.digits n)).symm

/-- Paper: def:window-product. Concatenating a low block and a high tail. -/
theorem weightedDigitSum_add_pow_mul {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hw : w 0 = 0) (b a n : ℕ) (ha : a < q ^ b) :
    weightedDigitSum q w (a + q ^ b * n) =
      weightedDigitSum q w a + weightedDigitSum q w n := by
  let L := q.digits a ++ List.replicate (b - (q.digits a).length) 0 ++ q.digits n
  have hlen : (q.digits a).length ≤ b := (Nat.digits_length_le_iff (by omega) a).2 ha
  have hL : ∀ d ∈ L, d < q := by
    intro d hd
    simp only [L, List.mem_append, List.mem_replicate] at hd
    rcases hd with (hd | ⟨_, rfl⟩) | hd
    · exact digit_lt_base hq hd
    · omega
    · exact digit_lt_base hq hd
  have hvalue : Nat.ofDigits q L = a + q ^ b * n := by
    change Nat.ofDigits q ((q.digits a ++ List.replicate
      (b - (q.digits a).length) 0) ++ q.digits n) = _
    rw [Nat.ofDigits_append]
    simp [Nat.ofDigits_digits, Nat.add_sub_of_le hlen]
  rw [← hvalue, weightedDigitSum_ofDigits hq w hw L hL]
  simp [L, weightedDigitSum, hw]

/-- Paper: b:mb-blockidentity. Grouping consecutive digits into a power base. -/
theorem weightedDigitSum_group_blocks {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (w : ℕ → ℝ) (hw : w 0 = 0) (n : ℕ) :
    weightedDigitSum q w n =
      weightedDigitSum (q ^ b) (weightedDigitSum q w) n := by
  have hQ : 2 ≤ q ^ b := hq.trans (Nat.le_pow (by omega : 0 < b))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hdiv : n / q ^ b < n := Nat.div_lt_self (by omega) (by omega)
    calc
      weightedDigitSum q w n =
          weightedDigitSum q w (n % q ^ b + q ^ b * (n / q ^ b)) := by
            rw [Nat.mod_add_div]
      _ = weightedDigitSum q w (n % q ^ b) + weightedDigitSum q w (n / q ^ b) :=
        weightedDigitSum_add_pow_mul hq w hw b _ _ (Nat.mod_lt _ (by omega))
      _ = weightedDigitSum q w (n % q ^ b) +
          weightedDigitSum (q ^ b) (weightedDigitSum q w) (n / q ^ b) := by
            rw [ih _ hdiv]
      _ = weightedDigitSum (q ^ b) (weightedDigitSum q w) n :=
        (weightedDigitSum_mod_div hQ _ (weightedDigitSum_zero q w) n).symm

/-- Paper: def:window-product. Euclidean remainder decomposition across two blocks. -/
theorem integer_emod_mul (z B Q : ℤ) (hB : 0 < B) (hQ : 0 < Q) :
    z % (B * Q) = z % B + B * ((z / B) % Q) := by
  have hr₀ := Int.emod_nonneg z (ne_of_gt hB)
  have hr₁ := Int.emod_lt_of_pos z hB
  have hs₀ := Int.emod_nonneg (z / B) (ne_of_gt hQ)
  have hs₁ := Int.emod_lt_of_pos (z / B) hQ
  have hz := Int.emod_add_mul_ediv z B
  have hdiv := Int.emod_add_mul_ediv (z / B) Q
  have hBQi : 0 < B * Q := mul_pos hB hQ
  apply ((Int.ediv_emod_unique (a := z) (b := B * Q)
    (r := z % B + B * ((z / B) % Q)) (q := (z / B) / Q) hBQi).2 ?_).2
  refine ⟨?_, add_nonneg hr₀ (mul_nonneg hB.le hs₀), ?_⟩
  · calc
      z % B + B * ((z / B) % Q) + B * Q * (z / B / Q) =
          z % B + B * ((z / B) % Q + Q * (z / B / Q)) := by ring
      _ = z % B + B * (z / B) := by rw [hdiv]
      _ = z := hz
  · have hsQ : (z / B) % Q + 1 ≤ Q := by omega
    have := mul_le_mul_of_nonneg_left hsQ hB.le
    nlinarith

/-- Paper: def:window-product. The remainder is always in the stated natural range. -/
theorem integerRemainder_lt {Q : ℕ} (hQ : 0 < Q) (m : ℕ) (z : ℤ) :
    integerRemainder Q m z < Q ^ m := by
  have hpow : 0 < (Q : ℤ) ^ m := pow_pos (by exact_mod_cast hQ) _
  have hnonneg := Int.emod_nonneg z (ne_of_gt hpow)
  have hlt := Int.emod_lt_of_pos z hpow
  simpa only [integerRemainder, Int.toNat_lt hnonneg, Int.natCast_pow] using hlt

/-- Paper: def:window-product. Every block is a valid digit, including for negative inputs. -/
theorem integerBlock_lt {Q : ℕ} (hQ : 0 < Q) (h : ℕ) (z : ℤ) :
    integerBlock Q h z < Q := by
  have hQz : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hnonneg := Int.emod_nonneg (z / (Q : ℤ) ^ h) (ne_of_gt hQz)
  have hlt := Int.emod_lt_of_pos (z / (Q : ℤ) ^ h) hQz
  simpa only [integerBlock, Int.toNat_lt hnonneg] using hlt

/-- Paper: def:window-product. No blocks means remainder zero. -/
@[simp] theorem integerRemainder_zero (Q : ℕ) (z : ℤ) : integerRemainder Q 0 z = 0 := by
  simp [integerRemainder]

/-- Paper: def:window-product. Adding the next block to a Euclidean remainder. -/
theorem integerRemainder_succ {Q : ℕ} (hQ : 0 < Q) (m : ℕ) (z : ℤ) :
    integerRemainder Q (m + 1) z =
      integerRemainder Q m z + Q ^ m * integerBlock Q m z := by
  have hQz : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hpow : 0 < (Q : ℤ) ^ m := pow_pos hQz _
  have hr₀ := Int.emod_nonneg z (ne_of_gt hpow)
  have hs₀ := Int.emod_nonneg (z / (Q : ℤ) ^ m) (ne_of_gt hQz)
  unfold integerRemainder integerBlock
  rw [pow_succ, integer_emod_mul z _ _ hpow hQz,
    Int.toNat_add hr₀ (mul_nonneg hpow.le hs₀), Int.toNat_mul hpow.le hs₀]
  simp [Int.toNat_pow_of_nonneg hQz.le]

/-- Paper: def:window-product. Exact reading of all blocks of an integer remainder. -/
theorem weightedDigitSum_integerRemainder {Q : ℕ} (hQ : 2 ≤ Q) (w : ℕ → ℝ)
    (hw : w 0 = 0) (m : ℕ) (z : ℤ) :
    weightedDigitSum Q w (integerRemainder Q m z) =
      ∑ h ∈ Finset.range m, w (integerBlock Q h z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [integerRemainder_succ (by omega),
      weightedDigitSum_add_pow_mul hQ w hw m _ _ (integerRemainder_lt (by omega) m z),
      ih, weightedDigitSum_of_lt w hw (integerBlock_lt (by omega) m z),
      Finset.sum_range_succ]

/-- Paper: def:window-product. Exact weighted base-`q` readout through base-`q ^ b` blocks. -/
theorem weightedDigitSum_integerRemainder_blocks {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (w : ℕ → ℝ) (hw : w 0 = 0) (m : ℕ) (z : ℤ) :
    weightedDigitSum q w (integerRemainder (q ^ b) m z) =
      ∑ h ∈ Finset.range m, weightedDigitSum q w (integerBlock (q ^ b) h z) := by
  rw [weightedDigitSum_group_blocks hq hb w hw]
  exact weightedDigitSum_integerRemainder
    (hq.trans (Nat.le_pow (by omega : 0 < b))) _ (weightedDigitSum_zero q w) m z

/-- Paper: def:digit-weights. Natural scalar weights cast the ordinary sum. -/
@[simp] theorem weightedDigitSum_cast (q n : ℕ) :
    weightedDigitSum q (fun d => (d : ℝ)) n = (digitSum q n : ℝ) := by
  simpa using weightedDigitSum_scalar q n 1

/-- Paper: def:digit-weights. A number below the base consists of one digit. -/
theorem digitSum_of_lt (q d : ℕ) (hd : d < q) : digitSum q d = d := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · simp [digitSum, Nat.digits_of_lt q d hd0 hd]

/-- Paper: b:mb-blockidentity. Appending low zeroes preserves a digit sum. -/
theorem digitSum_pow_mul {q : ℕ} (hq : 2 ≤ q) (b n : ℕ) :
    digitSum q (q ^ b * n) = digitSum q n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [digitSum, Nat.digits_base_pow_mul (by omega : 1 < q) (by omega : 0 < n)]

/-- Paper: b:mb-divisoridentity. The digit sum of a power in a power base. -/
theorem digitSum_pow_power_base {u k : ℕ} (hu : 2 ≤ u) (hk : 0 < k) (h : ℕ) :
    digitSum (u ^ k) (u ^ h) = u ^ (h % k) := by
  have hbase : 2 ≤ u ^ k := hu.trans (Nat.le_pow hk)
  have hsmall : u ^ (h % k) < u ^ k :=
    Nat.pow_lt_pow_right (by omega) (Nat.mod_lt h hk)
  have hexp : u ^ h = (u ^ k) ^ (h / k) * u ^ (h % k) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hexp, digitSum_pow_mul hbase, digitSum_of_lt _ _ hsmall]

/-- Paper: b:mb-blockidentity. A finite linear combination of digit weights. -/
theorem weightedDigitSum_sum {ι : Type*} (q n : ℕ) (s : Finset ι) (w : ι → ℕ → ℝ) :
    weightedDigitSum q (fun d => ∑ i ∈ s, w i d) n =
      ∑ i ∈ s, weightedDigitSum q (w i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedDigitSum]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [weightedDigitSum_add, ih]

/-- Paper: b:mb-blockidentity. Grouping the ordinary sum into a power base. -/
theorem digitSum_group_blocks {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (n : ℕ) :
    (digitSum q n : ℝ) =
      weightedDigitSum (q ^ b) (fun d => (digitSum q d : ℝ)) n := by
  have hweight : weightedDigitSum q (fun d => (d : ℝ)) =
      fun d => (digitSum q d : ℝ) := funext (weightedDigitSum_cast q)
  simpa only [weightedDigitSum_cast, hweight] using
    weightedDigitSum_group_blocks hq hb (fun d => (d : ℝ)) (by simp) n

end GelfondSarnak
