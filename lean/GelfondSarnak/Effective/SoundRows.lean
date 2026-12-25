import GelfondSarnak.Effective.Interface

/-!
# Transported rows and the lacunary test

Paper: e:effective. The rows `k M^n` computed by `effRow` are the frequencies of the characters
along the orbit. A row which passes `effKindOK` with kind `perron` or `eigen` grows by a factor
three at every later step, measured by one real functional on the base; a row of kind `zero`
is trivial on the base after one step.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

variable {d : ℕ}

theorem effS_memo (k : Fin d → ℤ) : effMemo k = k := by
  funext a
  simp [effMemo, List.getD_eq_getElem?_getD]

theorem effS_step (σ : Substitution (Fin d)) (k : Fin d → ℤ) :
    effStep σ k = k ᵥ* ampIntIncidence σ := by
  rw [effStep, effS_memo]; rfl

theorem effS_row (σ : Substitution (Fin d)) (n : ℕ) (k : Fin d → ℤ) :
    effRow σ n k = k ᵥ* ampIntIncidence σ ^ n := by
  induction n with
  | zero => simp [effRow]
  | succ n ih =>
    rw [effRow, Function.iterate_succ_apply', ← effRow, ih, effS_step, Matrix.vecMul_vecMul,
      ← pow_succ]

theorem effS_row_add (σ : Substitution (Fin d)) (m n : ℕ) (k : Fin d → ℤ) :
    effRow σ (m + n) k = effRow σ m (effRow σ n k) := Function.iterate_add_apply _ m n k

theorem effS_phase (σ : Substitution (Fin d)) (n : ℕ) (k : Fin d → ℤ)
    (z : Fin d → FrequencyCircle) :
    torusPhase k ((incidenceTorusAction σ)^[n] z) = torusPhase (effRow σ n k) z := by
  rw [ampPhase_action, effS_row]

theorem effS_row_apply (σ : Substitution (Fin d)) (n : ℕ) (k : Fin d → ℤ) (j : Fin d) :
    effRow σ n k j = ∑ i, k i * (ampIntIncidence σ ^ n) i j := by
  rw [effS_row]; rfl

theorem effS_pow_nonneg (σ : Substitution (Fin d)) (n : ℕ) (i j : Fin d) :
    0 ≤ (ampIntIncidence σ ^ n) i j := by
  induction n generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (Int.natCast_nonneg _)

/-- An eigenrow stays an eigenrow. -/
theorem effS_row_eigen (σ : Substitution (Fin d)) (k : Fin d → ℤ) (b : ℤ)
    (h : ∀ i, effStep σ k i = b * k i) (n : ℕ) : effRow σ n k = b ^ n • k := by
  induction n with
  | zero => simp [effRow]
  | succ n ih =>
    rw [effRow, Function.iterate_succ_apply', ← effRow, ih, effS_step, Matrix.smul_vecMul,
      ← effS_step]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, h i]
    ring

theorem effS_row_mono (σ : Substitution (Fin d)) (n : ℕ) {k l : Fin d → ℤ} (h : ∀ i, k i ≤ l i)
    (j : Fin d) : effRow σ n k j ≤ effRow σ n l j := by
  rw [effS_row_apply, effS_row_apply]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (effS_pow_nonneg σ n i j)

theorem effS_row_smul (σ : Substitution (Fin d)) (n : ℕ) (a : ℤ) (k : Fin d → ℤ) :
    effRow σ n (a • k) = a • effRow σ n k := by
  rw [effS_row, effS_row, Matrix.smul_vecMul]

/-- What `effAux` checks. -/
theorem effS_aux {σ : Substitution (Fin d)} {B : ℕ} (h : effAux σ B = true) :
    0 < d ∧ 1 ≤ B ∧ (∀ c i, i ∈ iterateSubstitution σ B c) ∧
      ∀ c, 2 ≤ (iterateSubstitution σ B c).length := of_decide_eq_true h

/-- Every column of the incidence matrix is nonzero. -/
theorem effS_column {σ : Substitution (Fin d)} {B : ℕ} (h : effAux σ B = true) (j : Fin d) :
    ∃ i, 0 < ampIntIncidence σ i j := by
  obtain ⟨hd, hB, hmem, -⟩ := effS_aux h
  obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  have h1 : 0 < (iterateSubstitution σ (n + 1) ⟨0, hd⟩).count j :=
    List.count_pos_iff.mpr (hmem _ _)
  rw [wo_count_iterate, pow_succ, Matrix.mul_apply] at h1
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
  exact ⟨i, by
    have : incidenceMatrix σ i j ≠ 0 := right_ne_zero_of_mul hi
    simp only [ampIntIncidence]; omega⟩

/-- Positive rows stay positive. -/
theorem effS_row_pos {σ : Substitution (Fin d)} {B : ℕ} (h : effAux σ B = true)
    {k : Fin d → ℤ} (hk : ∀ i, 0 < k i) (n : ℕ) (j : Fin d) : 0 < effRow σ n k j := by
  induction n generalizing j with
  | zero => exact hk j
  | succ n ih =>
    rw [effRow, Function.iterate_succ_apply', ← effRow, effS_step]
    obtain ⟨i, hi⟩ := effS_column h j
    change 0 < ∑ l, effRow σ n k l * ampIntIncidence σ l j
    exact Finset.sum_pos' (fun l _ => mul_nonneg (ih l).le (Int.natCast_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (ih i) hi⟩

/-- Paper: e:effective. A positive tripled row is lacunary at all later times. -/
theorem effS_perron_pos {σ : Substitution (Fin d)} {B : ℕ} (h : effAux σ B = true) {G : ℕ}
    {r : Fin d → ℤ} (hr : ∀ i, 0 < r i ∧ 3 * r i ≤ effRow σ G r i) (t : ℕ) (j : Fin d) :
    0 < effRow σ t r j ∧ 3 * effRow σ t r j ≤ effRow σ (t + G) r j := by
  refine ⟨effS_row_pos h (fun i => (hr i).1) t j, ?_⟩
  have h1 := effS_row_mono σ t (k := (3 : ℤ) • r) (l := effRow σ G r)
    (fun i => by simpa using (hr i).2) j
  rw [effS_row_smul, ← effS_row_add] at h1
  simpa using h1

theorem effS_perron_neg {σ : Substitution (Fin d)} {B : ℕ} (h : effAux σ B = true) {G : ℕ}
    {r : Fin d → ℤ} (hr : ∀ i, r i < 0 ∧ effRow σ G r i ≤ 3 * r i) (t : ℕ) (j : Fin d) :
    effRow σ t r j < 0 ∧ effRow σ (t + G) r j ≤ 3 * effRow σ t r j := by
  have hneg : ∀ n, effRow σ n (-r) = -effRow σ n r := fun n => by
    have := effS_row_smul σ n (-1) r
    simpa using this
  have h1 := effS_perron_pos h (G := G) (r := -r)
    (fun i => ⟨by have := (hr i).1; simp only [Pi.neg_apply]; omega, by
      rw [hneg]; have := (hr i).2; simp only [Pi.neg_apply]; omega⟩) t j
  rw [hneg, hneg] at h1
  simp only [Pi.neg_apply] at h1
  omega

/-- The frequency group of a base evaluated on a positive column. -/
theorem effS_perron_abs {σ : Substitution (Fin d)} {B : ℕ} (h : effAux σ B = true) {n G : ℕ}
    {k : Fin d → ℤ} {base : EffBase d} (hk : effKindOK σ base n G k .perron = true)
    (u : Fin d → ℕ) (hu : ∀ i, 0 < u i) (t : ℕ) (ht : n ≤ t) :
    0 < |∑ i, effRow σ t k i * (u i : ℤ)| ∧
      3 * |∑ i, effRow σ t k i * (u i : ℤ)| ≤ |∑ i, effRow σ (t + G) k i * (u i : ℤ)| := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hd : 0 < d := (effS_aux h).1
  have hu' : ∀ i, (0 : ℤ) < u i := fun i => by exact_mod_cast hu i
  have e1 : effRow σ (n + s) k = effRow σ s (effRow σ n k) := by rw [add_comm, effS_row_add]
  have e2 : effRow σ (n + s + G) k = effRow σ (s + G) (effRow σ n k) := by
    rw [show n + s + G = s + G + n by ring, effS_row_add]
  rw [e1, e2]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rcases of_decide_eq_true hk with hr | hr
  · have hp := fun j => effS_perron_pos h hr s j
    have a1 : 0 < ∑ i, effRow σ s (effRow σ n k) i * (u i : ℤ) :=
      Finset.sum_pos (fun i _ => mul_pos (hp i).1 (hu' i)) hne
    have a2 : 3 * ∑ i, effRow σ s (effRow σ n k) i * (u i : ℤ) ≤
        ∑ i, effRow σ (s + G) (effRow σ n k) i * (u i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hp i).2 (hu' i).le
    rw [abs_of_pos a1, abs_of_pos (by omega)]
    exact ⟨a1, a2⟩
  · have hp := fun j => effS_perron_neg h hr s j
    have a1 : ∑ i, effRow σ s (effRow σ n k) i * (u i : ℤ) < 0 :=
      Finset.sum_neg (fun i _ => mul_neg_of_neg_of_pos (hp i).1 (hu' i)) hne
    have a2 : ∑ i, effRow σ (s + G) (effRow σ n k) i * (u i : ℤ) ≤
        3 * ∑ i, effRow σ s (effRow σ n k) i * (u i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hp i).2 (hu' i).le
    rw [abs_of_neg a1, abs_of_neg (by omega)]
    omega

/-- An eigenrow with a nonzero value grows by a factor three. -/
theorem effS_eigen_abs {b x : ℤ} {G : ℕ} (h3 : 3 ≤ |b| ^ G) (hG : 1 ≤ G) (hx : x ≠ 0) (t : ℕ) :
    0 < |b ^ t * x| ∧ 3 * |b ^ t * x| ≤ |b ^ (t + G) * x| := by
  have hb : b ≠ 0 := by
    rintro rfl
    rw [abs_zero, zero_pow (by omega)] at h3
    omega
  refine ⟨abs_pos.mpr (mul_ne_zero (pow_ne_zero _ hb) hx), ?_⟩
  have h0 : 0 ≤ |b ^ t * x| := abs_nonneg _
  calc 3 * |b ^ t * x| ≤ |b| ^ G * |b ^ t * x| := mul_le_mul_of_nonneg_right h3 h0
    _ = |b ^ (t + G) * x| := by rw [pow_add, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]; ring

end GelfondSarnak.Spectral
