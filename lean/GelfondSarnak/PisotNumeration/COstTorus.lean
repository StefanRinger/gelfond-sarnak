import GelfondSarnak.PisotNumeration.COstCircle

/-!
# Ostrowski two-torus coordinates: lift, transition matrices, dual bounds, blocks

Paper: c:ostrowski-detection (`P_h(v) = L_h(αv)`, the matrices `A_{h,h'}`,
c:ostrowski-dual, and the final block estimate).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset Matrix

variable {a : ℕ → ℕ} {A : ℕ}

/-- Paper: c:ostrowski-detection. `P_h(v) = L_h(αv)` for integers `v`. -/
theorem cost_torus_lift (h : ℕ) (v : ℤ) : T2Eq ((v : ℝ) • bvec a h) ((alpha a * v) • lvec a h) := by
  refine ⟨![-(v * pPrev a h), -(v * p a h)], ?_⟩
  funext i
  fin_cases i
  · simp [bvec, lvec, cost_ePrev_eq]; ring
  · simp [bvec, lvec, e]; ring

/-! ### Forward transition products -/

/-- The entries `(F₁₁, F₁₂, F₂₁, F₂₂)` of `F = M_{h+k} ⋯ M_{h+1}`,
`M_j = ((0,1),(1,a_j))`. -/
def fwd (a : ℕ → ℕ) (h : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 0, 1)
  | k + 1 =>
    let F := fwd a h k
    (F.2.2.1, F.2.2.2, a (h + k + 1) * F.2.2.1 + F.1, a (h + k + 1) * F.2.2.2 + F.2.1)

/-- `F (x_{h-1}, x_h) = (x_{h+k-1}, x_{h+k})` for every solution of the recurrence. -/
lemma cost_fwd_apply (X XP : ℕ → ℝ) (hXP : ∀ j, XP (j + 1) = X j)
    (hX : ∀ j, X (j + 1) = a (j + 1) * X j + XP j) (h : ℕ) :
    ∀ k, ((fwd a h k).1 : ℝ) * XP h + (fwd a h k).2.1 * X h = XP (h + k) ∧
      ((fwd a h k).2.2.1 : ℝ) * XP h + (fwd a h k).2.2.2 * X h = X (h + k)
  | 0 => by simp [fwd]
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := cost_fwd_apply X XP hXP hX h k
    simp only [fwd]
    refine ⟨?_, ?_⟩
    · rw [show h + (k + 1) = (h + k) + 1 by ring, hXP]; exact ih2
    · rw [show h + (k + 1) = (h + k) + 1 by ring, hX, ← ih1, ← ih2]; push_cast; ring

lemma cost_fwd_det (h : ℕ) : ∀ k, ((fwd a h k).1 : ℤ) * (fwd a h k).2.2.2 -
    (fwd a h k).2.1 * (fwd a h k).2.2.1 = (-1) ^ k
  | 0 => by simp [fwd]
  | k + 1 => by
    have ih := cost_fwd_det h k
    simp only [fwd]; push_cast; rw [pow_succ]; linear_combination (-1 : ℤ) * ih

lemma cost_q_rec_real (j : ℕ) : (q a (j + 1) : ℝ) = a (j + 1) * q a j + qPrev a j := by
  rw [q_succ]; push_cast; ring

lemma cost_p_rec_real (j : ℕ) : (p a (j + 1) : ℝ) = a (j + 1) * p a j + pPrev a j := by
  rw [p_succ]; push_cast; ring

/-- Bounds on the entries of the forward product. -/
lemma cost_fwd_bound (hb : Bounded a A) (h k : ℕ) :
    ((fwd a h k).1 : ℝ) ≤ 3 * (A + 1) * q a (h + k) / q a h ∧
    ((fwd a h k).2.1 : ℝ) ≤ 3 * (A + 1) * q a (h + k) / q a h ∧
    ((fwd a h k).2.2.1 : ℝ) ≤ 3 * (A + 1) * q a (h + k) / q a h ∧
    ((fwd a h k).2.2.2 : ℝ) ≤ 3 * (A + 1) * q a (h + k) / q a h := by
  have hQ := cost_fwd_apply (a := a) (fun j => (q a j : ℝ)) (fun j => (qPrev a j : ℝ))
    (fun j => rfl) cost_q_rec_real h k
  have hP := cost_fwd_apply (a := a) (fun j => (p a j : ℝ)) (fun j => (pPrev a j : ℝ))
    (fun j => rfl) cost_p_rec_real h k
  obtain ⟨hQ1, hQ2⟩ := hQ
  obtain ⟨hP1, hP2⟩ := hP
  set F := fwd a h k
  have hqh := cost_q_pos_real hb h
  have hqhk := cost_q_pos_real hb (h + k)
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have f1 : (0 : ℝ) ≤ F.1 := Nat.cast_nonneg _
  have f2 : (0 : ℝ) ≤ F.2.1 := Nat.cast_nonneg _
  have f3 : (0 : ℝ) ≤ F.2.2.1 := Nat.cast_nonneg _
  have f4 : (0 : ℝ) ≤ F.2.2.2 := Nat.cast_nonneg _
  have hqp0 : (0 : ℝ) ≤ qPrev a h := Nat.cast_nonneg _
  have hpp0 : (0 : ℝ) ≤ pPrev a h := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p a h := Nat.cast_nonneg _
  have hqPk : (qPrev a (h + k) : ℝ) ≤ q a (h + k) := by exact_mod_cast cost_qPrev_le hb _
  have hpPk : (pPrev a (h + k) : ℝ) ≤ 1 + q a (h + k) := by exact_mod_cast cost_pPrev_le hb _
  have hpk : (p a (h + k) : ℝ) ≤ q a (h + k) := by exact_mod_cast cost_p_le_q hb _
  have h1q : (1 : ℝ) ≤ q a (h + k) := by exact_mod_cast cost_q_pos hb _
  -- the vector `w_h = (p_{h-1} + q_{h-1}, p_h + q_h)` has entries `≥ q_h / (A+1)`
  have hw : (q a h : ℝ) ≤ (A + 1) * (pPrev a h + qPrev a h) := by
    cases h with
    | zero => simp
    | succ i =>
      simp only [pPrev_succ, qPrev_succ]
      have := cost_q_succ_le hb i
      have : (q a (i + 1) : ℝ) ≤ (A + 1) * q a i := by exact_mod_cast this
      have : (0 : ℝ) ≤ p a i := Nat.cast_nonneg _
      nlinarith
  have hw2 : (q a h : ℝ) ≤ (A + 1) * (p a h + q a h) := by nlinarith
  rw [div_eq_mul_inv]
  have key : ∀ (f c : ℝ), 0 ≤ f → (q a h : ℝ) ≤ (A + 1) * c → f * c ≤ 3 * q a (h + k) →
      f ≤ 3 * (A + 1) * q a (h + k) * ((q a h : ℝ))⁻¹ := by
    intro f c hf hc hfc
    rw [← div_eq_mul_inv, le_div_iff₀ hqh]
    nlinarith
  have hq0 : (0 : ℝ) ≤ q a h := hqh.le
  refine ⟨key _ _ f1 hw ?_, key _ _ f2 hw2 ?_, key _ _ f3 hw ?_, key _ _ f4 hw2 ?_⟩
  · linarith [mul_nonneg f2 hp0, mul_nonneg f2 hq0]
  · linarith [mul_nonneg f1 hpp0, mul_nonneg f1 hqp0]
  · linarith [mul_nonneg f4 hp0, mul_nonneg f4 hq0]
  · linarith [mul_nonneg f3 hpp0, mul_nonneg f3 hqp0]

/-- The inverse matrix `A_{h,h+k} = F^{-1} = (-1)^k ((F₂₂, -F₁₂), (-F₂₁, F₁₁))`. -/
def transMat (a : ℕ → ℕ) (h k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (-1 : ℤ) ^ k • !![((fwd a h k).2.2.2 : ℤ), -((fwd a h k).2.1 : ℤ);
    -((fwd a h k).2.2.1 : ℤ), ((fwd a h k).1 : ℤ)]

lemma cost_e_rec_real (j : ℕ) : e a (j + 1) = a (j + 1) * e a j + ePrev a j := cost_e_succ j

/-- Paper: c:ostrowski-detection. The integral matrices `A_{h,h'}`. -/
theorem cost_matrix (hb : Bounded a A) {h h' : ℕ} (hh : h ≤ h') :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ v : ℝ, v • bvec a h = (M.map (Int.cast : ℤ → ℝ)) *ᵥ (v • bvec a h')) ∧
      ∀ i j, |((M i j : ℤ) : ℝ)| ≤ 3 * (A + 1) * q a h' / q a h := by
  obtain ⟨k, rfl⟩ : ∃ k, h' = h + k := ⟨h' - h, by omega⟩
  refine ⟨transMat a h k, fun v => ?_, fun i j => ?_⟩
  · have hE := cost_fwd_apply (a := a) (e a) (ePrev a) (fun j => rfl) cost_e_rec_real h k
    obtain ⟨hE1, hE2⟩ := hE
    have hdet := cost_fwd_det (a := a) h k
    have hdetR : ((fwd a h k).1 : ℝ) * (fwd a h k).2.2.2 - (fwd a h k).2.1 * (fwd a h k).2.2.1 =
        (-1) ^ k := by exact_mod_cast hdet
    have hs : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    funext i
    fin_cases i
    · simp [transMat, bvec, mulVec, dotProduct, Fin.sum_univ_two, ← hE1, ← hE2]
      linear_combination (-(-1 : ℝ) ^ k * v * ePrev a h) * hdetR - v * ePrev a h * hs
    · simp [transMat, bvec, mulVec, dotProduct, Fin.sum_univ_two, ← hE1, ← hE2]
      linear_combination (-(-1 : ℝ) ^ k * v * e a h) * hdetR - v * e a h * hs
  · obtain ⟨b1, b2, b3, b4⟩ := cost_fwd_bound hb h k
    fin_cases i <;> fin_cases j <;>
      simp [transMat, abs_mul, abs_pow] <;> assumption

/-! ### Dual bounds -/

lemma cost_coprime_q_qPrev (h : ℕ) : IsCoprime (q a h : ℤ) (qPrev a h : ℤ) := by
  have hd := cost_det_prev (a := a) h
  refine ⟨(-1) ^ h * pPrev a h, -((-1) ^ h * p a h), ?_⟩
  have h2 : ((-1 : ℤ) ^ h) * (-1) ^ h = 1 := by rw [← mul_pow]; simp
  linear_combination (-(-1 : ℤ) ^ h) * hd + h2

lemma cost_norm_ge_one {k : Fin 2 → ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ ‖k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hk (funext hcon)
  have h1 := norm_le_pi_norm k i
  rw [Int.norm_eq_abs] at h1
  have : (1 : ℝ) ≤ |(k i : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
  linarith

lemma cost_abs_le_norm (k : Fin 2 → ℤ) (i : Fin 2) : |(k i : ℝ)| ≤ ‖k‖ := by
  have := norm_le_pi_norm k i; rwa [Int.norm_eq_abs] at this

lemma cost_dot_l (k : Fin 2 → ℤ) (h : ℕ) :
    k ⬝ᵥ lInt a h = k 0 * qPrev a h + k 1 * q a h := by
  simp [lInt, dotProduct, Fin.sum_univ_two]

lemma cost_dot_b (k : Fin 2 → ℤ) (h : ℕ) :
    castZ2 k ⬝ᵥ bvec a h = (k 0 : ℝ) * ePrev a h + k 1 * e a h := by
  simp [castZ2, bvec, dotProduct, Fin.sum_univ_two]

/-- Paper: c:ostrowski-dual. -/
theorem cost_dual (hb : Bounded a A) (h : ℕ) (k : Fin 2 → ℤ) (hk : k ≠ 0)
    (hkq : ‖k‖ < q a h) :
    k ⬝ᵥ lInt a h ≠ 0 ∧ (1 / (8 * ((A : ℝ) + 1))) / (q a h * ‖k‖) ≤ |castZ2 k ⬝ᵥ bvec a h| ∧
      (1 / (8 * ((A : ℝ) + 1))) * q a h / ‖k‖ ≤ |((k ⬝ᵥ lInt a h : ℤ) : ℝ)| := by
  have hk1 := cost_norm_ge_one hk
  have hqh := cost_q_pos_real hb h
  have hk0 := cost_abs_le_norm k 0
  have hk1' := cost_abs_le_norm k 1
  have hA : (0 : ℝ) < A + 1 := by positivity
  -- nonvanishing
  have hne : k ⬝ᵥ lInt a h ≠ 0 := by
    rw [cost_dot_l]
    intro h0
    have hdvd : (q a h : ℤ) ∣ k 0 * qPrev a h := ⟨-k 1, by linarith⟩
    have h1 := (cost_coprime_q_qPrev (a := a) h).dvd_of_dvd_mul_right hdvd
    have hlt : |k 0| < (q a h : ℤ) := by
      have : (|k 0| : ℝ) < q a h := by linarith
      exact_mod_cast this
    have hk00 : k 0 = 0 := by
      by_contra hne0
      have := Int.le_of_dvd (by positivity) ((dvd_abs _ _).mpr h1)
      omega
    rw [hk00, zero_mul, zero_add] at h0
    have hq0 : (q a h : ℤ) ≠ 0 := by have := cost_q_pos hb h; omega
    have hk11 : k 1 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h hq0
    apply hk; funext i; fin_cases i <;> simp [hk00, hk11]
  set n := k ⬝ᵥ lInt a h with hn
  have hbn : castZ2 k ⬝ᵥ bvec a h = n * alpha a - ((k 0 * pPrev a h + k 1 * p a h : ℤ) : ℝ) := by
    rw [cost_dot_b, hn, cost_dot_l, cost_ePrev_eq]; unfold e; push_cast; ring
  have hdio := cost_dioph hb n hne (k 0 * pPrev a h + k 1 * p a h)
  rw [← hbn] at hdio
  -- size of `n`
  have hnle : |(n : ℝ)| ≤ 2 * ‖k‖ * q a h := by
    rw [hn, cost_dot_l]; push_cast
    have hqp : (qPrev a h : ℝ) ≤ q a h := by exact_mod_cast cost_qPrev_le hb h
    have hqp0 : (0 : ℝ) ≤ qPrev a h := Nat.cast_nonneg _
    calc |(k 0 : ℝ) * qPrev a h + k 1 * q a h| ≤ |(k 0 : ℝ)| * qPrev a h + |(k 1 : ℝ)| * q a h := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hqp0, abs_of_pos hqh]
      _ ≤ ‖k‖ * q a h + ‖k‖ * q a h := by gcongr
      _ = 2 * ‖k‖ * q a h := by ring
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  -- size of `k · b_h`
  have hble : |castZ2 k ⬝ᵥ bvec a h| ≤ 2 * ‖k‖ / q a h := by
    rw [cost_dot_b]
    have h1 := cost_abs_ePrev hb h
    have h2 := cost_abs_e hb h
    have h3 := cost_tPrev_le hb h
    have h4 := cost_t_le_inv_q hb h
    have h5 := cost_tPrev_pos hb h
    have h6 := cost_t_pos hb h
    have : |(k 0 : ℝ) * ePrev a h + k 1 * e a h| ≤ ‖k‖ * (1 / q a h) + ‖k‖ * (1 / q a h) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, h1, h2]
      gcongr
    calc _ ≤ ‖k‖ * (1 / q a h) + ‖k‖ * (1 / q a h) := this
      _ = 2 * ‖k‖ / q a h := by ring
  have hpos : 0 < 4 * ((A : ℝ) + 1) * |(n : ℝ)| := by positivity
  refine ⟨hne, ?_, ?_⟩
  · refine le_trans ?_ hdio
    rw [div_div, div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  · have h1 : 1 / (4 * ((A : ℝ) + 1) * |(n : ℝ)|) ≤ 2 * ‖k‖ / q a h := le_trans hdio hble
    rw [div_le_div_iff₀ hpos hqh] at h1
    rw [mul_div_assoc, one_div_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
    nlinarith

end GelfondSarnak.PisotNumeration.COst
