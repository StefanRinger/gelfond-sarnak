import GelfondSarnak.LocalLaws.FibCellsA

/-!
# Exact Fibonacci geometry: lifts, tails and agreement

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-cells`:
* `fibCellsLift_holds : FibCellsLift` (`p_h(v) = L_h(φv)` modulo `ℤ²`, level maps);
* `fibCellsTails_holds : FibCellsTails` (cllt:fibonacci-geometry);
* `fibCellsAgreement_holds : FibCellsAgreement` (agreement of circle digit strings, via the
  circle expansion `x ≡ -∑ ψ^i δ_i(x)` and `F_H ψ^i ≡ (-1)^i (φ^{-i} F_H - F_{H-i})`).
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### Powers of `φ⁻¹` -/

lemma fib_zpow_neg_nat (n : ℕ) : φ ^ (-(n : ℤ)) = φ⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

lemma fib_zpow_neg_nat_sub_one (n : ℕ) : φ ^ (-(n : ℤ) - 1) = φ⁻¹ ^ (n + 1) := by
  rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, fib_zpow_neg_nat]

lemma fib_r_mul_phi : φ⁻¹ * φ = 1 := inv_mul_cancel₀ Real.goldenRatio_ne_zero

lemma fib_rpow_mul_phipow (a b : ℕ) (hab : b ≤ a) : φ⁻¹ ^ a * φ ^ b = φ⁻¹ ^ (a - b) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by omega⟩
  rw [pow_add, mul_assoc, ← mul_pow, fib_r_mul_phi, one_pow, mul_one, Nat.add_sub_cancel]

lemma fib_psi_pow_abs (n : ℕ) : |ψ ^ n| = φ⁻¹ ^ n := by rw [abs_pow, fib_abs_psi]

/-- `φ^{-h} = (-1)^h (F_{h+1} - φ F_h)`. -/
lemma fib_phi_neg_pow (h : ℕ) :
    φ⁻¹ ^ h = (-1) ^ h * ((Nat.fib (h + 1) : ℝ) - φ * Nat.fib h) := by
  rw [Real.fib_succ_sub_goldenRatio_mul_fib, Real.inv_goldenRatio, neg_pow]

lemma fib_le_phi_pow (i : ℕ) : (Nat.fib i : ℝ) ≤ φ ^ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | _ | i
    · simp
    · simp; linarith [fib_phi_ge]
    · rw [Nat.fib_add_two, Nat.cast_add]
      have h1 := ih i (by omega); have h2 := ih (i + 1) (by omega)
      have : φ ^ i + φ ^ (i + 1) = φ ^ (i + 2) := by
        rw [pow_succ, pow_succ, pow_succ]; have := Real.goldenRatio_sq
        have hp := pow_pos Real.goldenRatio_pos i
        nlinarith
      linarith

/-- `|φ^{-k} F_{m+k} - F_m| ≤ φ^{-m}`. -/
lemma fib_shift_err (k m : ℕ) :
    |φ⁻¹ ^ k * (Nat.fib (m + k) : ℝ) - Nat.fib m| ≤ φ⁻¹ ^ m := by
  have h5 : (2 : ℝ) ≤ √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs : (0 : ℝ) < √5 := by linarith
  rw [Real.coe_fib_eq, Real.coe_fib_eq]
  have hk : φ⁻¹ ^ k * φ ^ (m + k) = φ ^ m := by
    rw [pow_add, mul_comm (φ ^ m), ← mul_assoc, ← mul_pow, fib_r_mul_phi, one_pow, one_mul]
  have e : φ⁻¹ ^ k * ((φ ^ (m + k) - ψ ^ (m + k)) / √5) - (φ ^ m - ψ ^ m) / √5 =
      (ψ ^ m - φ⁻¹ ^ k * ψ ^ (m + k)) / √5 := by
    rw [mul_div_assoc', div_sub_div_same, mul_sub, hk]; ring
  rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have a1 := fib_psi_pow_abs m
  have a2 := fib_psi_pow_abs (m + k)
  have a3 : |φ⁻¹ ^ k * ψ ^ (m + k)| ≤ φ⁻¹ ^ m := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg fib_r_pos.le _), a2, pow_add]
    have p1 := pow_nonneg fib_r_pos.le m
    have p2 : φ⁻¹ ^ k ≤ 1 := pow_le_one₀ fib_r_pos.le fib_r_lt_one.le
    have p3 := pow_nonneg fib_r_pos.le k
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul p2 p2 p3 zero_le_one) p1]
  have := abs_sub (ψ ^ m) (φ⁻¹ ^ k * ψ ^ (m + k))
  have p1 := pow_nonneg fib_r_pos.le m
  nlinarith

lemma fib_distZ_le (t : ℝ) (k : ℤ) : distZ t ≤ |t - k| := round_le t k

/-- Paper: cllt:fibonacci-geometry. -/
theorem fibCellsTails_holds : FibCellsTails := by
  intro i h hi
  unfold fibT2Norm fibP
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [fib_zpow_neg_nat, fib_zpow_neg_nat_sub_one]
  have hr0 := fib_r_pos
  rcases le_or_gt i h with hih | hih
  · have habs : -|(i : ℤ) - h| = -((h - i : ℕ) : ℤ) := by
      rw [abs_of_nonpos (by omega)]; push_cast [hih]; ring
    rw [habs, fib_zpow_neg_nat]
    have b1 : distZ (φ⁻¹ ^ h * Nat.fib i) ≤ φ⁻¹ ^ (h - i) := by
      refine (fib_distZ_le _ 0).trans ?_
      rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity), ← fib_rpow_mul_phipow h i hih]
      exact mul_le_mul_of_nonneg_left (fib_le_phi_pow i) (by positivity)
    have b2 : distZ (φ⁻¹ ^ (h + 1) * Nat.fib i) ≤ φ⁻¹ ^ (h - i) := by
      refine (fib_distZ_le _ 0).trans ?_
      rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
      calc φ⁻¹ ^ (h + 1) * Nat.fib i ≤ φ⁻¹ ^ (h + 1) * φ ^ i :=
            mul_le_mul_of_nonneg_left (fib_le_phi_pow i) (by positivity)
        _ = φ⁻¹ ^ (h + 1 - i) := fib_rpow_mul_phipow _ _ (by omega)
        _ ≤ φ⁻¹ ^ (h - i) := pow_le_pow_of_le_one hr0.le fib_r_lt_one.le (by omega)
    have := pow_nonneg hr0.le (h - i)
    exact max_le (by linarith) (by linarith)
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 + h := ⟨i - h - 1, by omega⟩
    have habs : -|((m + 1 + h : ℕ) : ℤ) - h| = -((m + 1 : ℕ) : ℤ) := by
      push_cast; rw [abs_of_nonneg (by omega)]; ring
    rw [habs, fib_zpow_neg_nat]
    have b1 : distZ (φ⁻¹ ^ h * Nat.fib (m + 1 + h)) ≤ φ⁻¹ ^ (m + 1) := by
      refine (fib_distZ_le _ (Nat.fib (m + 1))).trans ?_
      rw [Int.cast_natCast]; exact fib_shift_err h (m + 1)
    have b2 : distZ (φ⁻¹ ^ (h + 1) * Nat.fib (m + 1 + h)) ≤ 2 * φ⁻¹ ^ (m + 1) := by
      refine (fib_distZ_le _ (Nat.fib m)).trans ?_
      rw [Int.cast_natCast, show m + 1 + h = m + (h + 1) by omega]
      refine (fib_shift_err (h + 1) m).trans ?_
      have : φ⁻¹ ^ m = φ * φ⁻¹ ^ (m + 1) := by
        rw [pow_succ, mul_comm φ, mul_assoc, fib_r_mul_phi, mul_one]
      rw [this]
      have := pow_nonneg hr0.le (m + 1)
      have : φ ≤ 2 := by
        have := fib_r_le
        have h0 := Real.goldenRatio_pos
        have : φ * φ⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
        nlinarith [Real.goldenRatio_lt_two]
      nlinarith
    have := pow_nonneg hr0.le (m + 1)
    exact max_le (by linarith) (by linarith)

/-! ### Lifts -/

/-- Paper: cllt:fibonacci-cells, the lift `p_h(v) = L_h(φv)` and the level maps. -/
theorem fibCellsLift_holds : FibCellsLift := by
  refine ⟨fun h v => ?_, fun h v => ?_, fun h x => ?_⟩
  · refine ⟨![(-1) ^ h * Nat.fib (h + 1) * v, (-1) ^ (h + 1) * Nat.fib (h + 2) * v], ?_⟩
    funext j
    fin_cases j
    · simp only [fibP, fibL, Pi.sub_apply, Matrix.cons_val_zero, Fin.zero_eta, fib_zpow_neg_nat,
        fib_phi_neg_pow]
      push_cast; ring
    · simp only [fibP, fibL, Pi.sub_apply, Matrix.cons_val_one, Fin.mk_one,
        Matrix.cons_val_fin_one, fib_zpow_neg_nat_sub_one, fib_phi_neg_pow]
      push_cast; ring
  · funext j
    fin_cases j
    · simp only [fibP, fibLevelMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val', fib_zpow_neg_nat, fib_zpow_neg_nat_sub_one]
      have := fib_r_sq
      linear_combination (-(φ⁻¹ ^ h) * v) * this
    · simp only [fibP, fibLevelMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val', fib_zpow_neg_nat, fib_zpow_neg_nat_sub_one]
      ring
  · funext j
    fin_cases j
    · simp only [fibL, fibLevelMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val']
      rw [show h + 1 + 1 = h + 2 by omega, Nat.fib_add_two]
      push_cast; ring
    · simp only [fibL, fibLevelMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val']
      ring


/-! ### Agreement -/

lemma fib_psi_eq : ψ = -φ⁻¹ := by rw [Real.inv_goldenRatio, neg_neg]

lemma fib_inv_one_sub_le : (1 - φ⁻¹)⁻¹ ≤ (3 : ℝ) := by
  have := fib_r_le
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

lemma fib_agree_core (k U B H : ℕ) (hUB : U < B) (hH1 : k + U ≤ H) (hH2 : H ≤ k + U + 1)
    (x x' : ℝ) (hag : ∀ i, k - B ≤ i → i < k + B → fibCircDigit i x = fibCircDigit i x') :
    ∃ n : ℤ, |(Nat.fib H : ℝ) * (x - x') - n| ≤ 9 * φ⁻¹ ^ (B - U) := by
  obtain ⟨nx, hx⟩ := fib_circle_expansion x
  obtain ⟨nx', hx'⟩ := fib_circle_expansion x'
  have hr0 := fib_r_pos; have hr1 := fib_r_lt_one
  set r := φ⁻¹ with hr
  set D : ℕ → ℝ := fun i => (fibCircDigit i x : ℝ) - fibCircDigit i x' with hDdef
  have hD : ∀ i, |D i| ≤ 1 := fun i => by
    have a := fibCircDigit_le_one i x; have b := fibCircDigit_le_one i x'
    simp only [hDdef]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 a with a | a <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b with b | b <;> simp [a, b]
  set g : ℕ → ℝ := fun i => -((Nat.fib H : ℝ) * ψ ^ i * D i) with hgdef
  have hg : HasSum g ((Nat.fib H : ℝ) * ((x - nx) - (x' - nx'))) := by
    have := (hx.sub hx').mul_left (Nat.fib H : ℝ)
    convert this using 1; funext i; simp only [hgdef, hDdef]; ring
  set N := k + B with hN
  set lo := k - B with hlo
  have hT := (hasSum_nat_add_iff' N).2 hg
  set T := (Nat.fib H : ℝ) * ((x - nx) - (x' - nx')) - ∑ i ∈ range N, g i with hTdef
  -- the tail
  have hTb : |T| ≤ 3 * r ^ (N - H) := by
    have hb : ∀ j, |g (j + N)| ≤ r ^ (N - H) * r ^ j := fun j => by
      simp only [hgdef, abs_neg, abs_mul, Nat.abs_cast, fib_psi_pow_abs]
      have h1 := fib_le_phi_pow H
      have h2 := hD (j + N)
      calc (Nat.fib H : ℝ) * r ^ (j + N) * |D (j + N)| ≤ φ ^ H * r ^ (j + N) * 1 := by
            have := pow_nonneg hr0.le (j + N)
            have := abs_nonneg (D (j + N))
            have : 0 ≤ (Nat.fib H : ℝ) := Nat.cast_nonneg _
            gcongr
        _ = r ^ (N - H) * r ^ j := by
            rw [mul_one, mul_comm, fib_rpow_mul_phipow _ _ (by omega), ← pow_add]
            congr 1; omega
    have hG := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (r ^ (N - H))
    have u1 : T ≤ r ^ (N - H) * (1 - r)⁻¹ :=
      hasSum_le (fun j => (le_abs_self _).trans (hb j)) hT hG
    have u2 : -T ≤ r ^ (N - H) * (1 - r)⁻¹ :=
      hasSum_le (fun j => (neg_le_abs _).trans (hb j)) hT.neg hG
    have := pow_nonneg hr0.le (N - H)
    have := fib_inv_one_sub_le
    rw [abs_le]; constructor <;> nlinarith
  -- the head
  have hsplit : ∑ i ∈ range N, g i = ∑ i ∈ range lo, g i := by
    rw [← Finset.sum_range_add_sum_Ico g (show lo ≤ N by omega)]
    rw [Finset.sum_eq_zero (s := Ico lo N) (fun i hi => ?_), add_zero]
    simp only [hgdef, hDdef]; rw [hag i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2]; ring
  set ε : ℕ → ℝ := fun i => r ^ i * Nat.fib H - Nat.fib (H - i) with hεdef
  have hgi : ∀ i ∈ range lo, g i =
      -((-1) ^ i * (Nat.fib (H - i) : ℝ) * D i) - (-1) ^ i * ε i * D i := by
    intro i _; simp only [hgdef, hεdef]; rw [fib_psi_eq, neg_pow]; ring
  have hεb : ∀ i ∈ range lo, |ε i| ≤ r ^ (H - i) := by
    intro i hi
    have : i ≤ H := by have := mem_range.1 hi; omega
    have := fib_shift_err i (H - i); rwa [show H - i + i = H by omega] at this
  refine ⟨Nat.fib H * (nx - nx') + ∑ i ∈ range lo,
    -((-1) ^ i * (Nat.fib (H - i) : ℤ) * ((fibCircDigit i x : ℤ) - fibCircDigit i x')), ?_⟩
  have key : (Nat.fib H : ℝ) * (x - x') - ((Nat.fib H * (nx - nx') + ∑ i ∈ range lo,
      -((-1) ^ i * (Nat.fib (H - i) : ℤ) * ((fibCircDigit i x : ℤ) - fibCircDigit i x')) : ℤ) : ℝ) =
      (∑ i ∈ range lo, -((-1) ^ i * ε i * D i)) + T := by
    have e1 : T = (Nat.fib H : ℝ) * ((x - nx) - (x' - nx')) - ∑ i ∈ range lo, g i := by
      rw [hTdef, hsplit]
    have hc : ∀ i, (((-((-1) ^ i * (Nat.fib (H - i) : ℤ) *
        ((fibCircDigit i x : ℤ) - fibCircDigit i x'))) : ℤ) : ℝ) =
        -((-1) ^ i * (Nat.fib (H - i) : ℝ) * D i) := fun i => by
      simp only [hDdef]; push_cast; ring
    rw [Int.cast_add, Int.cast_sum, Finset.sum_congr rfl (fun i _ => hc i), e1,
      Finset.sum_congr rfl hgi, Finset.sum_sub_distrib]
    simp only [Finset.sum_neg_distrib]
    push_cast
    ring
  rw [key]
  have hhead : |∑ i ∈ range lo, -((-1) ^ i * ε i * D i)| ≤ 3 * r ^ (B - U) := by
    rcases Nat.eq_zero_or_pos lo with h0 | hpos
    · rw [h0]; simp only [range_zero, sum_empty, abs_zero]; positivity
    · calc |∑ i ∈ range lo, -((-1) ^ i * ε i * D i)| ≤ ∑ i ∈ range lo, r ^ (H - i) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
            rw [abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have := hεb i hi; have := hD i; have := abs_nonneg (ε i)
            nlinarith
        _ = ∑ j ∈ range lo, r ^ (H - lo + 1) * r ^ j := by
            rw [← Finset.sum_range_reflect]
            refine Finset.sum_congr rfl fun j hj => ?_
            have := mem_range.1 hj
            rw [← pow_add]; congr 1; omega
        _ = r ^ (H - lo + 1) * ∑ j ∈ range lo, r ^ j := by rw [Finset.mul_sum]
        _ ≤ r ^ (H - lo + 1) * 3 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := geom_sum_Ico_le_of_lt_one (m := 0) (n := lo) hr0.le hr1
            rw [Finset.range_eq_Ico]
            simp only [pow_zero] at this
            have h3 := fib_inv_one_sub_le
            rw [div_eq_mul_inv, one_mul] at this
            linarith
        _ ≤ 3 * r ^ (B - U) := by
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) (by norm_num)
  have htail : 3 * r ^ (N - H) ≤ 6 * r ^ (B - U) := by
    have : r ^ (N - H) ≤ r ^ (B - U - 1) := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have e : r ^ (B - U - 1) = φ * r ^ (B - U) := by
      rw [show B - U = B - U - 1 + 1 by omega, pow_succ, show B - U - 1 + 1 - 1 = B - U - 1 by omega,
        mul_comm φ, mul_assoc, hr, fib_r_mul_phi, mul_one]
    have := pow_nonneg hr0.le (B - U)
    nlinarith [Real.goldenRatio_lt_two]
  calc |(∑ i ∈ range lo, -((-1) ^ i * ε i * D i)) + T|
      ≤ |∑ i ∈ range lo, -((-1) ^ i * ε i * D i)| + |T| := abs_add_le _ _
    _ ≤ 9 * r ^ (B - U) := by linarith

lemma fib_distZ_sign (j : ℕ) (t : ℝ) (n : ℤ) : distZ ((-1) ^ j * t) ≤ |t - n| := by
  refine (fib_distZ_le _ ((-1) ^ j * n)).trans (le_of_eq ?_)
  push_cast
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Paper: cllt:fibonacci-cells, agreement of digit strings. -/
theorem fibCellsAgreement_holds : FibCellsAgreement := by
  intro k U B hUB x x' hag
  obtain ⟨n1, h1⟩ := fib_agree_core k U B (k + U) hUB le_rfl (by omega) x x' hag
  obtain ⟨n2, h2⟩ := fib_agree_core k U B (k + U + 1) hUB (by omega) le_rfl x x' hag
  have he : φ ^ ((U : ℤ) - B) = φ⁻¹ ^ (B - U) := by
    rw [show (U : ℤ) - B = -((B - U : ℕ) : ℤ) by push_cast [hUB.le]; ring, fib_zpow_neg_nat]
  rw [he]
  unfold fibT2Norm fibL
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hp := pow_nonneg fib_r_pos.le (B - U)
  refine max_le ?_ ?_
  · rw [show (-1) ^ (k + U + 1) * (Nat.fib (k + U) : ℝ) * x - (-1) ^ (k + U + 1) * Nat.fib (k + U) * x'
        = (-1) ^ (k + U + 1) * ((Nat.fib (k + U) : ℝ) * (x - x')) by ring]
    exact (fib_distZ_sign _ _ n1).trans (by linarith)
  · rw [show (-1) ^ (k + U) * (Nat.fib (k + U + 1) : ℝ) * x - (-1) ^ (k + U) * Nat.fib (k + U + 1) * x'
        = (-1) ^ (k + U) * ((Nat.fib (k + U + 1) : ℝ) * (x - x')) by ring]
    exact (fib_distZ_sign _ _ n2).trans (by linarith)

end GelfondSarnak.LocalLaws
