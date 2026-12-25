import GelfondSarnak.LocalLaws.ToolsMarkovPerron

/-!
# Lemma `a:markov-moments`, the perturbed Perron eigenvalue

Paper, `sections/local-limit-tools.tex`, proof of Lemma
`a:markov-moments`: "Its simple eigenvalue `λ(z)` through one and its spectral projection are
analytic near zero. All other eigenvalues lie in a fixed disc of radius `ρ < inf|λ(z)|` after
shrinking that neighbourhood. The resolvent formula for the remaining powers gives an error
`O(|z|ρ^n)` … The projection factor for any initial probability row is `1 + O(|z|)`."

Instead of analytic perturbation theory we use only what the statement needs, with explicit
constants: a right and a left eigenvector of `P + E` near `1` and `π`, found by a contraction on
the unit ball (`perturbed_eigvec`), the rank one projection built from them, and a uniform
geometric bound for the powers of the complementary part (`pow_perturb`). Matrices carry the
`L∞` operator norm (local instance).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Matrix Filter Topology
open scoped BigOperators

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Norm facts -/

theorem mnorm_entry_le (A : Matrix V V ℂ) (i j : V) : ‖A i j‖ ≤ ‖A‖ := by
  have h1 : (A *ᵥ Pi.single j 1) i = A i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  calc ‖A i j‖ = ‖(A *ᵥ Pi.single j 1) i‖ := by rw [h1]
    _ ≤ ‖A *ᵥ Pi.single j 1‖ := norm_le_pi_norm _ i
    _ ≤ ‖A‖ * ‖(Pi.single j (1 : ℂ) : V → ℂ)‖ := Matrix.linfty_opNorm_mulVec _ _
    _ = ‖A‖ := by rw [Pi.norm_single, norm_one, mul_one]

theorem mnorm_le_of_rows (A : Matrix V V ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ b) : ‖A‖ ≤ b := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i : V => ∑ j : V, ‖A i j‖₊) ≤ ⟨b, hb⟩ := by
    refine Finset.sup_le fun i _ => NNReal.coe_le_coe.1 ?_
    simp only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_mk]
    exact h i
  exact NNReal.coe_le_coe.2 this

theorem mnorm_le_card_mul (A : Matrix V V ℂ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, ‖A i j‖ ≤ b) :
    ‖A‖ ≤ Fintype.card V * b :=
  mnorm_le_of_rows A (by positivity) fun i => by
    calc ∑ j, ‖A i j‖ ≤ ∑ _j : V, b := Finset.sum_le_sum fun j _ => h i j
      _ = Fintype.card V * b := by simp

theorem mnorm_transpose_le (A : Matrix V V ℂ) : ‖Aᵀ‖ ≤ Fintype.card V * ‖A‖ :=
  mnorm_le_card_mul _ (norm_nonneg _) fun i j => mnorm_entry_le A j i

theorem norm_dotProduct_le' (l x : V → ℂ) : ‖l ⬝ᵥ x‖ ≤ (∑ i, ‖l i‖) * ‖x‖ := by
  unfold dotProduct
  calc ‖∑ i, l i * x i‖ ≤ ∑ i, ‖l i * x i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖l i‖ * ‖x‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem sum_norm_le_card (y : V → ℂ) : ∑ j, ‖y j‖ ≤ Fintype.card V * ‖y‖ := by
  calc ∑ j, ‖y j‖ ≤ ∑ _j : V, ‖y‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm y j
    _ = _ := by simp

theorem mnorm_vecMulVec_le (x y : V → ℂ) : ‖vecMulVec x y‖ ≤ ‖x‖ * ∑ j, ‖y j‖ :=
  mnorm_le_of_rows _ (by positivity) fun i => by
    simp only [vecMulVec_apply, norm_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x i)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem norm_one_vec [Nonempty V] : ‖(1 : V → ℂ)‖ = 1 := by
  show ‖fun _ : V => (1 : ℂ)‖ = 1
  rw [pi_norm_const, norm_one]

theorem vecMulVec_mulVec' (x y w : V → ℂ) : vecMulVec x y *ᵥ w = (y ⬝ᵥ w) • x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vecMulVec_smul_left (c : ℂ) (x y : V → ℂ) : vecMulVec (c • x) y = c • vecMulVec x y := by
  ext i j; simp [vecMulVec_apply, mul_assoc]

/-- Telescoping for matrix powers. -/
theorem mnorm_pow_sub_pow_le [Nonempty V] (A B : Matrix V V ℂ) {R : ℝ} (hR : 1 ≤ R)
    (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) : ∀ m : ℕ, ‖B ^ m - A ^ m‖ ≤ m * R ^ m * ‖B - A‖ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : B ^ (m + 1) - A ^ (m + 1) = B * (B ^ m - A ^ m) + (B - A) * A ^ m := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hsplit]
    have hAm : ‖A ^ m‖ ≤ R ^ m := (norm_pow_le A m).trans (pow_le_pow_left₀ (norm_nonneg _) hA m)
    have hη := norm_nonneg (B - A)
    have hRm : R ^ m ≤ R ^ (m + 1) := pow_le_pow_right₀ hR (Nat.le_succ m)
    calc ‖B * (B ^ m - A ^ m) + (B - A) * A ^ m‖
        ≤ ‖B‖ * ‖B ^ m - A ^ m‖ + ‖B - A‖ * ‖A ^ m‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ R * (m * R ^ m * ‖B - A‖) + ‖B - A‖ * R ^ m :=
          add_le_add (mul_le_mul hB ih (norm_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_left hAm hη)
      _ = m * R ^ (m + 1) * ‖B - A‖ + ‖B - A‖ * R ^ m := by ring
      _ ≤ m * R ^ (m + 1) * ‖B - A‖ + ‖B - A‖ * R ^ (m + 1) := by
          gcongr
      _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * ‖B - A‖ := by push_cast; ring

/-- A uniform geometric bound for the powers of all small perturbations of a matrix with
geometrically decaying powers. -/
theorem pow_perturb [Nonempty V] {A : Matrix V V ℂ} {C₀ ρ₀ : ℝ} (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ < 1)
    (hA : ∀ m : ℕ, ‖A ^ m‖ ≤ C₀ * ρ₀ ^ m) :
    ∃ η > 0, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ B : Matrix V V ℂ, ‖B - A‖ ≤ η → ∀ m : ℕ, ‖B ^ m‖ ≤ C * ρ ^ m := by
  have hC₀ : 1 ≤ C₀ := by have := hA 0; simpa using this
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (4 * C₀) by positivity) hρ₀1
  set m₀ := k + 1 with hm₀def
  have hm₀pos : 0 < m₀ := Nat.succ_pos k
  have hm₀ : C₀ * ρ₀ ^ m₀ ≤ 1 / 4 := by
    have h1 : ρ₀ ^ m₀ ≤ ρ₀ ^ k := pow_le_pow_of_le_one hρ₀0 hρ₀1.le (Nat.le_succ k)
    have h4 : C₀ * (1 / (4 * C₀)) = 1 / 4 := by field_simp
    calc C₀ * ρ₀ ^ m₀ ≤ C₀ * (1 / (4 * C₀)) :=
          mul_le_mul_of_nonneg_left (h1.trans hk.le) (by linarith)
      _ = 1 / 4 := h4
  set R := ‖A‖ + 1 with hRdef
  have hR : 1 ≤ R := by linarith [norm_nonneg A]
  set η := min 1 (1 / (4 * m₀ * R ^ m₀)) with hηdef
  have hη : 0 < η := lt_min one_pos (by positivity)
  set ρ : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / m₀) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hρm : ρ ^ m₀ = 1 / 2 := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    field_simp
    simp
  refine ⟨η, hη, 2 * R ^ m₀, ρ, by positivity, hρ0, hρ1, fun B hB m => ?_⟩
  have hBn : ‖B‖ ≤ R := by
    calc ‖B‖ = ‖(B - A) + A‖ := by rw [sub_add_cancel]
      _ ≤ ‖B - A‖ + ‖A‖ := norm_add_le _ _
      _ ≤ 1 + ‖A‖ := by linarith [min_le_left 1 (1 / (4 * m₀ * R ^ m₀))]
      _ = R := by ring
  have hBm₀ : ‖B ^ m₀‖ ≤ 1 / 2 := by
    have h1 := mnorm_pow_sub_pow_le A B hR (by linarith) hBn m₀
    have h2 : (m₀ : ℝ) * R ^ m₀ * ‖B - A‖ ≤ 1 / 4 := by
      have : ‖B - A‖ ≤ 1 / (4 * m₀ * R ^ m₀) := hB.trans (min_le_right _ _)
      calc (m₀ : ℝ) * R ^ m₀ * ‖B - A‖ ≤ m₀ * R ^ m₀ * (1 / (4 * m₀ * R ^ m₀)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / 4 := by field_simp
    have h3 := hA m₀
    calc ‖B ^ m₀‖ = ‖(B ^ m₀ - A ^ m₀) + A ^ m₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖B ^ m₀ - A ^ m₀‖ + ‖A ^ m₀‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := by linarith
      _ = 1 / 2 := by norm_num
  have hm : m₀ * (m / m₀) + m % m₀ = m := Nat.div_add_mod m m₀
  have hpow : B ^ m = (B ^ m₀) ^ (m / m₀) * B ^ (m % m₀) := by
    rw [← pow_mul, ← pow_add, hm]
  have hs : ‖B ^ (m % m₀)‖ ≤ R ^ m₀ := by
    calc ‖B ^ (m % m₀)‖ ≤ ‖B‖ ^ (m % m₀) := norm_pow_le _ _
      _ ≤ R ^ (m % m₀) := pow_le_pow_left₀ (norm_nonneg _) hBn _
      _ ≤ R ^ m₀ := pow_le_pow_right₀ hR (Nat.mod_lt _ hm₀pos).le
  have hq : ‖(B ^ m₀) ^ (m / m₀)‖ ≤ (1 / 2) ^ (m / m₀) :=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hBm₀ _)
  have hgeo : (1 / 2 : ℝ) ^ (m / m₀) ≤ 2 * ρ ^ m := by
    have hlt : m ≤ m₀ * (m / m₀) + m₀ := by
      have := Nat.lt_mul_div_succ m hm₀pos
      linarith
    have h1 : ρ ^ (m₀ * (m / m₀) + m₀) ≤ ρ ^ m := pow_le_pow_of_le_one hρ0.le hρ1.le hlt
    rw [pow_add, pow_mul, hρm] at h1
    linarith
  rw [hpow]
  calc ‖(B ^ m₀) ^ (m / m₀) * B ^ (m % m₀)‖
      ≤ ‖(B ^ m₀) ^ (m / m₀)‖ * ‖B ^ (m % m₀)‖ := norm_mul_le _ _
    _ ≤ (1 / 2) ^ (m / m₀) * R ^ m₀ := mul_le_mul hq hs (norm_nonneg _) (by positivity)
    _ ≤ 2 * ρ ^ m * R ^ m₀ := mul_le_mul_of_nonneg_right hgeo (by positivity)
    _ = 2 * R ^ m₀ * ρ ^ m := by ring

/-- A perturbed eigenvector by contraction: if `Mr = r`, `lM = l`, `l·r = 1` and `S` inverts
`I − M + r l`, then every small `E` has an eigenvector `r + u` of `M + E` with `l·u = 0`,
eigenvalue `1 + l·E(r + u)`, `‖u‖ = O(‖E‖)` and `u = S(Er − (l·Er)r) + O(‖E‖²)`. -/
theorem perturbed_eigvec (M S : Matrix V V ℂ) (r l : V → ℂ) (hr : M *ᵥ r = r) (hl : l ᵥ* M = l)
    (hlr : l ⬝ᵥ r = 1) (hS2 : (1 - M + vecMulVec r l) * S = 1) :
    ∃ ε₀ > 0, ∃ K₁ ≥ 0, ∃ U : Matrix V V ℂ → V → ℂ, ∀ E : Matrix V V ℂ, ‖E‖ ≤ ε₀ →
      l ⬝ᵥ U E = 0 ∧ ‖U E‖ ≤ K₁ * ‖E‖ ∧
      (M + E) *ᵥ (r + U E) = (1 + l ⬝ᵥ (E *ᵥ (r + U E))) • (r + U E) ∧
      ‖U E - S *ᵥ (E *ᵥ r - (l ⬝ᵥ (E *ᵥ r)) • r)‖ ≤ K₁ * ‖E‖ ^ 2 := by
  set Λ : ℝ := ∑ i, ‖l i‖ with hΛdef
  set R : ℝ := ‖r‖ + 1 with hRdef
  set σ : ℝ := ‖S‖ with hσdef
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := by linarith [norm_nonneg r]
  have hσ : 0 ≤ σ := norm_nonneg _
  set ε₀ : ℝ := 1 / (2 * (σ + 1) * (1 + 2 * Λ * R) * R) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  set K₁ : ℝ := σ * R * (1 + Λ * R) + σ * (1 + 2 * Λ * R) * (σ * R * (1 + Λ * R)) with hK₁def
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨ε₀, hε₀, K₁, hK₁, ?_⟩
  have hlS : l ᵥ* S = l := by
    have h1 : l ᵥ* (1 - M + vecMulVec r l) = l := by
      rw [Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one, hl, vecMul_vecMulVec, hlr,
        one_smul, sub_self, zero_add]
    calc l ᵥ* S = (l ᵥ* (1 - M + vecMulVec r l)) ᵥ* S := by rw [h1]
      _ = l ᵥ* ((1 - M + vecMulVec r l) * S) := Matrix.vecMul_vecMul _ _ _
      _ = l := by rw [hS2, Matrix.vecMul_one]
  let Φ : Matrix V V ℂ → (V → ℂ) → V → ℂ := fun E w => E *ᵥ w - (l ⬝ᵥ (E *ᵥ w)) • w
  have hΦbound : ∀ (E : Matrix V V ℂ) (w : V → ℂ), ‖w‖ ≤ R →
      ‖Φ E w‖ ≤ ‖E‖ * R * (1 + Λ * R) := by
    intro E w hw
    have h1 : ‖E *ᵥ w‖ ≤ ‖E‖ * R :=
      (Matrix.linfty_opNorm_mulVec E w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    have h2 : ‖l ⬝ᵥ (E *ᵥ w)‖ ≤ Λ * (‖E‖ * R) :=
      (norm_dotProduct_le' l _).trans (mul_le_mul_of_nonneg_left h1 hΛ)
    calc ‖Φ E w‖ ≤ ‖E *ᵥ w‖ + ‖(l ⬝ᵥ (E *ᵥ w)) • w‖ := norm_sub_le _ _
      _ ≤ ‖E‖ * R + Λ * (‖E‖ * R) * R := by
          rw [norm_smul]
          exact add_le_add h1 (mul_le_mul h2 hw (norm_nonneg _) (by positivity))
      _ = ‖E‖ * R * (1 + Λ * R) := by ring
  have hΦlip : ∀ (E : Matrix V V ℂ) (w w' : V → ℂ), ‖w‖ ≤ R → ‖w'‖ ≤ R →
      ‖Φ E w - Φ E w'‖ ≤ ‖E‖ * (1 + 2 * Λ * R) * ‖w - w'‖ := by
    intro E w w' hw hw'
    have hid : Φ E w - Φ E w' = E *ᵥ (w - w') - (l ⬝ᵥ (E *ᵥ (w - w'))) • w -
        (l ⬝ᵥ (E *ᵥ w')) • (w - w') := by
      simp only [Φ, Matrix.mulVec_sub, dotProduct_sub, sub_smul, smul_sub]; abel
    rw [hid]
    have h1 : ‖E *ᵥ (w - w')‖ ≤ ‖E‖ * ‖w - w'‖ := Matrix.linfty_opNorm_mulVec _ _
    have h2 : ‖l ⬝ᵥ (E *ᵥ (w - w'))‖ ≤ Λ * (‖E‖ * ‖w - w'‖) :=
      (norm_dotProduct_le' _ _).trans (mul_le_mul_of_nonneg_left h1 hΛ)
    have h3 : ‖E *ᵥ w'‖ ≤ ‖E‖ * R :=
      (Matrix.linfty_opNorm_mulVec E w').trans (mul_le_mul_of_nonneg_left hw' (norm_nonneg _))
    have h4 : ‖l ⬝ᵥ (E *ᵥ w')‖ ≤ Λ * (‖E‖ * R) :=
      (norm_dotProduct_le' _ _).trans (mul_le_mul_of_nonneg_left h3 hΛ)
    calc _ ≤ ‖E *ᵥ (w - w')‖ + ‖(l ⬝ᵥ (E *ᵥ (w - w'))) • w‖ +
          ‖(l ⬝ᵥ (E *ᵥ w')) • (w - w')‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ ‖E‖ * ‖w - w'‖ + Λ * (‖E‖ * ‖w - w'‖) * R + Λ * (‖E‖ * R) * ‖w - w'‖ := by
          rw [norm_smul, norm_smul]
          exact add_le_add (add_le_add h1 (mul_le_mul h2 hw (norm_nonneg _) (by positivity)))
            (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      _ = _ := by ring
  have key : ∀ E : Matrix V V ℂ, ∃ u : V → ℂ, ‖E‖ ≤ ε₀ →
      (l ⬝ᵥ u = 0 ∧ ‖u‖ ≤ K₁ * ‖E‖ ∧
      (M + E) *ᵥ (r + u) = (1 + l ⬝ᵥ (E *ᵥ (r + u))) • (r + u) ∧
      ‖u - S *ᵥ (E *ᵥ r - (l ⬝ᵥ (E *ᵥ r)) • r)‖ ≤ K₁ * ‖E‖ ^ 2) := by
    intro E
    by_cases hE : ‖E‖ ≤ ε₀
    swap
    · exact ⟨0, fun h => absurd h hE⟩
    have hEn := norm_nonneg E
    have hprod : (σ + 1) * (ε₀ * R * (1 + 2 * Λ * R)) = 1 / 2 := by
      rw [hε₀def]; field_simp
    have hsmall1 : σ * (‖E‖ * R * (1 + Λ * R)) ≤ 1 := by
      have : σ * (‖E‖ * R * (1 + Λ * R)) ≤ (σ + 1) * (ε₀ * R * (1 + 2 * Λ * R)) := by
        gcongr
        · linarith
        · linarith [mul_nonneg hΛ (by linarith : (0:ℝ) ≤ R)]
      linarith
    have hsmall2 : σ * (‖E‖ * (1 + 2 * Λ * R)) ≤ 1 / 2 := by
      have h0 : 0 ≤ 1 + 2 * Λ * R := by positivity
      have h1 : ‖E‖ * (1 + 2 * Λ * R) ≤ ε₀ * R * (1 + 2 * Λ * R) := by
        apply mul_le_mul_of_nonneg_right _ h0
        calc ‖E‖ ≤ ε₀ := hE
          _ ≤ ε₀ * R := le_mul_of_one_le_right hε₀.le hR
      have : σ * (‖E‖ * (1 + 2 * Λ * R)) ≤ (σ + 1) * (ε₀ * R * (1 + 2 * Λ * R)) :=
        mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      linarith
    have hsmall3 : Λ * (‖E‖ * R) ≤ 1 / 2 := by
      have h1 : Λ ≤ (σ + 1) * (1 + 2 * Λ * R) := by
        nlinarith [mul_nonneg hΛ (by linarith : (0:ℝ) ≤ R), mul_nonneg hσ hΛ,
          mul_nonneg (mul_nonneg hσ hΛ) (by linarith : (0:ℝ) ≤ R)]
      have h2 : Λ * (‖E‖ * R) ≤ (σ + 1) * (1 + 2 * Λ * R) * (ε₀ * R) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right hE (by linarith)) (by positivity)
          (by positivity)
      have h3 : (σ + 1) * (1 + 2 * Λ * R) * (ε₀ * R) = 1 / 2 := by
        rw [← hprod]; ring
      linarith
    set s : Set (V → ℂ) := Metric.closedBall 0 1 with hsdef
    have hball : ∀ u : V → ℂ, u ∈ s → ‖r + u‖ ≤ R := by
      intro u hu
      have : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      calc ‖r + u‖ ≤ ‖r‖ + ‖u‖ := norm_add_le _ _
        _ ≤ R := by linarith
    let T : (V → ℂ) → V → ℂ := fun u => S *ᵥ Φ E (r + u)
    have hTmaps : ∀ u ∈ s, T u ∈ s := by
      intro u hu
      rw [mem_closedBall_zero_iff]
      calc ‖T u‖ ≤ σ * ‖Φ E (r + u)‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ σ * (‖E‖ * R * (1 + Λ * R)) :=
            mul_le_mul_of_nonneg_left (hΦbound E _ (hball u hu)) hσ
        _ ≤ 1 := hsmall1
    have hTlip : ∀ u ∈ s, ∀ u' ∈ s, ‖T u - T u'‖ ≤ 1 / 2 * ‖u - u'‖ := by
      intro u hu u' hu'
      have hd : T u - T u' = S *ᵥ (Φ E (r + u) - Φ E (r + u')) := by
        simp only [T, Matrix.mulVec_sub]
      rw [hd]
      calc ‖S *ᵥ (Φ E (r + u) - Φ E (r + u'))‖ ≤ σ * ‖Φ E (r + u) - Φ E (r + u')‖ :=
            Matrix.linfty_opNorm_mulVec _ _
        _ ≤ σ * (‖E‖ * (1 + 2 * Λ * R) * ‖(r + u) - (r + u')‖) :=
            mul_le_mul_of_nonneg_left (hΦlip E _ _ (hball u hu) (hball u' hu')) hσ
        _ = σ * (‖E‖ * (1 + 2 * Λ * R)) * ‖u - u'‖ := by rw [add_sub_add_left_eq_sub]; ring
        _ ≤ 1 / 2 * ‖u - u'‖ := mul_le_mul_of_nonneg_right hsmall2 (norm_nonneg _)
    -- the contraction on the complete ball
    haveI : CompleteSpace s := Metric.isClosed_closedBall.completeSpace_coe
    haveI : Nonempty s := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    let f : s → s := fun u => ⟨T u.1, hTmaps u.1 u.2⟩
    have hf : ContractingWith (1 / 2 : NNReal) f := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u u' => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have := hTlip u.1 u.2 u'.1 u'.2
      simpa using this
    set u0 : s := ContractingWith.fixedPoint f hf with hu0
    have hfix : T u0.1 = u0.1 := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hf)
    set u : V → ℂ := u0.1 with hudef
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 u0.2
    have hw : ‖r + u‖ ≤ R := hball u u0.2
    set c : ℂ := l ⬝ᵥ (E *ᵥ (r + u)) with hcdef
    have hc : ‖c‖ ≤ 1 / 2 := by
      have h1 : ‖E *ᵥ (r + u)‖ ≤ ‖E‖ * R :=
        (Matrix.linfty_opNorm_mulVec E _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      calc ‖c‖ ≤ Λ * ‖E *ᵥ (r + u)‖ := norm_dotProduct_le' _ _
        _ ≤ Λ * (‖E‖ * R) := mul_le_mul_of_nonneg_left h1 hΛ
        _ ≤ 1 / 2 := hsmall3
    have hΦeq : Φ E (r + u) = E *ᵥ (r + u) - c • (r + u) := rfl
    -- `l ⬝ u = 0`
    have hlu : l ⬝ᵥ u = 0 := by
      have h1 : l ⬝ᵥ T u = -c * (l ⬝ᵥ u) := by
        simp only [T]
        rw [Matrix.dotProduct_mulVec, hlS, hΦeq, dotProduct_sub, dotProduct_smul,
          dotProduct_add, hlr, smul_eq_mul, ← hcdef]
        ring
      rw [hfix] at h1
      have h2 : (1 + c) * (l ⬝ᵥ u) = 0 := by linear_combination h1
      have h3 : (1 + c) ≠ 0 := by
        intro h
        have : c = -1 := by linear_combination h
        rw [this, norm_neg, norm_one] at hc
        norm_num at hc
      exact (mul_eq_zero.1 h2).resolve_left h3
    -- the eigen equation
    have hfund : (1 - M + vecMulVec r l) *ᵥ u = Φ E (r + u) := by
      conv_lhs => rw [← hfix]
      simp only [T]
      rw [Matrix.mulVec_mulVec, hS2, Matrix.one_mulVec]
    have hum : u - M *ᵥ u = E *ᵥ (r + u) - c • (r + u) := by
      rw [← hΦeq, ← hfund, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        vecMulVec_mulVec', hlu, zero_smul, add_zero]
    have heig : (M + E) *ᵥ (r + u) = (1 + c) • (r + u) := by
      rw [Matrix.add_mulVec, Matrix.mulVec_add, hr]
      funext i
      have := congrFun hum i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination -this
    refine ⟨u, fun _ => ⟨hlu, ?_, heig, ?_⟩⟩
    · calc ‖u‖ = ‖T u‖ := by rw [hfix]
        _ ≤ σ * ‖Φ E (r + u)‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ σ * (‖E‖ * R * (1 + Λ * R)) := mul_le_mul_of_nonneg_left (hΦbound E _ hw) hσ
        _ = (σ * R * (1 + Λ * R)) * ‖E‖ := by ring
        _ ≤ K₁ * ‖E‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (norm_nonneg _)
    · have hur : ‖u‖ ≤ σ * R * (1 + Λ * R) * ‖E‖ := by
        calc ‖u‖ = ‖T u‖ := by rw [hfix]
          _ ≤ σ * ‖Φ E (r + u)‖ := Matrix.linfty_opNorm_mulVec _ _
          _ ≤ σ * (‖E‖ * R * (1 + Λ * R)) := mul_le_mul_of_nonneg_left (hΦbound E _ hw) hσ
          _ = σ * R * (1 + Λ * R) * ‖E‖ := by ring
      have hr' : ‖r‖ ≤ R := by linarith
      have hΦr : Φ E r = E *ᵥ r - (l ⬝ᵥ (E *ᵥ r)) • r := rfl
      calc ‖u - S *ᵥ (E *ᵥ r - (l ⬝ᵥ (E *ᵥ r)) • r)‖ = ‖T u - S *ᵥ Φ E r‖ := by rw [hfix]
        _ = ‖S *ᵥ (Φ E (r + u) - Φ E r)‖ := by simp only [T, Matrix.mulVec_sub]
        _ ≤ σ * ‖Φ E (r + u) - Φ E r‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ σ * (‖E‖ * (1 + 2 * Λ * R) * ‖(r + u) - r‖) :=
            mul_le_mul_of_nonneg_left (hΦlip E _ _ hw hr') hσ
        _ = σ * (1 + 2 * Λ * R) * ‖E‖ * ‖u‖ := by rw [add_sub_cancel_left]; ring
        _ ≤ σ * (1 + 2 * Λ * R) * ‖E‖ * (σ * R * (1 + Λ * R) * ‖E‖) :=
            mul_le_mul_of_nonneg_left hur (by positivity)
        _ = (σ * (1 + 2 * Λ * R) * (σ * R * (1 + Λ * R))) * ‖E‖ ^ 2 := by ring
        _ ≤ K₁ * ‖E‖ ^ 2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (by positivity)
  choose U hU using key
  exact ⟨U, fun E hE => hU E hE⟩

end GelfondSarnak.LocalLaws
