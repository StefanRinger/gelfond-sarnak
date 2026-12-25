import GelfondSarnak.Morphic.OAIPeriodicSums

/-!
# Splitting the graph sum into blocks: OAI Sections 17.2–17.3

For fixed parameters we split `S(X) = ∑_{1≤x≤X} ∑_{d∈D} a_d F(x) G(x + hd) g_d(x, x + hd)`:

* edges with both endpoints in `Y` inside one block `I_k = [kD₀, kD₀ + D₀)` form the bilinear
  form `⟨u|_{I_k}, M_k v|_{I_k}⟩` with `u(x) = F(x)√W(x) 1_{1≤x≤X}`, `v(y) = G(y)√W(y)`
  (`block_identity`; "Then `⟨u|I_k, M_k v|I_k⟩` is exactly the desired unnormalized sum over edges
  in `I_k` with endpoints in `Y`");
* on non-exceptional blocks (`Tr_k ≤ ρ^{2m}`) the singular-value moment gives
  `|⟨u, M_k v⟩| ≤ ρ ‖u‖ ‖v‖` (`block_bound_good`); on exceptional blocks the degree bound (17.4)
  is used;
* the discarded edges (an endpoint outside `Y`, or crossing a block boundary) are bounded by
  (17.4) (`bad_sum_le`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

theorem div_eq_iff_mem {D₀ : ℕ} (hD₀ : 0 < D₀) (y k : ℕ) :
    y / D₀ = k ↔ k * D₀ ≤ y ∧ y < k * D₀ + D₀ := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self y D₀, by have := Nat.lt_div_mul_add hD₀ (a := y); linarith⟩
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by linarith) (by rw [Nat.succ_mul]; linarith)

theorem natCast_mem_oaiBlock {D₀ : ℕ} (hD₀ : 0 < D₀) (y k : ℕ) :
    (y : ℤ) ∈ oaiBlock D₀ k ↔ y / D₀ = k := by
  rw [div_eq_iff_mem hD₀, oaiBlock, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem sum_Ico_int_eq_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    ∑ r ∈ Finset.Ico (0 : ℤ) n, f r = ∑ r ∈ Finset.range n, f r := by
  have e : Finset.Ico (0 : ℤ) n = (Finset.range n).map Nat.castEmbedding := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨z.toNat, by omega, Int.toNat_of_nonneg h0⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨by positivity, by exact_mod_cast hr⟩
  rw [e, Finset.sum_map]
  rfl

theorem sqrt_cancel_aux (a f g : ℂ) (e W₁ W₂ : ℝ) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    a * f * g * (e : ℂ) = f * (Real.sqrt W₁ : ℂ) *
      (a * ((e / Real.sqrt (W₁ * W₂) : ℝ) : ℂ) * (g * (Real.sqrt W₂ : ℂ))) := by
  have s₁ : (Real.sqrt W₁ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h₁).ne'
  have s₂ : (Real.sqrt W₂ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h₂).ne'
  rw [Real.sqrt_mul h₁.le]
  push_cast
  field_simp

variable (B : ℝ) (h : ℕ) (D : Finset ℕ) (w : ℕ → ℤ → ℝ) (a : ℕ → ℂ) (F G : ℕ → ℂ)
  (Y : Set ℤ) (D₀ X : ℕ)

/-- The test vector `u(x) = F(x) √W(x) 1_{1 ≤ x ≤ X}`. -/
def testU (x : ℤ) : ℂ :=
  if 1 ≤ x ∧ x ≤ X then F x.toNat * (Real.sqrt (oaiW B x) : ℂ) else 0

/-- The test vector `v(y) = G(y) √W(y)`. -/
def testV (y : ℤ) : ℂ := G y.toNat * (Real.sqrt (oaiW B y) : ℂ)

/-- The edge term `a_d F(x) G(x + hd) g_d(x, x + hd)`. -/
def edgeTerm (x d : ℕ) : ℂ :=
  a d * F x * G (x + h * d) * (edgeWeight B d (w d) (x : ℤ) ((x + h * d : ℕ) : ℤ) : ℂ)

/-- Both endpoints in `Y` and in the same block. -/
def goodEdge (x d : ℕ) : Prop :=
  (x : ℤ) ∈ Y ∧ ((x + h * d : ℕ) : ℤ) ∈ Y ∧ (x + h * d) / D₀ = x / D₀

open Classical in
/-- The edge identity behind `⟨u|I_k, M_k v|I_k⟩`. -/
theorem edge_identity (hD₀ : 0 < D₀) (x d : ℕ) (hX : 1 ≤ x ∧ x ≤ X) :
    (if goodEdge h Y D₀ x d then edgeTerm B h w a F G x d else 0) =
      testU B F X x * (blockCoef B h w a Y D₀ (x / D₀) x d *
        testV B G ((x : ℤ) + oaiSgn true * h * d)) := by
  have hxI : (x : ℤ) ∈ oaiBlock D₀ (x / D₀) := (natCast_mem_oaiBlock hD₀ x _).2 rfl
  have hc : (x : ℤ) + oaiSgn true * h * d = ((x + h * d : ℕ) : ℤ) := by
    simp [oaiSgn]
  have hc' : (x : ℤ) + h * d = ((x + h * d : ℕ) : ℤ) := by push_cast; ring
  rw [hc]
  have hU : testU B F X x = F x * (Real.sqrt (oaiW B x) : ℂ) := by
    simp only [testU]; rw [if_pos (by exact_mod_cast hX)]; simp
  have hV : testV B G ((x + h * d : ℕ) : ℤ) = G (x + h * d) *
      (Real.sqrt (oaiW B ((x + h * d : ℕ) : ℤ)) : ℂ) := by rw [testV, Int.toNat_natCast]
  rw [hU, hV]
  unfold blockCoef goodEdge edgeTerm edgeRho yInd
  simp only [hc']
  have hm2 := natCast_mem_oaiBlock hD₀ (x + h * d) (x / D₀)
  have hW1 := oaiW_pos B x
  have hW2 := oaiW_pos B ((x + h * d : ℕ) : ℤ)
  clear hc hc' hU hV
  generalize x + h * d = n at hm2 hW2 ⊢
  by_cases h1 : (x : ℤ) ∈ Y
  · by_cases h2 : (n : ℤ) ∈ Y
    · by_cases h3 : n / D₀ = x / D₀
      · simp only [h1, h2, h3, hxI, hm2, and_self, if_true, Set.indicator_of_mem, mul_one]
        rw [one_mul]
        exact sqrt_cancel_aux _ _ _ _ _ _ hW1 hW2
      · simp [h3, hm2]
    · simp [h2]
  · simp [h1]

theorem testU_zero (x : ℕ) (hx : ¬ (1 ≤ x ∧ x ≤ X)) : testU B F X x = 0 := by
  unfold testU
  rw [if_neg]
  exact fun h' => hx ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩

open Classical in
/-- Block decomposition of the good edges: the sum over good edges is
`∑_k ⟨u|_{I_k}, M_k v|_{I_k}⟩` (OAI Section 17, "Then `⟨u|I_k, M_k v|I_k⟩` is exactly the
desired unnormalized sum over edges in `I_k` with endpoints in `Y`"). -/
theorem good_sum_eq (hD₀ : 0 < D₀) :
    ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D,
        (if goodEdge h Y D₀ x d then edgeTerm B h w a F G x d else 0) =
      ∑ k ∈ Finset.range (X / D₀ + 1), ∑ x ∈ oaiBlock D₀ k,
        testU B F X x * stepOp D h true (blockCoef B h w a Y D₀ k) (testV B G) x := by
  set φ : ℕ → ℂ := fun n => testU B F X n *
    stepOp D h true (blockCoef B h w a Y D₀ (n / D₀)) (testV B G) n with hφ
  have e1 : ∀ k ∈ Finset.range (X / D₀ + 1), ∑ x ∈ oaiBlock D₀ k,
      testU B F X x * stepOp D h true (blockCoef B h w a Y D₀ k) (testV B G) x =
      ∑ r ∈ Finset.range D₀, φ (k * D₀ + r) := by
    intro k _
    rw [sum_oaiBlock, sum_Ico_int_eq_range]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hk : (k * D₀ + r) / D₀ = k := by
      rw [Nat.mul_comm, Nat.mul_add_div hD₀, Nat.div_eq_of_lt (Finset.mem_range.1 hr), add_zero]
    simp only [hφ, hk]
    push_cast
    rfl
  rw [Finset.sum_congr rfl e1, ← sum_range_mul_blocks]
  have hsub : Finset.Icc 1 X ⊆ Finset.range ((X / D₀ + 1) * D₀) := by
    intro x hx
    simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
    have := Nat.lt_div_mul_add hD₀ (a := X)
    nlinarith
  rw [← Finset.sum_subset hsub (fun x _ hx => by
    simp only [hφ]
    rw [testU_zero B F X x (by simpa [Finset.mem_Icc] using hx), zero_mul])]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hX : 1 ≤ x ∧ x ≤ X := Finset.mem_Icc.1 hx
  simp only [hφ, stepOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact edge_identity B h w a F G Y D₀ X hD₀ x d hX

theorem norm_testU_sq_le (hF : ∀ x, ‖F x‖ ≤ 1) (x : ℤ) : ‖testU B F X x‖ ^ 2 ≤ oaiW B x := by
  unfold testU
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (oaiW_pos B x).le]
    exact mul_le_of_le_one_left (oaiW_pos B x).le (pow_le_one₀ (norm_nonneg _) (hF x.toNat))
  · simp [(oaiW_pos B x).le]

theorem norm_testV_sq_le (hG : ∀ x, ‖G x‖ ≤ 1) (x : ℤ) : ‖testV B G x‖ ^ 2 ≤ oaiW B x := by
  unfold testV
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (oaiW_pos B x).le]
  exact mul_le_of_le_one_left (oaiW_pos B x).le (pow_le_one₀ (norm_nonneg _) (hG x.toNat))

theorem norm_testU_le (hF : ∀ x, ‖F x‖ ≤ 1) (x : ℤ) :
    ‖testU B F X x‖ ≤ Real.sqrt (oaiW B x) :=
  Real.le_sqrt_of_sq_le (norm_testU_sq_le B F X hF x)

theorem norm_testV_le (hG : ∀ x, ‖G x‖ ≤ 1) (x : ℤ) :
    ‖testV B G x‖ ≤ Real.sqrt (oaiW B x) :=
  Real.le_sqrt_of_sq_le (norm_testV_sq_le B G hG x)

/-- Non-exceptional blocks: if `Tr_k ≤ ρ^{2m}` then `|⟨u, M_k v⟩_{I_k}| ≤ ρ ∑_{x∈I_k} W(x)`
(OAI Section 17, "If `I_k` is nonexceptional, `‖M_k‖ ≤ Tr(M_k^*M_k)^m)^{1/(2m)} ≤ ρ`"). -/
theorem block_bound_good (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1) (k m : ℕ) (hm : 1 ≤ m)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hTr : blockTrace B D h w a Y D₀ k m ≤ (ρ ^ 2) ^ m) :
    ‖∑ x ∈ oaiBlock D₀ k,
        testU B F X x * stepOp D h true (blockCoef B h w a Y D₀ k) (testV B G) x‖ ≤
      ρ * ∑ x ∈ oaiBlock D₀ k, oaiW B x := by
  set I := oaiBlock D₀ k
  set μ := blockCoef B h w a Y D₀ k
  set S := ∑ x ∈ I, oaiW B x
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => (oaiW_pos B x).le
  have e : ∑ x ∈ I, testU B F X x * stepOp D h true μ (testV B G) x =
      blockIp I (fun x => conj (testU B F X x)) (stepOp D h true μ (testV B G)) := by
    simp only [blockIp, Complex.conj_conj]
  rw [e]
  refine (norm_blockIp_le _ _ _).trans ?_
  have hU : blockNrm2 I (fun x => conj (testU B F X x)) ≤ S := by
    simp only [blockNrm2, Complex.norm_conj]
    exact Finset.sum_le_sum fun x _ => norm_testU_sq_le B F X hF x
  have hV : blockNrm2 I (testV B G) ≤ S :=
    Finset.sum_le_sum fun x _ => norm_testV_sq_le B G hG x
  have hM : blockNrm2 I (stepOp D h true μ (testV B G)) ≤ ρ ^ 2 * S := by
    have h1 := nrm2_fwd_pow_le (D := D) (h := h) (blockCoef_supported B h w a Y D₀ k) m hm
      (testV B G)
    have h2 : blockNrm2 I (testV B G) ^ m * (∑ x ∈ I, altWord D h μ (2 * m) (ptMass x) x).re ≤
        (ρ ^ 2 * S) ^ m := by
      rw [mul_pow, mul_comm ((ρ ^ 2) ^ m)]
      have hn : 0 ≤ blockNrm2 I (testV B G) ^ m := pow_nonneg (blockNrm2_nonneg _ _) m
      calc blockNrm2 I (testV B G) ^ m * (∑ x ∈ I, altWord D h μ (2 * m) (ptMass x) x).re
          ≤ blockNrm2 I (testV B G) ^ m * (ρ ^ 2) ^ m := mul_le_mul_of_nonneg_left hTr hn
        _ ≤ S ^ m * (ρ ^ 2) ^ m := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (blockNrm2_nonneg _ _) hV m) (by positivity)
    exact (pow_le_pow_iff_left₀ (blockNrm2_nonneg _ _) (by positivity)
      (by omega : m ≠ 0)).1 (h1.trans h2)
  calc Real.sqrt (blockNrm2 I fun x => conj (testU B F X x)) *
        Real.sqrt (blockNrm2 I (stepOp D h true μ (testV B G)))
      ≤ Real.sqrt S * Real.sqrt (ρ ^ 2 * S) :=
        mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = ρ * S := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ]
        rw [show Real.sqrt S * (ρ * Real.sqrt S) = ρ * (Real.sqrt S * Real.sqrt S) by ring,
          Real.mul_self_sqrt hS]

theorem gammaW_nonneg (d : ℕ) (x : ℤ) : 0 ≤ gammaW B d x := by
  unfold gammaW
  refine mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) ?_)
    (Finset.prod_nonneg fun p _ => abs_nonneg _)
  split_ifs <;> norm_num

theorem norm_blockCoef_term_le (ha : ∀ d, ‖a d‖ ≤ 1) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hG : ∀ x, ‖G x‖ ≤ 1) (hw : ∀ d ∈ D, ∀ x, 0 ≤ w d x ∧ w d x ≤ 1) (k : ℕ) (x : ℤ)
    (d : ℕ) (hd : d ∈ D) :
    ‖testU B F X x‖ * ‖blockCoef B h w a Y D₀ k x d‖ * ‖testV B G (x + oaiSgn true * h * d)‖ ≤
      gammaW B d x := by
  have hg := gammaW_nonneg B d x
  unfold blockCoef
  split_ifs with hc
  swap
  · simp [hg]
  set y := x + oaiSgn true * (h : ℤ) * d
  have hy : x + h * d = y := by simp [y, oaiSgn]
  rw [hy]
  have hWx := oaiW_pos B x
  have hWy := oaiW_pos B y
  have hρ : ‖a d * (edgeRho B w Y d x y : ℂ)‖ ≤
      |edgeWeight B d (w d) x y| / (Real.sqrt (oaiW B x) * Real.sqrt (oaiW B y)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, edgeRho, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hWx.le]
    have h1 : |yInd Y x| ≤ 1 := by rw [abs_of_nonneg (yInd_nonneg _ _)]; exact yInd_le_one _ _
    have h2 : |yInd Y y| ≤ 1 := by rw [abs_of_nonneg (yInd_nonneg _ _)]; exact yInd_le_one _ _
    have hq : 0 ≤ |edgeWeight B d (w d) x y| / (Real.sqrt (oaiW B x) * Real.sqrt (oaiW B y)) :=
      div_nonneg (abs_nonneg _) (by positivity)
    have hyy : |yInd Y x| * |yInd Y y| ≤ 1 := by
      calc |yInd Y x| * |yInd Y y| ≤ 1 * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖a d‖ * (|yInd Y x| * |yInd Y y| * |edgeWeight B d (w d) x y| /
          (Real.sqrt (oaiW B x) * Real.sqrt (oaiW B y)))
        ≤ 1 * (1 * |edgeWeight B d (w d) x y| /
          (Real.sqrt (oaiW B x) * Real.sqrt (oaiW B y))) := by
          refine mul_le_mul (ha d) ?_ (by positivity) zero_le_one
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hyy (abs_nonneg _)
      _ = _ := by ring
  have hsx := Real.sqrt_pos.2 hWx
  have hsy := Real.sqrt_pos.2 hWy
  calc ‖testU B F X x‖ * ‖a d * (edgeRho B w Y d x y : ℂ)‖ * ‖testV B G y‖
      ≤ Real.sqrt (oaiW B x) * (|edgeWeight B d (w d) x y| /
          (Real.sqrt (oaiW B x) * Real.sqrt (oaiW B y))) * Real.sqrt (oaiW B y) := by
        refine mul_le_mul (mul_le_mul (norm_testU_le B F X hF x) hρ (norm_nonneg _)
          (Real.sqrt_nonneg _)) (norm_testV_le B G hG y) (norm_nonneg _) ?_
        exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (abs_nonneg _) (by positivity))
    _ = |edgeWeight B d (w d) x y| := by field_simp
    _ ≤ gammaW B d x := abs_edgeWeight_le_gammaW B d (hw d hd) x y

/-- Exceptional blocks, by the degree bound (17.4): `|⟨u, M_k v⟩_{I_k}| ≤ ∑_{x∈I_k} ∑_d γ_d(x)`. -/
theorem block_bound_all (ha : ∀ d, ‖a d‖ ≤ 1) (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hw : ∀ d ∈ D, ∀ x, 0 ≤ w d x ∧ w d x ≤ 1) (k : ℕ) :
    ‖∑ x ∈ oaiBlock D₀ k,
        testU B F X x * stepOp D h true (blockCoef B h w a Y D₀ k) (testV B G) x‖ ≤
      ∑ x ∈ oaiBlock D₀ k, ∑ d ∈ D, gammaW B d x := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [stepOp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [← mul_assoc, norm_mul, norm_mul]
  exact norm_blockCoef_term_le B h D w a F G Y D₀ X ha hF hG hw k x d hd

/-- The complement indicator `1_{Y^c}`. -/
def ycInd (x : ℤ) : ℝ := Yᶜ.indicator (fun _ => (1 : ℝ)) x

theorem ycInd_nonneg (x : ℤ) : 0 ≤ ycInd Y x := by
  unfold ycInd; by_cases hx : x ∈ Yᶜ <;> simp [hx]

/-- The boundary positions `r` with `r + L ≥ D₀`. -/
def bdInd (L r : ℕ) : ℝ := if D₀ ≤ r + L then 1 else 0

theorem bdInd_nonneg (L r : ℕ) : 0 ≤ bdInd D₀ L r := by
  unfold bdInd; split_ifs <;> norm_num

theorem div_eq_of_mod_add_lt (x c : ℕ) (hc : x % D₀ + c < D₀) : (x + c) / D₀ = x / D₀ := by
  have hD : 0 < D₀ := by omega
  conv_lhs => rw [← Nat.mod_add_div x D₀]
  rw [show x % D₀ + D₀ * (x / D₀) + c = (x % D₀ + c) + D₀ * (x / D₀) by ring,
    Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hc, zero_add]

theorem norm_edgeTerm_le (ha : ∀ d, ‖a d‖ ≤ 1) (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hw : ∀ d ∈ D, ∀ x, 0 ≤ w d x ∧ w d x ≤ 1) (x d : ℕ) (hd : d ∈ D) :
    ‖edgeTerm B h w a F G x d‖ ≤ gammaW B d x := by
  unfold edgeTerm
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖a d‖ * ‖F x‖ * ‖G (x + h * d)‖ ≤ 1 := by
    calc ‖a d‖ * ‖F x‖ * ‖G (x + h * d)‖ ≤ 1 * 1 * 1 := by
          gcongr
          · exact ha d
          · exact hF x
          · exact hG _
      _ = 1 := by norm_num
  calc ‖a d‖ * ‖F x‖ * ‖G (x + h * d)‖ * |edgeWeight B d (w d) x ((x + h * d : ℕ) : ℤ)|
      ≤ 1 * |edgeWeight B d (w d) x ((x + h * d : ℕ) : ℤ)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ gammaW B d x := by rw [one_mul]; exact abs_edgeWeight_le_gammaW B d (hw d hd) _ _

open Classical in
/-- The discarded edges (OAI Section 17, "the edges with an endpoint outside `Y` and the edges
crossing block boundaries"), bounded by the degree bound (17.4). -/
theorem bad_sum_le {τ C₀ H : ℝ} (hD : IsAdmissibleFamily B τ C₀ H D) (hB : 1 ≤ B)
    (ha : ∀ d, ‖a d‖ ≤ 1) (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hw : ∀ d ∈ D, ∀ x, 0 ≤ w d x ∧ w d x ≤ 1) (L : ℕ) (hL : ∀ d ∈ D, h * d ≤ L) :
    ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D,
        ‖if goodEdge h Y D₀ x d then 0 else edgeTerm B h w a F G x d‖ ≤
      Real.exp (oaiTheta * centerMass B) *
        (∑ x ∈ Finset.range (X + 1), oaiW B x * ycInd Y x +
          ∑ y ∈ Finset.range (X + L + 1), oaiW B y * ycInd Y y +
          ∑ x ∈ Finset.range (X + 1), oaiW B x * bdInd D₀ L (x % D₀)) := by
  set E₀ := Real.exp (oaiTheta * centerMass B)
  have hE₀ : 0 ≤ E₀ := (Real.exp_pos _).le
  have hdeg : ∀ y : ℤ, ∑ d ∈ D, gammaW B d y ≤ oaiW B y * E₀ := fun y => sum_gammaW_le hD hB y
  -- termwise
  have hterm : ∀ x ∈ Finset.Icc 1 X, ∀ d ∈ D,
      ‖if goodEdge h Y D₀ x d then 0 else edgeTerm B h w a F G x d‖ ≤
        ycInd Y x * gammaW B d x + ycInd Y ((x + h * d : ℕ) : ℤ) * gammaW B d ((x + h * d : ℕ) : ℤ)
          + bdInd D₀ L (x % D₀) * gammaW B d x := by
    intro x _ d hd
    have hg := gammaW_nonneg B d (x : ℤ)
    have hcong : gammaW B d x = gammaW B d ((x + h * d : ℕ) : ℤ) :=
      gammaW_congr B d ⟨h, by push_cast; ring⟩
    have h0 := ycInd_nonneg Y (x : ℤ)
    have h0' := ycInd_nonneg Y ((x + h * d : ℕ) : ℤ)
    have h0'' := bdInd_nonneg D₀ L (x % D₀)
    split_ifs with hgood
    · rw [norm_zero]; rw [← hcong]; positivity
    · refine (norm_edgeTerm_le B h D w a F G ha hF hG hw x d hd).trans ?_
      rw [← hcong]
      unfold goodEdge at hgood
      by_cases h1 : (x : ℤ) ∈ Y
      · by_cases h2 : ((x + h * d : ℕ) : ℤ) ∈ Y
        · have h3 : ¬ (x + h * d) / D₀ = x / D₀ := fun h3 => hgood ⟨h1, h2, h3⟩
          have hb : bdInd D₀ L (x % D₀) = 1 := by
            unfold bdInd
            rw [if_pos]
            by_contra hlt
            exact h3 (div_eq_of_mod_add_lt D₀ x _ (by have := hL d hd; omega))
          rw [hb]; nlinarith
        · have hy : ycInd Y ((x + h * d : ℕ) : ℤ) = 1 := by
            unfold ycInd; rw [Set.indicator_of_mem (by exact h2)]
          rw [hy]; nlinarith
      · have hy : ycInd Y (x : ℤ) = 1 := by
          unfold ycInd; rw [Set.indicator_of_mem (by exact h1)]
        rw [hy]; nlinarith
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (hterm x hx)).trans ?_
  simp only [Finset.sum_add_distrib]
  have hsub : Finset.Icc 1 X ⊆ Finset.range (X + 1) := by
    intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
  -- first sum
  have s1 : ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D, ycInd Y x * gammaW B d x ≤
      E₀ * ∑ x ∈ Finset.range (X + 1), oaiW B x * ycInd Y x := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => Finset.sum_nonneg
      fun d _ => mul_nonneg (ycInd_nonneg Y _) (gammaW_nonneg B d _)).trans
      (Finset.sum_le_sum fun x _ => ?_)
    rw [← Finset.mul_sum]
    calc ycInd Y x * ∑ d ∈ D, gammaW B d x ≤ ycInd Y x * (oaiW B x * E₀) :=
          mul_le_mul_of_nonneg_left (hdeg x) (ycInd_nonneg Y _)
      _ = E₀ * (oaiW B x * ycInd Y x) := by ring
  -- third sum
  have s3 : ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D, bdInd D₀ L (x % D₀) * gammaW B d x ≤
      E₀ * ∑ x ∈ Finset.range (X + 1), oaiW B x * bdInd D₀ L (x % D₀) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => Finset.sum_nonneg
      fun d _ => mul_nonneg (bdInd_nonneg D₀ L _) (gammaW_nonneg B d _)).trans
      (Finset.sum_le_sum fun x _ => ?_)
    rw [← Finset.mul_sum]
    calc bdInd D₀ L (x % D₀) * ∑ d ∈ D, gammaW B d x ≤ bdInd D₀ L (x % D₀) * (oaiW B x * E₀) :=
          mul_le_mul_of_nonneg_left (hdeg x) (bdInd_nonneg D₀ L _)
      _ = E₀ * (oaiW B x * bdInd D₀ L (x % D₀)) := by ring
  -- second sum: shift `y = x + hd`
  have s2 : ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D,
      ycInd Y ((x + h * d : ℕ) : ℤ) * gammaW B d ((x + h * d : ℕ) : ℤ) ≤
      E₀ * ∑ y ∈ Finset.range (X + L + 1), oaiW B y * ycInd Y y := by
    rw [Finset.sum_comm]
    have hshift : ∀ d ∈ D, ∑ x ∈ Finset.Icc 1 X,
        ycInd Y ((x + h * d : ℕ) : ℤ) * gammaW B d ((x + h * d : ℕ) : ℤ) ≤
        ∑ y ∈ Finset.range (X + L + 1), ycInd Y y * gammaW B d y := by
      intro d hd
      have e := Finset.sum_map (Finset.Icc 1 X) (addRightEmbedding (h * d))
        (fun y : ℕ => ycInd Y y * gammaW B d y)
      simp only [addRightEmbedding_apply] at e
      rw [← e]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ =>
        mul_nonneg (ycInd_nonneg Y _) (gammaW_nonneg B d _)
      intro y hy
      simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hL d hd
      simp only [Finset.mem_range]; omega
    refine (Finset.sum_le_sum hshift).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.mul_sum]
    calc ycInd Y y * ∑ d ∈ D, gammaW B d y ≤ ycInd Y y * (oaiW B y * E₀) :=
          mul_le_mul_of_nonneg_left (hdeg y) (ycInd_nonneg Y _)
      _ = E₀ * (oaiW B y * ycInd Y y) := by ring
  rw [mul_add, mul_add]
  linarith

/-- The exceptional-block indicator `1[Tr_k > ρ^{2m}]`. -/
def excInd (m : ℕ) (ρ : ℝ) (k : ℕ) : ℝ :=
  if (ρ ^ 2) ^ m < blockTrace B D h w a Y D₀ k m then 1 else 0

theorem excInd_nonneg (m : ℕ) (ρ : ℝ) (k : ℕ) : 0 ≤ excInd B h D w a Y D₀ m ρ k := by
  unfold excInd; split_ifs <;> norm_num

theorem excInd_mul_self (m : ℕ) (ρ : ℝ) (k : ℕ) :
    excInd B h D w a Y D₀ m ρ k * excInd B h D w a Y D₀ m ρ k = excInd B h D w a Y D₀ m ρ k := by
  unfold excInd; split_ifs <;> norm_num

theorem sum_block_eq_range (hD₀ : 0 < D₀) (K : ℕ) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.range K, c k * ∑ x ∈ oaiBlock D₀ k, oaiW B x =
      ∑ x ∈ Finset.range (K * D₀), c (x / D₀) * oaiW B x := by
  rw [sum_range_mul_blocks]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_oaiBlock, sum_Ico_int_eq_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hk : (k * D₀ + r) / D₀ = k := by
    rw [Nat.mul_comm, Nat.mul_add_div hD₀, Nat.div_eq_of_lt (Finset.mem_range.1 hr), add_zero]
  rw [hk]; push_cast; rfl

/-- The total bound behind (17.5): `|S(X)| ≤ ρ ∑ W + e^{θ v_Z} (∑ W 1_{exc} + ∑ W 1_{Y^c} +
∑ W 1_{Y^c} + ∑ W 1_{bd})`, every sum over an initial segment of length `X + O(D₀ + L)`. -/
theorem graph_sum_le (hD₀ : 0 < D₀) {τ C₀ H : ℝ} (hD : IsAdmissibleFamily B τ C₀ H D)
    (hB : 1 ≤ B) (ha : ∀ d, ‖a d‖ ≤ 1) (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hw : ∀ d ∈ D, ∀ x, 0 ≤ w d x ∧ w d x ≤ 1) (L : ℕ) (hL : ∀ d ∈ D, h * d ≤ L) (m : ℕ)
    (hm : 1 ≤ m) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D, edgeTerm B h w a F G x d‖ ≤
      ρ * ∑ x ∈ Finset.range (X + D₀), oaiW B x +
        Real.exp (oaiTheta * centerMass B) *
          (∑ x ∈ Finset.range (X + D₀), oaiW B x * excInd B h D w a Y D₀ m ρ (x / D₀) +
            (∑ x ∈ Finset.range (X + 1), oaiW B x * ycInd Y x +
              ∑ y ∈ Finset.range (X + L + 1), oaiW B y * ycInd Y y +
              ∑ x ∈ Finset.range (X + 1), oaiW B x * bdInd D₀ L (x % D₀))) := by
  classical
  set E₀ := Real.exp (oaiTheta * centerMass B)
  have hE₀ : 0 ≤ E₀ := (Real.exp_pos _).le
  have hsplit : ∀ x ∈ Finset.Icc 1 X, ∀ d ∈ D, edgeTerm B h w a F G x d =
      (if goodEdge h Y D₀ x d then edgeTerm B h w a F G x d else 0) +
        (if goodEdge h Y D₀ x d then 0 else edgeTerm B h w a F G x d) := by
    intro x _ d _; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl (hsplit x hx)]
  simp only [Finset.sum_add_distrib]
  refine (norm_add_le _ _).trans ?_
  have hbad := bad_sum_le B h D w a F G Y D₀ X hD hB ha hF hG hw L hL
  have hbad' : ‖∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D,
      (if goodEdge h Y D₀ x d then 0 else edgeTerm B h w a F G x d)‖ ≤ _ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => norm_sum_le _ _).trans hbad)
  have hgood : ‖∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D,
      (if goodEdge h Y D₀ x d then edgeTerm B h w a F G x d else 0)‖ ≤
      ρ * ∑ x ∈ Finset.range (X + D₀), oaiW B x +
        E₀ * ∑ x ∈ Finset.range (X + D₀), oaiW B x * excInd B h D w a Y D₀ m ρ (x / D₀) := by
    rw [good_sum_eq B h D w a F G Y D₀ X hD₀]
    refine (norm_sum_le _ _).trans ?_
    have hk : ∀ k ∈ Finset.range (X / D₀ + 1), ‖∑ x ∈ oaiBlock D₀ k,
        testU B F X x * stepOp D h true (blockCoef B h w a Y D₀ k) (testV B G) x‖ ≤
        (ρ + E₀ * excInd B h D w a Y D₀ m ρ k) * ∑ x ∈ oaiBlock D₀ k, oaiW B x := by
      intro k _
      have hS : 0 ≤ ∑ x ∈ oaiBlock D₀ k, oaiW B x :=
        Finset.sum_nonneg fun x _ => (oaiW_pos B x).le
      by_cases hex : (ρ ^ 2) ^ m < blockTrace B D h w a Y D₀ k m
      · have he : excInd B h D w a Y D₀ m ρ k = 1 := by unfold excInd; rw [if_pos hex]
        rw [he, mul_one]
        refine (block_bound_all B h D w a F G Y D₀ X ha hF hG hw k).trans ?_
        calc ∑ x ∈ oaiBlock D₀ k, ∑ d ∈ D, gammaW B d x
            ≤ ∑ x ∈ oaiBlock D₀ k, oaiW B x * E₀ :=
              Finset.sum_le_sum fun x _ => sum_gammaW_le hD hB x
          _ = E₀ * ∑ x ∈ oaiBlock D₀ k, oaiW B x := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ (ρ + E₀) * ∑ x ∈ oaiBlock D₀ k, oaiW B x := by nlinarith
      · have he : excInd B h D w a Y D₀ m ρ k = 0 := by unfold excInd; rw [if_neg hex]
        rw [he, mul_zero, add_zero]
        exact block_bound_good B h D w a F G Y D₀ X hF hG k m hm ρ hρ (not_lt.1 hex)
    refine (Finset.sum_le_sum hk).trans ?_
    rw [sum_block_eq_range B D₀ hD₀]
    have hsub : Finset.range ((X / D₀ + 1) * D₀) ⊆ Finset.range (X + D₀) := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      have := Nat.div_mul_le_self X D₀
      nlinarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
      mul_nonneg (add_nonneg hρ (mul_nonneg hE₀ (excInd_nonneg _ _ _ _ _ _ _ _ _ _)))
        (oaiW_pos B x).le).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  calc _ ≤ (ρ * ∑ x ∈ Finset.range (X + D₀), oaiW B x +
        E₀ * ∑ x ∈ Finset.range (X + D₀), oaiW B x * excInd B h D w a Y D₀ m ρ (x / D₀)) +
        E₀ * (∑ x ∈ Finset.range (X + 1), oaiW B x * ycInd Y x +
          ∑ y ∈ Finset.range (X + L + 1), oaiW B y * ycInd Y y +
          ∑ x ∈ Finset.range (X + 1), oaiW B x * bdInd D₀ L (x % D₀)) := add_le_add hgood hbad'
    _ = _ := by ring

end

end GelfondSarnak.Morphic
