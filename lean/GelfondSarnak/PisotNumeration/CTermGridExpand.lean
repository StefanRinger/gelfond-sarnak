import GelfondSarnak.PisotNumeration.CTermHaarGrid

/-!
# Grid Fejér smoothing of piecewise constant functions

Paper, Lemma `c:table-modes` (proof): "replace `f` by its grid Fejér mean `F_K * f`; the
two agree up to `O(m/(Kρ²))` off the `ρ`-neighbourhood of the hyperplanes, the neighbourhood
is visited `O(H^Cρ)`-rarely by the nonnegative grid majorant, and `F_K * f` is a trigonometric
polynomial of degree `K` with coefficients bounded by one whose constant term is the grid
average".

The per-class estimate `cterm_class_core`: for any finite index set `I`, weights `|w| ≤ w'`,
points `y(n)` of the cube, and a bound `M` for all nonzero modes of degree `≤ K` against `w`
and `w'`,
`|∑_I w f(y) − ∫f ∑_I w| ≤ (2τ + 4δ + ε_H)∑_I w' + 5(K + 1)^{2m}M`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Paper: c:table-modes (proof). A grid sum of translated product Fejér kernels is a
trigonometric polynomial of degree `K`; its coefficients are bounded by the coefficient bound
and its constant term is the grid average. -/
theorem cterm_grid_expand (K G : ℕ) (hG : 0 < G) (φ : (ι → Fin G) → ℂ) (B : ℝ)
    (hφ : ∀ c, ‖φ c‖ ≤ B) :
    ∃ A : (ι → Fin (K + 1) × Fin (K + 1)) → ℂ, (∀ j, ‖A j‖ ≤ B) ∧
      (∑ j ∈ univ.filter (fun j => freqF j = 0), A j) =
        ((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c, φ c ∧
      ∀ y, ((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c, φ c * (fejerD K (y - gridPt G c) : ℂ) =
        ∑ j, A j * ePhase (dotR (freqF j) y) := by
  classical
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  have hB0 : 0 ≤ B := by
    have c0 : ι → Fin G := fun _ => ⟨0, hG⟩
    exact (norm_nonneg _).trans (hφ c0)
  set A : (ι → Fin (K + 1) × Fin (K + 1)) → ℂ := fun j =>
    ((G : ℂ) ^ Fintype.card ι)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card ι *
      ∑ c, φ c * ePhase (-dotR (freqF j) (gridPt G c)) with hA
  have hK : ‖(K : ℂ) + 1‖ = K + 1 := by
    rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  refine ⟨A, fun j => ?_, ?_, fun y => ?_⟩
  · rw [hA, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_pow, norm_inv, hK]
    have h1 : ‖∑ c, φ c * ePhase (-dotR (freqF j) (gridPt G c))‖ ≤ B * (G : ℝ) ^ Fintype.card ι := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _c : ι → Fin G, B := sum_le_sum fun c _ => by
            rw [norm_mul, norm_ePhase, mul_one]; exact hφ c
        _ = B * (G : ℝ) ^ Fintype.card ι := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
    have h2 : ((K : ℝ) + 1)⁻¹ ^ Fintype.card ι ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      rw [inv_le_one₀ (by positivity)]; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
    calc ((G : ℝ) ^ Fintype.card ι)⁻¹ * ((K : ℝ) + 1)⁻¹ ^ Fintype.card ι *
          ‖∑ c, φ c * ePhase (-dotR (freqF j) (gridPt G c))‖
        ≤ ((G : ℝ) ^ Fintype.card ι)⁻¹ * 1 * (B * (G : ℝ) ^ Fintype.card ι) := by gcongr
      _ = B := by field_simp
  · rw [sum_filter]
    have e : ∀ j : ι → Fin (K + 1) × Fin (K + 1), (if freqF j = 0 then A j else 0) =
        ((G : ℂ) ^ Fintype.card ι)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card ι * (∑ c, φ c) *
          (if freqF j = 0 then 1 else 0) := by
      intro j
      split_ifs with h
      · rw [hA]; simp only [h, dotR_zero_left, neg_zero, ePhase_zero, mul_one]
      · rw [mul_zero]
    simp_rw [e]
    rw [← Finset.mul_sum, card_freqF_zero]
    have hK0 : ((K : ℂ) + 1) ≠ 0 := by
      rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring]; exact_mod_cast K.succ_ne_zero
    have h1 : ((K : ℂ) + 1)⁻¹ ^ Fintype.card ι * ((K : ℂ) + 1) ^ Fintype.card ι = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hK0, one_pow]
    calc ((G : ℂ) ^ Fintype.card ι)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card ι * (∑ c, φ c) *
          ((K : ℂ) + 1) ^ Fintype.card ι =
        (((K : ℂ) + 1)⁻¹ ^ Fintype.card ι * ((K : ℂ) + 1) ^ Fintype.card ι) *
          (((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c, φ c) := by ring
      _ = _ := by rw [h1, one_mul]
  · simp_rw [fejerD_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : dotR (freqF j) (y - gridPt G c) = -dotR (freqF j) (gridPt G c) + dotR (freqF j) y := by
      rw [dotR_sub]; ring
    rw [e, ePhase_add]
    ring

open Classical in
/-- The nonnegative grid majorant of a set: at least `1 − τ` on the set. -/
theorem cterm_majorant_ge {K G : ℕ} (hKG : K < G) {ρ : ℝ} (hρ : 0 < ρ) (E : Set (ι → ℝ))
    {y : ι → ℝ} (hy : y ∈ E) :
    1 - (Fintype.card ι : ℝ) / (4 * (K + 1) * ρ ^ 2) ≤
      ((G : ℝ) ^ Fintype.card ι)⁻¹ * ∑ c ∈ (univ : Finset (ι → Fin G)).filter
        (fun c => ∃ e ∈ E, Near ρ e (gridPt G c)), fejerD K (y - gridPt G c) := by
  have hG : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  set S := (univ : Finset (ι → Fin G)).filter (fun c => ∃ e ∈ E, Near ρ e (gridPt G c))
  have hsum := fejerD_grid_sum hKG y
  have hfar := fejerD_far_sum hKG hρ y
  have hsplit : ∑ c : ι → Fin G, fejerD K (y - gridPt G c) ≤
      ∑ c ∈ S, fejerD K (y - gridPt G c) +
        ∑ c : ι → Fin G, (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun c => Near ρ y (gridPt G c))]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => fejerD_nonneg _ _
      intro c hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, (Finset.mem_filter.1 hc).2⟩
    · rw [← Finset.sum_filter_add_sum_filter_not univ (fun c => Near ρ y (gridPt G c))
        (fun c => if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c))]
      have h0 : ∑ c ∈ univ.filter (fun c => Near ρ y (gridPt G c)),
          (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) = 0 :=
        Finset.sum_eq_zero fun c hc => by simp [(Finset.mem_filter.1 hc).2]
      rw [h0, zero_add]
      exact le_of_eq (Finset.sum_congr rfl fun c hc => by
        simp [(Finset.mem_filter.1 hc).2])
  rw [hsum] at hsplit
  rw [le_inv_mul_iff₀ (by positivity)]
  have : (G : ℝ) ^ Fintype.card ι * ((Fintype.card ι : ℝ) / (4 * (K + 1) * ρ ^ 2)) =
      (Fintype.card ι : ℝ) * (G : ℝ) ^ Fintype.card ι / (4 * (K + 1) * ρ ^ 2) := by ring
  nlinarith

/-- A weighted sum of a trigonometric polynomial with coefficients bounded by one: the constant
modes give the constant term times the total weight, the others are bounded by `M` each. -/
theorem cterm_trig_sum {K : ℕ} (c : (ι → Fin (K + 1) × Fin (K + 1)) → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1)
    (I : Finset ℕ) (v : ℕ → ℝ) (y : ℕ → ι → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j : ι → Fin (K + 1) × Fin (K + 1), freqF j ≠ 0 →
      ‖∑ n ∈ I, (v n : ℂ) * ePhase (dotR (freqF j) (y n))‖ ≤ M) :
    ‖∑ n ∈ I, (v n : ℂ) * ∑ j, c j * ePhase (dotR (freqF j) (y n)) -
        (∑ j ∈ univ.filter (fun j => freqF j = 0), c j) * ∑ n ∈ I, (v n : ℂ)‖ ≤
      (Fintype.card (ι → Fin (K + 1) × Fin (K + 1)) : ℝ) * M := by
  classical
  have hswap : ∑ n ∈ I, (v n : ℂ) * ∑ j, c j * ePhase (dotR (freqF j) (y n)) =
      ∑ j, c j * ∑ n ∈ I, (v n : ℂ) * ePhase (dotR (freqF j) (y n)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => by ring
  have h0 : (∑ j ∈ univ.filter (fun j => freqF j = 0), c j) * ∑ n ∈ I, (v n : ℂ) =
      ∑ j ∈ univ.filter (fun j => freqF j = 0),
        c j * ∑ n ∈ I, (v n : ℂ) * ePhase (dotR (freqF j) (y n)) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.1 hj).2]
    simp [dotR_zero_left, ePhase_zero]
  rw [hswap, h0, ← Finset.sum_filter_add_sum_filter_not univ (fun j => freqF j = 0), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j ∈ univ.filter (fun j : ι → Fin (K + 1) × Fin (K + 1) => ¬ freqF j = 0), M := by
        refine sum_le_sum fun j hj => ?_
        rw [norm_mul]
        calc ‖c j‖ * _ ≤ 1 * M := mul_le_mul (hc j) (hM j (mem_filter.1 hj).2)
              (norm_nonneg _) zero_le_one
          _ = M := one_mul M
    _ ≤ ∑ _j : ι → Fin (K + 1) × Fin (K + 1), M :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hM0
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

open Classical in
/-- Paper: c:table-modes (proof). The smoothing estimate on one class. -/
theorem cterm_class_core {K G : ℕ} (hKG : K < G) {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2)
    (hτ : (Fintype.card ι : ℝ) / (4 * (K + 1) * ρ ^ 2) ≤ 1 / 2)
    {f : (ι → ℝ) → ℂ} (hf1 : ∀ t, ‖f t‖ ≤ 1) (F : Finset ((ι → ℝ) × ℝ))
    (hF0 : ∀ p ∈ F, p.1 ≠ 0)
    (hf : ∀ t ∈ cTermCube ι, ∀ t' ∈ cTermCube ι,
      (∀ p ∈ F, SignType.sign (∑ k, p.1 k * t k + p.2) =
        SignType.sign (∑ k, p.1 k * t' k + p.2)) → f t = f t')
    (I : Finset ℕ) (w w' : ℕ → ℝ) (hww : ∀ n, |w n| ≤ w' n) (y : ℕ → ι → ℝ)
    (hy : ∀ n, y n ∈ cTermCube ι) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j : ι → Fin (K + 1) × Fin (K + 1), freqF j ≠ 0 →
      ‖∑ n ∈ I, (w n : ℂ) * ePhase (dotR (freqF j) (y n))‖ ≤ M)
    (hM' : ∀ j : ι → Fin (K + 1) × Fin (K + 1), freqF j ≠ 0 →
      ‖∑ n ∈ I, (w' n : ℂ) * ePhase (dotR (freqF j) (y n))‖ ≤ M) :
    ‖∑ n ∈ I, (w n : ℂ) * f (y n) - cTermHaar f * ∑ n ∈ I, (w n : ℂ)‖ ≤
      (2 * ((Fintype.card ι : ℝ) / (4 * (K + 1) * ρ ^ 2)) +
        4 * ((((univ : Finset (ι → Fin G)).filter (fun c => ∃ e ∈ cTermCube ι ∩ cTermBad F ρ,
          Near ρ e (gridPt G c))).card : ℕ) / (G : ℝ) ^ Fintype.card ι) +
        2 * (F.card * (2 * Fintype.card ι + 1)) / G) * ∑ n ∈ I, w' n +
      5 * ((Fintype.card (ι → Fin (K + 1) × Fin (K + 1)) : ℝ) * M) := by
  have hG : 0 < G := by omega
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  set τ : ℝ := (Fintype.card ι : ℝ) / (4 * (K + 1) * ρ ^ 2) with hτdef
  set S := (univ : Finset (ι → Fin G)).filter
    (fun c => ∃ e ∈ cTermCube ι ∩ cTermBad F ρ, Near ρ e (gridPt G c)) with hS
  set δ : ℝ := (S.card : ℝ) / (G : ℝ) ^ Fintype.card ι with hδ
  set εH : ℝ := 2 * (F.card * (2 * Fintype.card ι + 1)) / G with hεH
  set NJ : ℝ := (Fintype.card (ι → Fin (K + 1) × Fin (K + 1)) : ℝ) with hNJ
  have hw'0 : ∀ n, 0 ≤ w' n := fun n => (abs_nonneg _).trans (hww n)
  have hτ0 : 0 ≤ τ := by rw [hτdef]; positivity
  -- the grid Fejér mean of `f` and the majorant of the bad set
  obtain ⟨A, hA1, hA0, hAexp⟩ := cterm_grid_expand K G hG (fun c => f (gridPt G c)) 1
    (fun c => hf1 _)
  obtain ⟨b, hb1, hb0, hbexp⟩ := cterm_grid_expand K G hG
    (fun c => if c ∈ S then (1 : ℂ) else 0) 1 (fun c => by split_ifs <;> simp)
  set Mf : (ι → ℝ) → ℝ := fun z => ((G : ℝ) ^ Fintype.card ι)⁻¹ *
    ∑ c ∈ S, fejerD K (z - gridPt G c) with hMf
  have hMf0 : ∀ z, 0 ≤ Mf z := fun z =>
    mul_nonneg (by positivity) (sum_nonneg fun c _ => fejerD_nonneg _ _)
  have hMfC : ∀ z, (Mf z : ℂ) = ∑ j, b j * ePhase (dotR (freqF j) z) := by
    intro z
    rw [← hbexp z, hMf]
    push_cast
    congr 1
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hb0' : (∑ j ∈ univ.filter (fun j => freqF j = 0), b j) = (δ : ℂ) := by
    rw [hb0, hδ]
    push_cast
    rw [div_eq_inv_mul]
    congr 1
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp
  -- step 1: pointwise comparison
  have hpt : ∀ n, ‖f (y n) - fejerApprox K G f (y n)‖ ≤ 2 * τ + 4 * Mf (y n) := by
    intro n
    by_cases hbad : y n ∈ cTermBad F ρ
    · have h1 : ‖f (y n) - fejerApprox K G f (y n)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        linarith [hf1 (y n), norm_fejerApprox_le hKG hf1 (y n)]
      have h2 := cterm_majorant_ge hKG hρ (cTermCube ι ∩ cTermBad F ρ) ⟨hy n, hbad⟩
      have h3 : 1 - τ ≤ Mf (y n) := h2
      linarith
    · have h1 := norm_fejerApprox_sub_le hKG hρ hf1 (y n)
        (cterm_hloc hf hρ2 hG (hy n) hbad)
      rw [norm_sub_rev] at h1
      linarith [hMf0 (y n)]
  -- step 3: the majorant along the points
  have hvis : ∑ n ∈ I, w' n * Mf (y n) ≤ δ * ∑ n ∈ I, w' n + NJ * M := by
    have h1 := cterm_trig_sum b hb1 I w' y hM0 hM'
    rw [hb0'] at h1
    have h2 : ((∑ n ∈ I, w' n * Mf (y n) : ℝ) : ℂ) =
        ∑ n ∈ I, (w' n : ℂ) * ∑ j, b j * ePhase (dotR (freqF j) (y n)) := by
      push_cast
      exact sum_congr rfl fun n _ => by rw [hMfC]
    rw [← h2] at h1
    have h3 : ((δ : ℂ) * ∑ n ∈ I, (w' n : ℂ)) = ((δ * ∑ n ∈ I, w' n : ℝ) : ℂ) := by push_cast; rfl
    rw [h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [(abs_le.1 h1).2]
  -- step 4: the Fejér mean along the points
  have hfa : ‖∑ n ∈ I, (w n : ℂ) * fejerApprox K G f (y n) -
      (((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c, f (gridPt G c)) * ∑ n ∈ I, (w n : ℂ)‖ ≤ NJ * M := by
    have h1 := cterm_trig_sum A hA1 I w y hM0 hM
    rw [hA0] at h1
    refine le_of_eq_of_le ?_ h1
    congr 2
    refine sum_congr rfl fun n _ => ?_
    rw [← hAexp]
    rfl
  -- step 5: Haar versus grid average
  have hhaar := cterm_haar_grid hf1 F hF0 hf G hG
  have hwsum : ‖∑ n ∈ I, (w n : ℂ)‖ ≤ ∑ n ∈ I, w' n := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hww n
  -- assemble
  have hsplit : ∑ n ∈ I, (w n : ℂ) * f (y n) - cTermHaar f * ∑ n ∈ I, (w n : ℂ) =
      ∑ n ∈ I, (w n : ℂ) * (f (y n) - fejerApprox K G f (y n)) +
      (∑ n ∈ I, (w n : ℂ) * fejerApprox K G f (y n) -
        (((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c, f (gridPt G c)) * ∑ n ∈ I, (w n : ℂ)) +
      ((((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c, f (gridPt G c)) - cTermHaar f) *
        ∑ n ∈ I, (w n : ℂ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hT1 : ‖∑ n ∈ I, (w n : ℂ) * (f (y n) - fejerApprox K G f (y n))‖ ≤
      2 * τ * ∑ n ∈ I, w' n + 4 * (δ * ∑ n ∈ I, w' n + NJ * M) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ n ∈ I, w' n * (2 * τ + 4 * Mf (y n)) := by
          refine sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hww n) (hpt n) (norm_nonneg _) (hw'0 n)
      _ = 2 * τ * ∑ n ∈ I, w' n + 4 * ∑ n ∈ I, w' n * Mf (y n) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact sum_congr rfl fun n _ => by ring
      _ ≤ _ := by linarith [hvis]
  have hT3 : ‖((((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c, f (gridPt G c)) - cTermHaar f) *
      ∑ n ∈ I, (w n : ℂ)‖ ≤ εH * ∑ n ∈ I, w' n := by
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul hhaar hwsum (norm_nonneg _) (by rw [hεH]; positivity)
  have hNJ0 : 0 ≤ NJ * M := mul_nonneg (Nat.cast_nonneg _) hM0
  calc _ ≤ ‖∑ n ∈ I, (w n : ℂ) * (f (y n) - fejerApprox K G f (y n))‖ +
        ‖∑ n ∈ I, (w n : ℂ) * fejerApprox K G f (y n) -
          (((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c, f (gridPt G c)) * ∑ n ∈ I, (w n : ℂ)‖ +
        ‖((((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c, f (gridPt G c)) - cTermHaar f) *
          ∑ n ∈ I, (w n : ℂ)‖ := norm_add₃_le
    _ ≤ (2 * τ * ∑ n ∈ I, w' n + 4 * (δ * ∑ n ∈ I, w' n + NJ * M)) + NJ * M +
        εH * ∑ n ∈ I, w' n := add_le_add (add_le_add hT1 hfa) hT3
    _ = (2 * τ + 4 * δ + εH) * ∑ n ∈ I, w' n + 5 * (NJ * M) := by ring

end GelfondSarnak.PisotNumeration
