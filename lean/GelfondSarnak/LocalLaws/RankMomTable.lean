import GelfondSarnak.PisotNumeration.CTermModesSum

/-!
# The smoothed tables in mean absolute value

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`: "Its smoothed tables have
frequencies at most `H^{C'}` for a fixed `C'`, total coefficient mass at most
`T₁(2H^{C'}+1)^{d₁}`, and mean absolute error `O(H^{−c_sm})`", and "Grids and products":
"Approximate `χ(v)` separately by its resonant readout and smoothing at parameter `u` in the
corresponding resonance proposition and Lemma `c:table-modes`, with `O(H^{−c₁₇})` mean absolute
error on each sample."

Lemma `c:table-modes` (`PisotNumeration.cTermTableModes_holds`) replaces a table by its Haar average. Here
we need the mean absolute error of the grid Fejér mean `F_K * f` itself. The proof of
`PisotNumeration.cterm_class_core` (steps 1 and 3: the pointwise comparison with the nonnegative grid
majorant of the bad set, and the visits of the majorant) gives it on each class:

* `rmom_class_L1`: `∑_I w|f(y) − F_K*f(y)| ≤ (2τ + 4δ)∑_I w + 4(K+1)^{2m}M`;
* `rmom_modes_L1`: summed over the classes modulo `T`, with the parameters
  `ρ = H^{−7C}`, `K = ⌈H^{20C+m}⌉`, `G = K + 1` of `PisotNumeration.cterm_modes_global`;
* `rmom_fejerApprox_expand`: `F_K * f` is a trigonometric polynomial with coefficients bounded
  by one.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Arithmetic Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The grid Fejér mean is a trigonometric polynomial of degree `K` with coefficients bounded
by one (`PisotNumeration.cterm_grid_expand`). -/
theorem rmom_fejerApprox_expand (K G : ℕ) (hG : 0 < G) {f : (ι → ℝ) → ℂ}
    (hf1 : ∀ t, ‖f t‖ ≤ 1) :
    ∃ A : (ι → Fin (K + 1) × Fin (K + 1)) → ℂ, (∀ j, ‖A j‖ ≤ 1) ∧
      ∀ y, fejerApprox K G f y = ∑ j, A j * ePhase (dotR (freqF j) y) := by
  obtain ⟨A, hA1, -, hAexp⟩ := cterm_grid_expand K G hG (fun c => f (gridPt G c)) 1
    (fun c => hf1 _)
  exact ⟨A, hA1, fun y => hAexp y⟩

open Classical in
/-- Paper: c:table-modes (proof), in mean absolute value on one class: steps 1 and 3 of
`PisotNumeration.cterm_class_core`. -/
theorem rmom_class_L1 {K G : ℕ} (hKG : K < G) {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2)
    (hτ : (Fintype.card ι : ℝ) / (4 * (K + 1) * ρ ^ 2) ≤ 1 / 2)
    {f : (ι → ℝ) → ℂ} (hf1 : ∀ t, ‖f t‖ ≤ 1) (F : Finset ((ι → ℝ) × ℝ))
    (hf : ∀ t ∈ cTermCube ι, ∀ t' ∈ cTermCube ι,
      (∀ p ∈ F, SignType.sign (∑ k, p.1 k * t k + p.2) =
        SignType.sign (∑ k, p.1 k * t' k + p.2)) → f t = f t')
    (I : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (y : ℕ → ι → ℝ)
    (hy : ∀ n, y n ∈ cTermCube ι) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j : ι → Fin (K + 1) × Fin (K + 1), freqF j ≠ 0 →
      ‖∑ n ∈ I, (w n : ℂ) * ePhase (dotR (freqF j) (y n))‖ ≤ M) :
    ∑ n ∈ I, w n * ‖f (y n) - fejerApprox K G f (y n)‖ ≤
      (2 * ((Fintype.card ι : ℝ) / (4 * (K + 1) * ρ ^ 2)) +
        4 * ((((univ : Finset (ι → Fin G)).filter (fun c => ∃ e ∈ cTermCube ι ∩ cTermBad F ρ,
          Near ρ e (gridPt G c))).card : ℕ) / (G : ℝ) ^ Fintype.card ι)) * ∑ n ∈ I, w n +
      4 * ((Fintype.card (ι → Fin (K + 1) × Fin (K + 1)) : ℝ) * M) := by
  have hG : 0 < G := by omega
  set τ : ℝ := (Fintype.card ι : ℝ) / (4 * (K + 1) * ρ ^ 2) with hτdef
  set S := (univ : Finset (ι → Fin G)).filter
    (fun c => ∃ e ∈ cTermCube ι ∩ cTermBad F ρ, Near ρ e (gridPt G c)) with hS
  set δ : ℝ := (S.card : ℝ) / (G : ℝ) ^ Fintype.card ι with hδ
  set NJ : ℝ := (Fintype.card (ι → Fin (K + 1) × Fin (K + 1)) : ℝ) with hNJ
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
  have hvis : ∑ n ∈ I, w n * Mf (y n) ≤ δ * ∑ n ∈ I, w n + NJ * M := by
    have h1 := cterm_trig_sum b hb1 I w y hM0 hM
    rw [hb0'] at h1
    have h2 : ((∑ n ∈ I, w n * Mf (y n) : ℝ) : ℂ) =
        ∑ n ∈ I, (w n : ℂ) * ∑ j, b j * ePhase (dotR (freqF j) (y n)) := by
      push_cast
      exact sum_congr rfl fun n _ => by rw [hMfC]
    rw [← h2] at h1
    have h3 : ((δ : ℂ) * ∑ n ∈ I, (w n : ℂ)) = ((δ * ∑ n ∈ I, w n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [(abs_le.1 h1).2]
  calc ∑ n ∈ I, w n * ‖f (y n) - fejerApprox K G f (y n)‖ ≤
      ∑ n ∈ I, w n * (2 * τ + 4 * Mf (y n)) :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hpt n) (hw n)
    _ = 2 * τ * ∑ n ∈ I, w n + 4 * ∑ n ∈ I, w n * Mf (y n) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact sum_congr rfl fun n _ => by ring
    _ ≤ 2 * τ * ∑ n ∈ I, w n + 4 * (δ * ∑ n ∈ I, w n + NJ * M) := by linarith [hvis]
    _ = (2 * τ + 4 * δ) * ∑ n ∈ I, w n + 4 * (NJ * M) := by ring

/-- The Fejér degree `K = ⌈H^{20C+m}⌉` of `PisotNumeration.cterm_modes_global`. -/
def rmomKF (C m : ℕ) (H : ℝ) : ℕ := ⌈H ^ (20 * C + m)⌉₊

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper: c:table-modes (proof), in mean absolute value, summed over the classes modulo `T`:
`∑_{lo ≤ n ≤ up} w(n)|f_{n mod T}(t_n) − F_K*f_{n mod T}(t_n)| ≤ c_H H^{−6C}∑ w +
4H^{E_M}K_mX^{1−c₀}(1 + log 2X)^A` for any nonnegative standard weight. -/
theorem rmom_modes_L1 (s : ℕ) (hs : 1 ≤ s) (hd : 2 ≤ dimP β) (C : ℕ) (hC : 1 ≤ C) :
    ∃ (Km c0 cH : ℝ) (A EM ET : ℕ), 0 < Km ∧ 0 < c0 ∧ c0 ≤ 1 / 8 ∧ 0 < cH ∧ 1 ≤ ET ∧
      EM = C + 2 * (s * (dimP β - 1)) * (20 * C + s * (dimP β - 1) + 1) ∧
      ∀ (X H : ℝ) (T : ℕ), 2 ≤ X → 2 ≤ H → 0 < T → (T : ℝ) ≤ H ^ C →
        H ^ ET ≤ X ^ (1 / 8 : ℝ) →
        ∀ f : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ, (∀ u θ, ‖f u θ‖ ≤ 1) →
        (∀ u < T, CTermPiecewise (f u) (H ^ C)) →
        ∀ (weight : Targets.ArithmeticWeight), (∀ n, 0 ≤ weight.value n) →
        ∀ (lower upper : ℕ), (upper : ℝ) ≤ X →
          ∑ n ∈ Icc lower upper, weight.value n *
              ‖f (n % T) (cTermParam β s T n) -
                fejerApprox (rmomKF C (s * (dimP β - 1)) H) (rmomKF C (s * (dimP β - 1)) H + 1)
                  (f (n % T)) (cTermParam β s T n)‖ ≤
            cH * (H ^ (6 * C))⁻¹ * ∑ n ∈ Icc lower upper, weight.value n +
              4 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A)) := by
  obtain ⟨Km, c0, A, hKm, hc0, hc08, hmode⟩ := cterm_class_mode (β := β) s
  set m := s * (dimP β - 1) with hmdef
  have hm : 1 ≤ m := by rw [hmdef]; exact Nat.one_le_iff_ne_zero.2 (by
    have : 1 ≤ dimP β - 1 := by omega
    positivity)
  have hcard : Fintype.card (Fin s × Fin (dimP β - 1)) = m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  set cH : ℝ := 1 / 2 + 4 * ((2 * m + 1) * (4 * m + 1)) with hcH
  refine ⟨Km, c0, cH, A, C + 2 * m * (20 * C + m + 1), C + (dimP β - 1) * (20 * C + m + 1),
    hKm, hc0, hc08, by rw [hcH]; positivity, by omega, rfl, ?_⟩
  intro X H T hX hH hT hTH hET f hf1 hpiece weight hw lower upper hup
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  set KF : ℕ := rmomKF C m H with hKFdef
  have hK1 : H ^ (20 * C + m) ≤ KF := Nat.le_ceil _
  have hK2 : (KF : ℝ) < H ^ (20 * C + m) + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨hKH, hτb, hNb⟩ := cterm_param_bounds hH C m hC hm KF hK1 hK2
  have hKF1 : 1 ≤ KF := by
    have : (1 : ℝ) ≤ H ^ (20 * C + m) := one_le_pow₀ hH1
    exact_mod_cast this.trans hK1
  set ρ : ℝ := (H ^ (7 * C))⁻¹ with hρdef
  have hp7 : 2 ≤ H ^ (7 * C) := by
    calc (2 : ℝ) ≤ H := hH
      _ = H ^ 1 := (pow_one H).symm
      _ ≤ _ := pow_le_pow_right₀ hH1 (by omega)
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρ2 : ρ ≤ 1 / 2 := by
    rw [hρdef]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hp6 : 0 < H ^ (6 * C) := by positivity
  have hp6' : (H ^ (6 * C))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hH1)
  have hτ : (Fintype.card (Fin s × Fin (dimP β - 1)) : ℝ) / (4 * (KF + 1) * ρ ^ 2) ≤ 1 / 2 := by
    rw [hcard]; linarith
  -- the mode bound
  set M : ℝ := Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    rw [hM]; positivity
  have hTL : (T : ℝ) * (KF : ℝ) ^ (dimP β - 1) ≤ X ^ (1 / 8 : ℝ) := by
    refine le_trans ?_ hET
    have h1 : (KF : ℝ) ^ (dimP β - 1) ≤ (H ^ (20 * C + m + 1)) ^ (dimP β - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc (T : ℝ) * (KF : ℝ) ^ (dimP β - 1) ≤ H ^ C * (H ^ (20 * C + m + 1)) ^ (dimP β - 1) :=
          mul_le_mul hTH h1 (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hmodes : ∀ u : ℕ, u < T →
      ∀ j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1), freqF j ≠ 0 →
        ‖∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), (weight.value n : ℂ) *
          ePhase (dotR (freqF j) (cTermParam β s T n))‖ ≤ M := by
    intro u hu j hj
    exact hmode X T KF hX hT hKF1 hTL (freqF j) hj (fun i => by
      have := cterm_freqF_abs_le j i; exact_mod_cast this) weight lower upper u hup hu
  -- the class estimate
  have hclass : ∀ u ∈ range T,
      ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), weight.value n *
          ‖f u (cTermParam β s T n) - fejerApprox KF (KF + 1) (f u) (cTermParam β s T n)‖ ≤
        cH * (H ^ (6 * C))⁻¹ * ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u),
            weight.value n +
          4 * ((Fintype.card (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) : ℝ) *
            M) := by
    intro u hu
    have hu' : u < T := mem_range.1 hu
    obtain ⟨F, hFc, hF0, hFf⟩ := hpiece u hu'
    have hcore := rmom_class_L1 (lt_add_one KF) hρ hρ2 hτ (hf1 u) F hFf
      ((Icc lower upper).filter (fun n => n % T = u)) weight.value hw (cTermParam β s T)
      (fun n => cterm_param_mem_cube s T n) hM0 (hmodes u hu')
    refine hcore.trans (add_le_add (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun n _ => hw n)) le_rfl)
    -- the coefficient
    have hδ := cterm_near_bad_card (KF + 1) (by omega) F hF0 hρ hρ2
    obtain ⟨hN1, -⟩ := hNb F.card (Nat.cast_nonneg _) hFc
    rw [hcard] at hδ ⊢
    have hG : (0 : ℝ) < ((KF + 1 : ℕ) : ℝ) := by positivity
    have hGm : ((KF + 1 : ℕ) : ℝ) ^ m = ((KF + 1 : ℕ) : ℝ) ^ (m - 1) * ((KF + 1 : ℕ) : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have hδ' : ((((univ : Finset (Fin s × Fin (dimP β - 1) → Fin (KF + 1))).filter
        (fun c => ∃ e ∈ cTermCube (Fin s × Fin (dimP β - 1)) ∩ cTermBad F ρ,
          Near ρ e (gridPt (KF + 1) c))).card : ℕ) : ℝ) / ((KF + 1 : ℕ) : ℝ) ^ m ≤
        (2 * m + 1) * (4 * m + 1) * (H ^ (6 * C))⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      refine hδ.trans ?_
      rw [hGm]
      have hpos : (0 : ℝ) < ((KF + 1 : ℕ) : ℝ) ^ (m - 1) := by positivity
      have e : (2 * (m : ℝ) + F.card) * ((4 * ρ * m * ((KF + 1 : ℕ) : ℝ) + 1) *
          ((KF + 1 : ℕ) : ℝ) ^ (m - 1)) =
          ((2 * m + F.card) * (4 * ρ * m + 1 / ((KF : ℝ) + 1))) *
            (((KF + 1 : ℕ) : ℝ) ^ (m - 1) * ((KF + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 4 * ρ * m = 4 * (H ^ (7 * C))⁻¹ * m := by rw [hρdef]
      rw [this]
      exact hN1
    have hτ' : (m : ℝ) / (4 * ((KF : ℝ) + 1) * ρ ^ 2) ≤ (H ^ (6 * C))⁻¹ / 4 := hτb
    rw [hcH]
    push_cast at hδ' hτ' ⊢
    linarith
  have hfib : ∑ n ∈ Icc lower upper, weight.value n *
      ‖f (n % T) (cTermParam β s T n) - fejerApprox KF (KF + 1) (f (n % T)) (cTermParam β s T n)‖ =
      ∑ u ∈ range T, ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), weight.value n *
        ‖f u (cTermParam β s T n) - fejerApprox KF (KF + 1) (f u) (cTermParam β s T n)‖ := by
    rw [← sum_fiberwise_of_maps_to (fun n _ => mem_range.2 (Nat.mod_lt n hT))]
    refine sum_congr rfl fun u _ => sum_congr rfl fun n hn => ?_
    rw [(mem_filter.1 hn).2]
  rw [hfib]
  refine (sum_le_sum hclass).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hfib2 : ∑ u ∈ range T, ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u),
      weight.value n = ∑ n ∈ Icc lower upper, weight.value n :=
    sum_fiberwise_of_maps_to (fun n _ => mem_range.2 (Nat.mod_lt _ hT)) _
  rw [hfib2]
  refine add_le_add le_rfl ?_
  -- the number of modes
  have hNJ : (Fintype.card (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) : ℝ) =
      (((KF : ℝ) + 1) ^ 2) ^ m := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, hcard]
    push_cast; ring
  rw [hNJ]
  have h1 : (((KF : ℝ) + 1) ^ 2) ^ m ≤ ((H ^ (20 * C + m + 1)) ^ 2) ^ m :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hKH 2) m
  have h2 : (T : ℝ) * (((KF : ℝ) + 1) ^ 2) ^ m ≤ H ^ (C + 2 * m * (20 * C + m + 1)) := by
    calc (T : ℝ) * (((KF : ℝ) + 1) ^ 2) ^ m ≤ H ^ C * ((H ^ (20 * C + m + 1)) ^ 2) ^ m :=
          mul_le_mul hTH h1 (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  nlinarith

end GelfondSarnak.LocalLaws
