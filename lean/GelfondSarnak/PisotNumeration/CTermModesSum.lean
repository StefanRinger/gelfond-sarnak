import GelfondSarnak.PisotNumeration.CTermModesCore

/-!
# The smoothing estimate summed over the classes

Paper, Lemma `c:table-modes` (proof), with the parameters
`ρ = H^{−7C}`, `K = ⌈H^{20C+m}⌉`, `G = K + 1` (`m = s(d − 1)`): the Fejér error, the
grid points near the bad set and the Haar-versus-grid error are all `O(H^{−6C})`, and the
`T(K + 1)^{2m} ≤ H^{E_M}` nonconstant modes are minor arcs as soon as `H^{E_T} ≤ X^{1/8}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

theorem cterm_nat_le_pow {H : ℝ} (hH : 2 ≤ H) (m : ℕ) : (m : ℝ) ≤ H ^ m := by
  have h1 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ m ≤ H ^ m := pow_le_pow_left₀ (by norm_num) hH m
  linarith

/-- The parameter bounds of `c:table-modes`. -/
theorem cterm_param_bounds {H : ℝ} (hH : 2 ≤ H) (C m : ℕ) (hC : 1 ≤ C) (hm : 1 ≤ m) (KF : ℕ)
    (hK1 : H ^ (20 * C + m) ≤ KF) (hK2 : (KF : ℝ) < H ^ (20 * C + m) + 1) :
    (KF : ℝ) + 1 ≤ H ^ (20 * C + m + 1) ∧
    (m : ℝ) / (4 * ((KF : ℝ) + 1) * ((H ^ (7 * C))⁻¹) ^ 2) ≤ (H ^ (6 * C))⁻¹ / 4 ∧
    (∀ N : ℝ, 0 ≤ N → N ≤ H ^ C →
      (2 * m + N) * (4 * (H ^ (7 * C))⁻¹ * m + 1 / ((KF : ℝ) + 1)) ≤
        (2 * m + 1) * (4 * m + 1) * (H ^ (6 * C))⁻¹ ∧
      2 * (N * (2 * m + 1)) / ((KF : ℝ) + 1) ≤ 2 * (2 * m + 1) * (H ^ (6 * C))⁻¹) := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  set x := H ^ (20 * C + m) with hx
  have hx2 : 2 ≤ x := by
    calc (2 : ℝ) ≤ H := hH
      _ = H ^ 1 := (pow_one H).symm
      _ ≤ x := pow_le_pow_right₀ hH1 (by omega)
  have hKF0 : (0 : ℝ) < (KF : ℝ) + 1 := by positivity
  have hp6 : 0 < H ^ (6 * C) := by positivity
  have hpC : 1 ≤ H ^ C := one_le_pow₀ hH1
  have h7 : H ^ (7 * C) = H ^ C * H ^ (6 * C) := by rw [← pow_add]; congr 1; ring
  have hx7 : x = H ^ (7 * C) * H ^ (13 * C) * H ^ m := by
    rw [hx, ← pow_add, ← pow_add]; congr 1; ring
  have h13 : 1 ≤ H ^ (13 * C) := one_le_pow₀ hH1
  have hmH := cterm_nat_le_pow hH m
  have hHm : 0 < H ^ m := by positivity
  have hx7' : H ^ (7 * C) ≤ x := by
    rw [hx7]
    calc H ^ (7 * C) = H ^ (7 * C) * 1 * 1 := by ring
      _ ≤ H ^ (7 * C) * H ^ (13 * C) * H ^ m := by
          gcongr
          · exact one_le_pow₀ hH1
  have hKx : x ≤ (KF : ℝ) + 1 := by linarith
  refine ⟨?_, ?_, fun N hN0 hN => ⟨?_, ?_⟩⟩
  · have : H ^ (20 * C + m + 1) = x * H := by rw [hx, pow_succ]
    rw [this]; nlinarith
  · rw [inv_pow, div_le_iff₀ (by positivity)]
    have e : (H ^ (6 * C))⁻¹ / 4 * (4 * ((KF : ℝ) + 1) * ((H ^ (7 * C)) ^ 2)⁻¹) =
        ((KF : ℝ) + 1) / (H ^ (6 * C) * (H ^ (7 * C)) ^ 2) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    -- `m H^{6C}H^{14C} ≤ H^m H^{20C} ≤ x ≤ K + 1`
    have h14 : H ^ (6 * C) * (H ^ (7 * C)) ^ 2 = H ^ (20 * C) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hx' : x = H ^ (20 * C) * H ^ m := by rw [hx, pow_add]
    rw [h14]
    have : (m : ℝ) * H ^ (20 * C) ≤ H ^ (20 * C) * H ^ m := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmH (by positivity)
    linarith
  · have hρ : 4 * (H ^ (7 * C))⁻¹ * m + 1 / ((KF : ℝ) + 1) ≤ (4 * m + 1) * (H ^ (7 * C))⁻¹ := by
      have : 1 / ((KF : ℝ) + 1) ≤ (H ^ (7 * C))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) (hx7'.trans hKx)
      nlinarith
    have hN' : 2 * m + N ≤ (2 * m + 1) * H ^ C := by nlinarith
    calc (2 * m + N) * (4 * (H ^ (7 * C))⁻¹ * m + 1 / ((KF : ℝ) + 1)) ≤
        ((2 * m + 1) * H ^ C) * ((4 * m + 1) * (H ^ (7 * C))⁻¹) := by
          refine mul_le_mul hN' hρ (by positivity) (by positivity)
      _ = (2 * m + 1) * (4 * m + 1) * (H ^ (6 * C))⁻¹ := by
          rw [h7]; field_simp
  · rw [div_le_iff₀ hKF0]
    have : N * H ^ (6 * C) ≤ (KF : ℝ) + 1 := by
      have h1 : N * H ^ (6 * C) ≤ H ^ C * H ^ (6 * C) := mul_le_mul_of_nonneg_right hN hp6.le
      rw [← h7] at h1
      linarith
    have e : 2 * (2 * (m : ℝ) + 1) * (H ^ (6 * C))⁻¹ * ((KF : ℝ) + 1) =
        2 * (2 * m + 1) * (((KF : ℝ) + 1) / H ^ (6 * C)) := by ring
    rw [e]
    have h2 : N ≤ ((KF : ℝ) + 1) / H ^ (6 * C) := by rw [le_div_iff₀ hp6]; exact this
    nlinarith

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cterm_param_mem_cube (s T n : ℕ) :
    cTermParam β s T n ∈ cTermCube (Fin s × Fin (dimP β - 1)) := by
  simp only [cTermCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, cTermParam]
  exact fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem cterm_freqF_abs_le {ι : Type} {K : ℕ} (j : ι → Fin (K + 1) × Fin (K + 1)) (i : ι) :
    |freqF j i| ≤ K := by
  simp only [freqF]
  have h1 := (j i).1.2
  have h2 := (j i).2.2
  rw [abs_le]
  constructor <;> omega

open Classical in
/-- Paper: c:table-modes (proof). The smoothing estimate summed over the classes. -/
theorem cterm_modes_global (s : ℕ) (hs : 1 ≤ s) (hd : 2 ≤ dimP β) (C : ℕ) (hC : 1 ≤ C) :
    ∃ (Km c0 cH : ℝ) (A EM ET : ℕ), 0 < Km ∧ 0 < c0 ∧ c0 ≤ 1 / 8 ∧ 0 < cH ∧ 1 ≤ ET ∧
      EM = C + 2 * (s * (dimP β - 1)) * (20 * C + s * (dimP β - 1) + 1) ∧
      ∀ (X H : ℝ) (T : ℕ), 2 ≤ X → 2 ≤ H → 0 < T → (T : ℝ) ≤ H ^ C →
        H ^ ET ≤ X ^ (1 / 8 : ℝ) →
        ∀ f : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ, (∀ u θ, ‖f u θ‖ ≤ 1) →
        (∀ u < T, CTermPiecewise (f u) (H ^ C)) →
        ∀ (weight : Targets.ArithmeticWeight) (lower upper : ℕ), 1 ≤ lower →
          (upper : ℝ) ≤ X →
          ∑ u ∈ Finset.range T,
            ‖∑ n ∈ (Finset.Icc lower upper).filter (fun n => n % T = u),
                (weight.value n : ℂ) * f u (cTermParam β s T n) -
              cTermHaar (f u) * ∑ n ∈ (Finset.Icc lower upper).filter (fun n => n % T = u),
                (weight.value n : ℂ)‖ ≤
            cH * (H ^ (6 * C))⁻¹ * ∑ n ∈ Icc lower upper, (cTermMaj weight).value n +
              5 * (H ^ EM * (Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A)) := by
  obtain ⟨Km, c0, A, hKm, hc0, hc08, hmode⟩ := cterm_class_mode (β := β) s
  set m := s * (dimP β - 1) with hmdef
  have hm : 1 ≤ m := by rw [hmdef]; exact Nat.one_le_iff_ne_zero.2 (by
    have : 1 ≤ dimP β - 1 := by omega
    positivity)
  have hcard : Fintype.card (Fin s × Fin (dimP β - 1)) = m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  set cH : ℝ := 1 / 2 + 4 * ((2 * m + 1) * (4 * m + 1)) + 2 * (2 * m + 1) with hcH
  refine ⟨Km, c0, cH, A, C + 2 * m * (20 * C + m + 1), C + (dimP β - 1) * (20 * C + m + 1),
    hKm, hc0, hc08, by rw [hcH]; positivity, by omega, rfl, ?_⟩
  intro X H T hX hH hT hTH hET f hf1 hpiece weight lower upper hl hup
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  set KF : ℕ := ⌈H ^ (20 * C + m)⌉₊ with hKFdef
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
  have hmodes : ∀ (v : Targets.ArithmeticWeight) (u : ℕ), u < T →
      ∀ j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1), freqF j ≠ 0 →
        ‖∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), (v.value n : ℂ) *
          ePhase (dotR (freqF j) (cTermParam β s T n))‖ ≤ M := by
    intro v u hu j hj
    exact hmode X T KF hX hT hKF1 hTL (freqF j) hj (fun i => by
      have := cterm_freqF_abs_le j i; exact_mod_cast this) v lower upper u hup hu
  -- the class estimate
  have hclass : ∀ u ∈ range T,
      ‖∑ n ∈ (Finset.Icc lower upper).filter (fun n => n % T = u),
          (weight.value n : ℂ) * f u (cTermParam β s T n) -
        cTermHaar (f u) * ∑ n ∈ (Finset.Icc lower upper).filter (fun n => n % T = u),
          (weight.value n : ℂ)‖ ≤
      cH * (H ^ (6 * C))⁻¹ * ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u),
          (cTermMaj weight).value n +
        5 * ((Fintype.card (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) : ℝ) * M) := by
    intro u hu
    have hu' : u < T := mem_range.1 hu
    obtain ⟨F, hFc, hF0, hFf⟩ := hpiece u hu'
    have hcore := cterm_class_core (lt_add_one KF) hρ hρ2 hτ (hf1 u) F hF0 hFf
      ((Icc lower upper).filter (fun n => n % T = u)) weight.value (cTermMaj weight).value
      (cterm_maj_abs weight) (cTermParam β s T) (fun n => cterm_param_mem_cube s T n) hM0
      (hmodes weight u hu') (hmodes (cTermMaj weight) u hu')
    refine hcore.trans (add_le_add (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun n _ => cterm_maj_nonneg _ _)) le_rfl)
    -- the coefficient
    have hδ := cterm_near_bad_card (KF + 1) (by omega) F hF0 hρ hρ2
    obtain ⟨hN1, hN2⟩ := hNb F.card (Nat.cast_nonneg _) hFc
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
    have hεH : 2 * (F.card * (2 * (m : ℝ) + 1)) / ((KF + 1 : ℕ) : ℝ) ≤
        2 * (2 * m + 1) * (H ^ (6 * C))⁻¹ := by
      push_cast; exact hN2
    have hτ' : (m : ℝ) / (4 * ((KF : ℝ) + 1) * ρ ^ 2) ≤ (H ^ (6 * C))⁻¹ / 4 := hτb
    rw [hcH]
    linarith
  refine (sum_le_sum hclass).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hfib : ∑ u ∈ range T, ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u),
      (cTermMaj weight).value n = ∑ n ∈ Icc lower upper, (cTermMaj weight).value n :=
    sum_fiberwise_of_maps_to (fun n _ => mem_range.2 (Nat.mod_lt _ hT)) _
  rw [hfib]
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

end GelfondSarnak.PisotNumeration
