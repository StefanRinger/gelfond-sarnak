import GelfondSarnak.Morphic.CenteredAt

/-!
# `AutomaticCenteredApproximation` from `IntegralCentering`

Paper, proof of Lemma d:integral-pair: the choice of the parameters (cylinder accuracy,
cylinder widths, block length `L₀ = k^l`, two-ends depth `t`) and the scaling of the norms
(`centered_core`, `automaticCenteredApproximation_of`).
-/

set_option autoImplicit false

open Filter ComplexConjugate Topology

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

theorem cprime_bounds (a a' C₀ L0 HF HG : ℕ) :
    a * (1 + 2 * C₀ * L0 + L0) + C₀ * HF ≤
      (a + a') * (1 + 2 * C₀ * L0 + L0) + C₀ * (HF + HG) + 1 ∧
    a' * (1 + 2 * C₀ * L0 + L0) + C₀ * HG ≤
      (a + a') * (1 + 2 * C₀ * L0 + L0) + C₀ * (HF + HG) + 1 := by
  have e1 := Nat.add_mul a a' (1 + 2 * C₀ * L0 + L0)
  have e2 := Nat.mul_add C₀ HF HG
  constructor <;> omega

theorem centered_core (P : MorphicPresentation) {k : ℕ} (hk : 2 ≤ k) {S : Type} [Fintype S]
    [DecidableEq S] (M : Automaton k S) (o : S → ℂ)
    (hpad : ∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) = o (M.run w M.initial))
    (hword : ∀ n : ℕ, P.word n = M.lsdOutput hk o n)
    [Fintype (Reach M)]
    (D p q : ℕ) (hD : 1 ≤ D) (hp : 1 ≤ p) (hpq : p < q)
    (hIC : ∀ C' : ℕ, ∃ γ Cic : ℝ, 0 < γ ∧ 0 ≤ Cic ∧ ∀ (L r r' : ℕ)
      (Φ Φ' : (Reach M → Reach M) → ℂ),
      (∀ s, ‖Φ s‖ ≤ 1) → (∀ s, ‖Φ' s‖ ≤ 1) →
      (∀ s, Φ ((transAut M.reachablePart).step ⟨0, by omega⟩ s) = Φ s) →
      (∀ s, Φ' ((transAut M.reachablePart).step ⟨0, by omega⟩ s) = Φ' s) →
      D * q * L + r ≤ C' * L → D * p * L + r' ≤ C' * L →
      ‖∑ m ∈ Finset.range L,
          ((transAut M.reachablePart).lsdOutput hk Φ (D * q * m + r) -
            rowMean hk (transAut M.reachablePart) Φ (D * q * m + r)) *
            conj ((transAut M.reachablePart).lsdOutput hk Φ' (D * p * m + r'))‖ ≤
        Cic * (L : ℝ) ^ (1 - γ))
    (C₀ : ℕ) (hC₀ : ∀ (x : P.OrbitClosure) (H : ℕ), 1 ≤ H →
      ∃ b : ℕ, b ≤ C₀ * H ∧ ∀ i < H, x.1 i = P.word (b + i))
    (F G : C(P.OrbitClosure, ℂ)) (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    CenteredConclusion P D p q F G δ := by
  classical
  set A := transAut M.reachablePart with hA
  have ha : 1 ≤ D * p := Nat.mul_pos hD hp
  have ha' : 1 ≤ D * q := Nat.mul_pos hD (by omega)
  -- accuracies
  set ε : ℝ := δ / 15 with hεdef
  have hε : 0 < ε := by positivity
  set κ : ℝ := min δ (δ ^ 2) / 100 with hκdef
  have hκ : 0 < κ := by positivity
  have hκδ : κ ≤ δ / 100 := by
    rw [hκdef]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hκδ2 : κ ≤ δ ^ 2 / 100 := by
    rw [hκdef]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨HF, hHF⟩ := P.exists_cylEval_approx F ε hε
  obtain ⟨HG, hHG⟩ := P.exists_cylEval_approx G ε hε
  -- block length
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (2 * ((D * p + D * q) * (HF + HG)) : ℝ) / κ < (k : ℝ) ^ l := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((2 * ((D * p + D * q) * (HF + HG)) : ℝ) / κ)
    refine ⟨m, hm.trans_le ?_⟩
    exact_mod_cast (Nat.lt_pow_self (n := m) (by omega : 1 < k)).le
  set L0 := k ^ l with hL0def
  have hL0 : 1 ≤ L0 := Nat.one_le_pow _ _ (by omega)
  have hL0R : (0 : ℝ) < L0 := by exact_mod_cast hL0
  have hL0cast : (L0 : ℝ) = (k : ℝ) ^ l := by rw [hL0def]; push_cast; rfl
  have hclassF : ((D * p : ℕ) : ℝ) * HF / L0 ≤ κ / 2 := by
    rw [div_le_iff₀ hL0R, hL0cast]
    rw [div_lt_iff₀ hκ] at hl
    push_cast at hl ⊢
    have : (D : ℝ) * p * HF ≤ (D * p + D * q) * (HF + HG) := by
      have h1 : (0 : ℝ) ≤ D * q := by positivity
      have h2 : (0 : ℝ) ≤ HG := by positivity
      have h3 : (0 : ℝ) ≤ D * p := by positivity
      have h4 : (0 : ℝ) ≤ HF := by positivity
      nlinarith
    nlinarith
  have hclassG : ((D * q : ℕ) : ℝ) * HG / L0 ≤ κ / 2 := by
    rw [div_le_iff₀ hL0R, hL0cast]
    rw [div_lt_iff₀ hκ] at hl
    push_cast at hl ⊢
    have : (D : ℝ) * q * HG ≤ (D * p + D * q) * (HF + HG) := by
      have h1 : (0 : ℝ) ≤ D * q := by positivity
      have h2 : (0 : ℝ) ≤ HG := by positivity
      have h3 : (0 : ℝ) ≤ D * p := by positivity
      have h4 : (0 : ℝ) ≤ HF := by positivity
      nlinarith
    nlinarith
  -- constants
  set C₁ : ℕ := C₀ * (D * q) + C₀ * HG + D * q + 1 with hC₁def
  have hC₁ : 1 ≤ C₁ := by omega
  set C' : ℕ := (D * p + D * q) * (1 + 2 * C₀ * L0 + L0) + C₀ * (HF + HG) + 1 with hC'def
  obtain ⟨γ, Cic, hγ, hCic, hICb⟩ := hIC C'
  set γ' : ℝ := min γ (1 / 2) with hγ'def
  have hγ' : 0 < γ' := lt_min hγ (by norm_num)
  have hγ'1 : γ' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hγ'h : γ' ≤ 1 / 2 := min_le_right _ _
  have hγ'γ : γ' ≤ γ := min_le_left _ _
  have hIC' : ∀ (L r r' : ℕ) (Φ Φ' : (Reach M → Reach M) → ℂ),
      (∀ s, ‖Φ s‖ ≤ 1) → (∀ s, ‖Φ' s‖ ≤ 1) →
      (∀ s, Φ (A.step ⟨0, by omega⟩ s) = Φ s) → (∀ s, Φ' (A.step ⟨0, by omega⟩ s) = Φ' s) →
      D * q * L + r ≤ C' * L → D * p * L + r' ≤ C' * L →
      ‖∑ m ∈ Finset.range L, (A.lsdOutput hk Φ (D * q * m + r) - rowMean hk A Φ (D * q * m + r)) *
          conj (A.lsdOutput hk Φ' (D * p * m + r'))‖ ≤ Cic * (L : ℝ) ^ (1 - γ') := by
    intro L r r' Φ Φ' h1 h2 h3 h4 h5 h6
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
      exact mul_nonneg hCic (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · refine (hICb L r r' Φ Φ' h1 h2 h3 h4 h5 h6).trans ?_
      apply mul_le_mul_of_nonneg_left _ hCic
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL)
      linarith
  -- the reset frame and the two-ends depth
  set Fr := A.resetFrame (by omega) with hFr
  have hr : 0 < Fr.word.length := List.length_pos_of_ne_nil Fr.word_nonempty
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (L0 : ℝ) * resetProbability k Fr.word.length T * (k + 1) * C₁ ≤ κ / 2 := by
    have ht := (resetProbability_tendsto_zero (q := k) (by omega) hr).const_mul
      ((L0 : ℝ) * (k + 1) * C₁)
    rw [mul_zero] at ht
    obtain ⟨T, hT⟩ := (ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < κ / 2))).exists
    exact ⟨T, by linarith⟩
  set D1 := Fr.incrementOrder hk with hD1
  have hD1 : 0 < D1 := Fr.incrementOrder_pos hk
  set B₂ := L0 * (D1 * k ^ T) with hB₂def
  have hkT : 1 ≤ k ^ T := Nat.one_le_pow _ _ (by omega)
  have hB₂ : 1 ≤ B₂ := Nat.mul_pos hL0 (Nat.mul_pos hD1 hkT)
  set B₁ := k ^ T with hB₁def
  -- rows
  set ΦF : ℕ → (Reach M → Reach M) → ℂ := fun e => cylRow hk M o P F HF l e with hΦF
  set ΨG : ℕ → (Reach M → Reach M) → ℂ := fun e => cylRow hk M o P G HG l e with hΨG
  have hΦb : ∀ e s, ‖ΦF e s‖ ≤ 1 := fun e s => (norm_cylRow_le hk M o P F HF l e s).trans hF
  have hΨb : ∀ e s, ‖ΨG e s‖ ≤ 1 := fun e s => (norm_cylRow_le hk M o P G HG l e s).trans hG
  have hΦz : ∀ e s, ΦF e (A.step ⟨0, by omega⟩ s) = ΦF e s :=
    fun e s => cylRow_step_zero hk M o P F HF l e hpad s
  have hΨz : ∀ e s, ΨG e (A.step ⟨0, by omega⟩ s) = ΨG e s :=
    fun e s => cylRow_step_zero hk M o P G HG l e hpad s
  have hrowex := fun e => row_progressions hk A (ΨG e) (hΨb e) (hΨz e)
  choose sR CR hsR hCR hrowb using hrowex
  set s' : ℕ → ℝ := fun e => min (sR e) (1 / 2) with hs'def
  have hs'pos : ∀ e, 0 < s' e := fun e => lt_min (hsR e) (by norm_num)
  have hs'le : ∀ e, s' e ≤ sR e := fun e => min_le_left _ _
  have hs'h : ∀ e, s' e ≤ 1 / 2 := fun e => min_le_right _ _
  have hrow' : ∀ e (W start step len : ℕ), 0 < step → (∀ m < len, start + step * m < k ^ W) →
      ‖∑ m ∈ Finset.range len,
        (A.lsdOutput hk (ΨG e) (start + step * m) - rowMean hk A (ΨG e) (start + step * m))‖ ≤
        CR e * ((k : ℝ) ^ W) ^ (1 - s' e) := by
    intro e W start step len hstep hlt
    refine (hrowb e W start step len hstep hlt).trans (mul_le_mul_of_nonneg_left ?_ (hCR e).le)
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_cast; omega))
    linarith [hs'le e]
  refine ⟨B₁, B₂, hB₂, ?_⟩
  -- eventual conditions
  have ev1 : ∀ᶠ N : ℕ in atTop, ((k ^ l : ℕ) : ℝ) * Cic * (N : ℝ) ^ (1 - γ') ≤ δ / 5 * N := by
    have := eventually_rpow_le (((k ^ l : ℕ) : ℝ) * Cic) 1 (δ / 5) γ' one_pos (by positivity) hγ'
    simpa only [one_mul] using this
  have ev2 : ∀ᶠ N : ℕ in atTop, ∀ e ∈ Finset.range L0,
      CR e * (((k * C₁ : ℕ) : ℝ) * N) ^ (1 - s' e) ≤
        δ ^ 2 / (20 * (k ^ T : ℕ) * B₂ * (k ^ l : ℕ)) * N := by
    rw [Filter.eventually_all_finset]
    intro e _
    exact eventually_rpow_le _ _ _ _ (by positivity) (by positivity) (hs'pos e)
  have ev3 : ∀ᶠ N : ℕ in atTop, L0 * k ^ (T + T) ≤ N := eventually_ge_atTop _
  have ev4 : ∀ᶠ N : ℕ in atTop,
      (2 * (HF + HG) + 2 * (k ^ l : ℕ) * (k ^ T : ℕ) : ℝ) ≤ κ / 2 * N := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      ((2 * (HF + HG) + 2 * (k ^ l : ℕ) * (k ^ T : ℕ) : ℝ) / (κ / 2))
    filter_upwards [this] with N hN
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < κ / 2)).1 hN
    linarith
  filter_upwards [ev1, ev2, ev3, ev4] with N h1 h2 h3 h4
  intro x y
  have hNL0 : L0 ≤ N := by
    have : L0 ≤ L0 * k ^ (T + T) := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    omega
  have hN1 : 1 ≤ N := le_trans hL0 hNL0
  obtain ⟨bx, hbx, hxw⟩ := hC₀ x (D * p * N + HF) (by nlinarith)
  obtain ⟨bY, hbY, hyw⟩ := hC₀ y (D * q * N + HG) (by nlinarith)
  exact centered_at P hk M o hpad hword D p q ha ha' F G hF hG ε κ δ hε hκ hεdef hκδ hκδ2
    HF HG l hHF hHG hclassF hclassG C₀ C' C₁ rfl
    (hC'def ▸ (cprime_bounds _ _ C₀ L0 HF HG).1) (hC'def ▸ (cprime_bounds _ _ C₀ L0 HF HG).2)
    γ' Cic hγ'1 hCic hIC' T hT B₂ rfl CR s' (fun e => (hCR e).le) hs'h hrow'
    N hN1 h3 h1 h2 h4 x y bx bY hbx hxw hbY hyw

/-- The finite-machine part of Lemma d:integral-pair: `AutomaticCenteredApproximation`
follows from the centred comparison d:integral-centering (`IntegralCentering`). Proved here:
the readout of cylinders through the composed-transition machine, the discarded classes,
the summation of d:integral-centering over the classes, the two-ends approximation `V'`
(`b:two-ends` via `Automata/TwoEndsApproximation.lean`), the cell sums of `G' − V`
(`b:aut-progressions` via `Automaton.automatic_progressions`), the linear occurrence bound
(`b:integer-conversion`), uniform approximation by cylinders and scaling. -/
theorem automaticCenteredApproximation_of (hI : IntegralCentering) :
    AutomaticCenteredApproximation := by
  intro P hne hprim k hk S _ _ M o hpad hword
  classical
  obtain ⟨p₀, hp₀⟩ := hI k hk (Reach M → Reach M) (transAut M.reachablePart)
  obtain ⟨C₀, hC₀⟩ := linear_occurrence P hk M o hpad hword
  refine ⟨p₀, fun D hD p q hp hq hp₀p hpq F G δ hδ => ?_⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hs : (1 : ℝ) ≤ ‖F‖ + 1 := by linarith [norm_nonneg F]
  have hu : (1 : ℝ) ≤ ‖G‖ + 1 := by linarith [norm_nonneg G]
  have hscale : ∀ H : C(P.OrbitClosure, ℂ), ‖(((‖H‖ + 1 : ℝ) : ℂ)⁻¹) • H‖ ≤ 1 := by
    intro H
    have hpos : (0 : ℝ) < ‖H‖ + 1 := by linarith [norm_nonneg H]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_le_iff₀ hpos]
    linarith
  exact centeredConclusion_of_scaled P D p q F G δ (‖F‖ + 1) (‖G‖ + 1) hs hu
    (centered_core P hk M o hpad hword D p q hD hp1 hpq (hp₀ D hD p q hp hq hp₀p hpq) C₀ hC₀
      _ _ (hscale F) (hscale G) _ (by positivity))

end

end GelfondSarnak.Morphic
