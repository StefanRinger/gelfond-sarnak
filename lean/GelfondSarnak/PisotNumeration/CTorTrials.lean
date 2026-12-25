import GelfondSarnak.PisotNumeration.CTorDom

/-!
# Separated trials: factorization (Paper, Lemma `c:separated-trials`, first two assertions)

Generic form for a torus `𝕋^ι` with an integer matrix `M` satisfying the domination property
of combined rows (`CTorDomHyp`, proved for `A` on `V` and on `V^m` in `CTorDom.lean`) and the
growth bound `‖kM^e‖ ≤ Cβ^e‖k‖` (`CTorGrowthHyp`):

* `ctorTor_trials_exact_gen`: exact Haar factorization for trigonometric polynomials at levels
  separated by a fixed gap;
* `ctorTor_trials_approx_gen`: for a probability measure with nonzero Fourier coefficients
  `≤ Q^{−5}` through `Q^η` (`Q = β^W`), error `≤ Q^{−4}` for trials at depths `≤ κW`, `κ < η`,
  after increasing the gap ("the expanded rows have norm `O(LQ^{κ}) ≤ Q^η`; increase `G` so that
  the product of the absolute Fourier norms is at most `Q`").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Domination of combined rows: rows of size `≤ B` at depths with gaps `≥ G₀(B)` have a vanishing
combined row only if they all vanish. -/
def CTorDomHyp (M : Matrix ι ι ℤ) : Prop :=
  ∀ B : ℕ, ∃ G₀ : ℕ, ∀ G : ℕ, G₀ ≤ G →
    ∀ (L : ℕ) (κ : Fin L → ι → ℤ) (e : Fin L → ℕ), (∀ j p, |κ j p| ≤ B) →
      (∀ i j : Fin L, i < j → e i + G ≤ e j) →
      ∑ j, vecMul (κ j) (M ^ e j) = 0 → ∀ j, κ j = 0

/-- Growth of rows: `|(kM^e)_p| ≤ C β^e B` when `|k_p| ≤ B`. -/
def CTorGrowthHyp (β : ℝ) (M : Matrix ι ι ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (k : ι → ℤ) (B : ℝ), (∀ p, |(k p : ℝ)| ≤ B) →
    ∀ p, |((vecMul k (M ^ e)) p : ℝ)| ≤ C * β ^ e * B

/-- Exponential growth beats linear growth. -/
theorem ctorTor_lin_le_exp {a : ℝ} (ha : 0 < a) (c₁ c₂ : ℝ) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → c₁ * W + c₂ ≤ Real.exp (a * W) := by
  obtain ⟨W₁, hW₁⟩ := exists_nat_ge (2 * (|c₁| + |c₂|) / a ^ 2 + 1)
  refine ⟨W₁, fun W hW => ?_⟩
  have hW' : (2 * (|c₁| + |c₂|) / a ^ 2 + 1 : ℝ) ≤ W := hW₁.trans (by exact_mod_cast hW)
  have hW1 : (1 : ℝ) ≤ W := by
    have : 0 ≤ 2 * (|c₁| + |c₂|) / a ^ 2 := by positivity
    linarith
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * W by positivity)
  have h2 : 2 * (|c₁| + |c₂|) ≤ a ^ 2 * W := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < a ^ 2)).1 (by linarith : 2 * (|c₁| + |c₂|) / a ^ 2 ≤ W)
    linarith
  have h3 : (|c₁| + |c₂|) * W ≤ (a * W) ^ 2 / 2 := by nlinarith
  have h4 : c₁ * W + c₂ ≤ (|c₁| + |c₂|) * W := by
    have := le_abs_self c₁
    have := le_abs_self c₂
    nlinarith [abs_nonneg c₁, abs_nonneg c₂]
  nlinarith [abs_nonneg c₁, abs_nonneg c₂]

omit [DecidableEq ι] in
/-- A uniform bound for the frequencies of finitely many finite sets of rows. -/
theorem ctorTor_freq_bound {s : ℕ} (S : Fin s → Finset (ι → ℤ)) :
    ∃ B : ℕ, ∀ i, ∀ k ∈ S i, ∀ p, |k p| ≤ B := by
  classical
  refine ⟨(Finset.univ.biUnion S).sup fun k => Finset.univ.sup fun p => (k p).natAbs,
    fun i k hk p => ?_⟩
  have h1 : (k p).natAbs ≤ Finset.univ.sup fun p => (k p).natAbs :=
    Finset.le_sup (f := fun p => (k p).natAbs) (Finset.mem_univ p)
  have h2 := Finset.le_sup (f := fun k : ι → ℤ => Finset.univ.sup fun p => (k p).natAbs)
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1.trans h2

/-- Paper: c:separated-trials, exact Haar factorization, generic form. -/
theorem ctorTor_trials_exact_gen (M : Matrix ι ι ℤ) (hdom : CTorDomHyp M) {s : ℕ}
    (P : Fin s → C(UnitAddTorus ι, ℂ)) (hP : ∀ i, IsCTorTrig (P i)) :
    ∃ G : ℕ, ∀ (L : ℕ) (σ : Fin L → Fin s) (e : Fin L → ℕ),
      (∀ i j : Fin L, i < j → e i + G ≤ e j) → ∀ τ : Fin L → UnitAddTorus ι,
        ∫ x, ∏ j, P (σ j) ((ctorEndo M)^[e j] x + τ j) = ∏ j, ∫ x, P (σ j) x := by
  classical
  choose S a h0 hrep using fun i => ctorTor_trig_repr (hP i)
  obtain ⟨B, hB⟩ := ctorTor_freq_bound S
  obtain ⟨G, hG⟩ := hdom B
  refine ⟨G, fun L σ e hgap τ => ?_⟩
  simp_rw [ctorEndo_iterate]
  have key := ctorTor_integral_prod_approx (volume : Measure (UnitAddTorus ι))
    (fun j => P (σ j)) (fun j => S (σ j)) (fun j => a (σ j)) (fun j x => hrep (σ j) x)
    (fun j => h0 (σ j)) (fun j => M ^ e j) τ le_rfl (by
      intro κ hκ hκ0
      rw [ctorTor_integral_mFourier, if_neg]
      · simp
      · intro hK
        apply hκ0
        funext j
        exact hG G le_rfl L κ e (fun j p => hB _ _ (Fintype.mem_piFinset.1 hκ j) p) hgap hK j)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at key
  rw [key]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show (fun x => P (σ j) x) = fun x => ∑ k ∈ S (σ j), a (σ j) k * mFourier k x from
    funext (hrep (σ j)), ctorTor_integral_trig _ _ (h0 _)]

/-- Paper: c:separated-trials, approximate laws, generic form. -/
theorem ctorTor_trials_approx_gen {β : ℝ} (hβ : 1 < β) (M : Matrix ι ι ℤ) (hdom : CTorDomHyp M)
    (hgr : CTorGrowthHyp β M) {s : ℕ} (P : Fin s → C(UnitAddTorus ι, ℂ))
    (hP : ∀ i, IsCTorTrig (P i)) {η κ : ℝ} (hκ : 0 < κ) (hκη : κ < η) :
    ∃ G W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ ν : Measure (UnitAddTorus ι), IsProbabilityMeasure ν →
      CTorFourierSmall ν (β ^ W) η →
      ∀ (L : ℕ) (σ : Fin L → Fin s) (e : Fin L → ℕ),
        (∀ i j : Fin L, i < j → e i + G ≤ e j) → (∀ j, (e j : ℝ) ≤ κ * W) →
        ∀ τ : Fin L → UnitAddTorus ι,
          ‖∫ x, ∏ j, P (σ j) ((ctorEndo M)^[e j] x + τ j) ∂ν - ∏ j, ∫ x, P (σ j) x‖ ≤
            ((β : ℝ) ^ W) ^ (-4 : ℝ) := by
  classical
  have hβ0 : 0 < β := by linarith
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  choose S a h0 hrep using fun i => ctorTor_trig_repr (hP i)
  obtain ⟨B, hB⟩ := ctorTor_freq_bound S
  obtain ⟨G₀, hG₀⟩ := hdom B
  obtain ⟨C, hC, hgrow⟩ := hgr
  -- the absolute Fourier norms
  set F : ℝ := 1 + ∑ i, ∑ k ∈ S i, ‖a i k‖ with hF
  have hF1 : 1 ≤ F := by
    have : 0 ≤ ∑ i, ∑ k ∈ S i, ‖a i k‖ := by positivity
    linarith
  have hFi : ∀ i, ∑ k ∈ S i, ‖a i k‖ ≤ F := by
    intro i
    have := Finset.single_le_sum (f := fun i => ∑ k ∈ S i, ‖a i k‖)
      (fun i _ => by positivity) (Finset.mem_univ i)
    linarith
  have hlogF : 0 ≤ Real.log F := Real.log_nonneg hF1
  set G₁ : ℕ := ⌈2 * κ * Real.log F / Real.log β⌉₊ + 1 with hG₁
  set G : ℕ := max G₀ G₁ with hGdef
  have hG1 : 1 ≤ G := le_max_of_le_right (by omega)
  have hGF : κ * Real.log F / G ≤ Real.log β / 2 := by
    have hGpos : (0 : ℝ) < G := by exact_mod_cast hG1
    have h1 : 2 * κ * Real.log F / Real.log β ≤ G := by
      have := Nat.le_ceil (2 * κ * Real.log F / Real.log β)
      have h2 : (G₁ : ℝ) ≤ G := by exact_mod_cast le_max_right G₀ G₁
      have h3 : (⌈2 * κ * Real.log F / Real.log β⌉₊ : ℝ) + 1 = G₁ := by
        rw [hG₁]; push_cast; ring
      linarith
    rw [div_le_iff₀ hlogβ] at h1
    rw [div_le_iff₀ hGpos]
    linarith
  -- size of the parameter `W`
  obtain ⟨W₁, hW₁⟩ := ctorTor_lin_le_exp (show 0 < (η - κ) * Real.log β by nlinarith)
    (κ * C * B) (C * B)
  obtain ⟨W₂, hW₂⟩ := exists_nat_ge (2 * Real.log F / Real.log β)
  refine ⟨G, max W₁ W₂, fun W hW ν hν hsmall L σ e hgap hdepth τ => ?_⟩
  have hW1 : W₁ ≤ W := le_of_max_le_left hW
  have hW2 : W₂ ≤ W := le_of_max_le_right hW
  set Q : ℝ := β ^ W with hQ
  have hQ0 : 0 < Q := pow_pos hβ0 _
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ.le
  have hlogQ : Real.log Q = W * Real.log β := by rw [hQ, Real.log_pow]
  -- the number of trials
  have hL : (L : ℝ) ≤ κ * W / G + 1 := by
    rcases Nat.eq_zero_or_pos L with hL0 | hLpos
    · rw [hL0]; push_cast; positivity
    · have hlin := ctorTor_gap_linear e (fun i j hij => (by
        have := hgap i j hij; have : G₀ ≤ G := le_max_left _ _; omega :
          e i + G ≤ e j)) (L - 1) (by omega)
      have hd := hdepth ⟨L - 1, by omega⟩
      have hGpos : (0 : ℝ) < G := by exact_mod_cast hG1
      have : (G : ℝ) * ((L - 1 : ℕ) : ℝ) ≤ κ * W := by
        have : ((G * (L - 1) : ℕ) : ℝ) ≤ (e ⟨L - 1, by omega⟩ : ℝ) := by exact_mod_cast hlin
        push_cast at this ⊢
        linarith
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      have : (L : ℝ) - 1 ≤ κ * W / G := by rw [le_div_iff₀ hGpos]; linarith
      linarith
  have hLκ : (L : ℝ) ≤ κ * W + 1 := by
    have hGpos : (1 : ℝ) ≤ G := by exact_mod_cast hG1
    have : κ * W / G ≤ κ * W := div_le_self (by positivity) hGpos
    linarith
  -- the product of the Fourier norms is at most `Q`
  have hprodF : ∏ j, ∑ k ∈ S (σ j), ‖a (σ j) k‖ ≤ Q := by
    have h1 : ∏ j, ∑ k ∈ S (σ j), ‖a (σ j) k‖ ≤ F ^ L := by
      rw [← Fin.prod_const]
      exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => hFi _
    refine h1.trans ?_
    rw [← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < F) L), ← Real.exp_log hQ0, Real.log_pow,
      hlogQ]
    apply Real.exp_le_exp.2
    have h3 : Real.log F ≤ W * Real.log β / 2 := by
      have h2 : 2 * Real.log F / Real.log β ≤ W := hW₂.trans (by exact_mod_cast hW2)
      rw [div_le_iff₀ hlogβ] at h2
      linarith
    have h4 : (L : ℝ) * Real.log F ≤ (κ * W / G + 1) * Real.log F :=
      mul_le_mul_of_nonneg_right hL hlogF
    have h5 : κ * W / G * Real.log F ≤ W * Real.log β / 2 := by
      have : κ * W / G * Real.log F = W * (κ * Real.log F / G) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hGF (show (0 : ℝ) ≤ W by positivity)
      linarith
    linarith
  -- the combined rows are nonzero and of size at most `Q^η`
  simp_rw [ctorEndo_iterate]
  have key := ctorTor_integral_prod_approx ν (fun j => P (σ j)) (fun j => S (σ j))
    (fun j => a (σ j)) (fun j x => hrep (σ j) x) (fun j => h0 (σ j)) (fun j => M ^ e j) τ
    (show 0 ≤ Q ^ (-5 : ℝ) by positivity) (by
      intro κ' hκ' hκ'0
      have hκB : ∀ j p, |κ' j p| ≤ B := fun j p => hB _ _ (Fintype.mem_piFinset.1 hκ' j) p
      apply hsmall
      · intro hK
        apply hκ'0
        funext j
        exact hG₀ G (le_max_left _ _) L κ' e hκB hgap hK j
      · rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro p
        rw [Int.norm_eq_abs, Finset.sum_apply]
        push_cast
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin L)),
            |((vecMul (κ' j) (M ^ e j)) p : ℝ)| ≤ C * Q ^ κ * B := by
          intro j _
          refine (hgrow (e j) (κ' j) B (fun p => by exact_mod_cast hκB j p) p).trans ?_
          have : (β : ℝ) ^ e j ≤ Q ^ κ := by
            rw [hQ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
            exact Real.rpow_le_rpow_of_exponent_le hβ.le (by linarith [hdepth j])
          have hB0 : (0 : ℝ) ≤ B := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC.le) hB0
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hexp := hW₁ W hW1
        have hQη : Q ^ η = Q ^ κ * Real.exp ((η - κ) * Real.log β * W) := by
          rw [show η = κ + (η - κ) by ring, Real.rpow_add hQ0, Real.rpow_def_of_pos hQ0 (η - κ),
            hlogQ]
          congr 2
          ring
        rw [hQη]
        have hQκ : 0 ≤ Q ^ κ := by positivity
        have hB0 : (0 : ℝ) ≤ B := by positivity
        calc (L : ℝ) * (C * Q ^ κ * B) ≤ (κ * W + 1) * (C * Q ^ κ * B) :=
              mul_le_mul_of_nonneg_right hLκ (by positivity)
          _ = Q ^ κ * (κ * C * B * W + C * B) := by ring
          _ ≤ Q ^ κ * Real.exp ((η - κ) * Real.log β * W) :=
              mul_le_mul_of_nonneg_left hexp hQκ)
  have hint : ∀ j, ∫ x, P (σ j) x = a (σ j) 0 := fun j => by
    rw [show (fun x => P (σ j) x) = fun x => ∑ k ∈ S (σ j), a (σ j) k * mFourier k x from
      funext (hrep (σ j)), ctorTor_integral_trig _ _ (h0 _)]
  simp_rw [hint]
  refine key.trans ?_
  calc Q ^ (-5 : ℝ) * ∏ j, ∑ k ∈ S (σ j), ‖a (σ j) k‖ ≤ Q ^ (-5 : ℝ) * Q :=
        mul_le_mul_of_nonneg_left hprodF (by positivity)
    _ = Q ^ (-4 : ℝ) := by
        rw [show (-4 : ℝ) = -5 + 1 by norm_num, Real.rpow_add hQ0, Real.rpow_one]

end GelfondSarnak.PisotNumeration
