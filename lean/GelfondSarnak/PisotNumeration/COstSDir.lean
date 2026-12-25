import GelfondSarnak.PisotNumeration.COstSRootII
import GelfondSarnak.PisotNumeration.COstTorus
import GelfondSarnak.PisotNumeration.COstLPrep

/-!
# Ostrowski sampling: the finite family of direction forms (test 3)

Paper, proof of Proposition `c:ostrowski-sampling`: "Each slope expression is
`u ∑_i a_iR_i^*(y)` for a nonzero array of norm at most `N^3`. For the third family,
\eqref{c:ostrowski-dual} gives `|k·l_{h_r}| ≫ Q^{100}Q^{−30} = Q^{70}`, so addition of
`|l| ≤ Q^{30}` cannot cancel it even in the same group. For the other families nonvanishing is
immediate from separate groups."

The three families of `DirTests` (c:ostrowski-directions) are indexed by
`τ = (r, i, k, l) ∈ ℕ × Fin n_g × ℤ² × ℤ` with the form
`Pi.single i p + Pi.single g l`, `p = k₀` for `r = 0` and `p = k·l_{h_r}` for `r ≥ 100`:

* `costsForm`, `costsDirIdx` (the nonzero forms of the index box);
* `costs_dir_of_forms`: if every form has `‖∑_i f_i v_i‖ ≥ Q^{−3000}`, `DirTests` holds;
* `costs_dirIdx_card`: at most `27 n_g (H+1) Q^{1800}` forms;
* `costs_dirIdx_size`: entries at most `3(A+1) Q^{H+600}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- The integral box `[−⌊X⌋, ⌊X⌋]²`. -/
def costsBox (X : ℝ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(⌊X⌋₊ : ℤ)) ⌊X⌋₊)

/-- The interval `[−⌊X⌋, ⌊X⌋]`. -/
def costsIcc (X : ℝ) : Finset ℤ := Finset.Icc (-(⌊X⌋₊ : ℤ)) ⌊X⌋₊

/-- The form of the index `τ = (r, i, k, l)`. -/
def costsForm (a : ℕ → ℕ) (Q : ℝ) {ng : ℕ} (g : Fin ng)
    (τ : ℕ × Fin ng × (Fin 2 → ℤ) × ℤ) : Fin ng → ℤ :=
  Pi.single τ.2.1 (if τ.1 = 0 then τ.2.2.1 0 else τ.2.2.1 ⬝ᵥ lInt a (costcFirst a (Q ^ τ.1))) +
    Pi.single g τ.2.2.2

open Classical in
/-- The nonzero forms of the three families. -/
def costsDirIdx (a : ℕ → ℕ) (Q : ℝ) (H : ℕ) {ng : ℕ} (g : Fin ng) :
    Finset (ℕ × Fin ng × (Fin 2 → ℤ) × ℤ) :=
  (({0} ×ˢ (univ ×ˢ (costsBox (Q ^ (600 : ℝ)) ×ˢ costsIcc (Q ^ (600 : ℝ))))) ∪
    (Icc 100 H ×ˢ (univ ×ˢ (costsBox (Q ^ (30 : ℝ)) ×ˢ costsIcc (Q ^ (30 : ℝ)))))).filter
    (fun τ => costsForm a Q g τ ≠ 0)

theorem costs_mem_icc {X : ℝ} {l : ℤ} (hl : |(l : ℝ)| ≤ X) : l ∈ costsIcc X := by
  have h := csmp3_mem_box (n := 1) (X := X) (k := fun _ => l) (fun _ => hl)
  rw [Fintype.mem_piFinset] at h
  exact h 0

theorem costs_icc_abs {X : ℝ} (hX : 0 ≤ X) {l : ℤ} (hl : l ∈ costsIcc X) : |(l : ℝ)| ≤ X := by
  have h := csmp3_box_coord (n := 1) (X := X) hX (k := fun _ => l)
    (by rw [Fintype.mem_piFinset]; exact fun _ => hl) 0
  exact h

theorem costs_icc_card {X : ℝ} (hX : 1 ≤ X) : ((costsIcc X).card : ℝ) ≤ 3 * X := by
  have h := csmp3_box_card (n := 1) hX
  have he : (Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-(⌊X⌋₊ : ℤ)) ⌊X⌋₊)).card =
      (costsIcc X).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    rfl
  rw [he, pow_one] at h
  exact h

/-- The value of a form: `∑_i (p δ_{i i₀} + l δ_{i g}) v_i = p v_{i₀} + l v_g`. -/
theorem costs_form_val {ng : ℕ} (i₀ g : Fin ng) (p l : ℤ) (v : Fin ng → ℝ) :
    ∑ i, (((Pi.single i₀ p + Pi.single g l : Fin ng → ℤ) i : ℤ) : ℝ) * v i =
      p * v i₀ + l * v g := by
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i₀ (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp)
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  · rw [Finset.sum_eq_single g (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp)
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]

/-- `|k · l_h| ≤ 2‖k‖ q_h`. -/
theorem costs_kl_abs (hb : Bounded a A) (h : ℕ) (k : Fin 2 → ℤ) :
    |((k ⬝ᵥ lInt a h : ℤ) : ℝ)| ≤ 2 * ‖k‖ * q a h := by
  have hl0 := costl_lvec_le hb h 0
  have hl1 := costl_lvec_le hb h 1
  rw [costl_lvec_int] at hl0 hl1
  have hk0 := cost_abs_le_norm k 0
  have hk1 := cost_abs_le_norm k 1
  simp only [dotProduct, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  calc |(k 0 : ℝ) * (lInt a h 0 : ℝ) + (k 1 : ℝ) * (lInt a h 1 : ℝ)|
      ≤ |(k 0 : ℝ)| * |(lInt a h 0 : ℝ)| + |(k 1 : ℝ)| * |(lInt a h 1 : ℝ)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖k‖ * q a h + ‖k‖ * q a h := by
        gcongr
    _ = 2 * ‖k‖ * q a h := by ring

/-- Paper: c:ostrowski-sampling. The direction tests follow from the forms. -/
theorem costs_dir_of_forms (hb : Bounded a A) {Q : ℝ} (hQ : 1 < Q)
    (hQA : 8 * ((A : ℝ) + 1) * Q ^ (60 : ℝ) < Q ^ (100 : ℝ)) (H : ℕ) {ng : ℕ}
    (v : Fin ng → ℝ) (g : Fin ng)
    (hf : ∀ τ ∈ costsDirIdx a Q H g,
      Q ^ (-3000 : ℝ) ≤ distZ (∑ i, ((costsForm a Q g τ i : ℤ) : ℝ) * v i)) :
    DirTests a Q H v g := by
  classical
  have hQ0 : 0 < Q := by linarith
  refine ⟨fun i k hk hkQ => ?_, fun i hig k l hk hkQ hl hlQ => ?_,
    fun r hr hrH i k l hk hkQ hlQ => ?_⟩
  · have hmem : ((0 : ℕ), i, ![k, 0], (0 : ℤ)) ∈ costsDirIdx a Q H g := by
      unfold costsDirIdx
      rw [Finset.mem_filter, Finset.mem_union]
      refine ⟨Or.inl ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, true_and]
        refine ⟨csmp3_mem_box (fun m => ?_), costs_mem_icc (by simp; positivity)⟩
        fin_cases m
        · simpa using hkQ
        · simp; positivity
      · intro h0
        have := congrFun h0 i
        simp [costsForm] at this
        exact hk this
    have h := hf _ hmem
    rw [show costsForm a Q g ((0 : ℕ), i, ![k, 0], (0 : ℤ)) = Pi.single i k + Pi.single g 0 by
      simp [costsForm], costs_form_val] at h
    simpa using h
  · have hmem : ((0 : ℕ), i, ![k, 0], l) ∈ costsDirIdx a Q H g := by
      unfold costsDirIdx
      rw [Finset.mem_filter, Finset.mem_union]
      refine ⟨Or.inl ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, true_and]
        refine ⟨csmp3_mem_box (fun m => ?_), costs_mem_icc hlQ⟩
        fin_cases m
        · simpa using hkQ
        · simp; positivity
      · intro h0
        have := congrFun h0 i
        simp [costsForm, hig] at this
        exact hk this
    have h := hf _ hmem
    rw [show costsForm a Q g ((0 : ℕ), i, ![k, 0], l) = Pi.single i k + Pi.single g l by
      simp [costsForm], costs_form_val] at h
    exact h
  · -- the third family
    have hr0 : r ≠ 0 := by omega
    have hQr : 1 < Q ^ (r : ℕ) := one_lt_pow₀ hQ hr0
    obtain ⟨-, hqlo, -⟩ := costl_first_bounds hb hQr
    have hQ100 : Q ^ (100 : ℝ) ≤ Q ^ (r : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hQ.le (by exact_mod_cast hr)
    have hk1 := cost_norm_ge_one hk
    have hQ30 : Q ^ (30 : ℝ) < Q ^ (100 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hQ (by norm_num)
    have hkq : ‖k‖ < q a (costcFirst a (Q ^ r)) := by linarith
    obtain ⟨hne, -, hlow⟩ := cost_dual hb _ k hk hkq
    set p : ℤ := k ⬝ᵥ lInt a (costcFirst a (Q ^ r)) with hp
    -- `|p| > Q^{30} ≥ |l|`
    have hpbig : Q ^ (30 : ℝ) < |(p : ℝ)| := by
      have hq := (q a (costcFirst a (Q ^ r)) : ℝ)
      have h1 : 1 / (8 * ((A : ℝ) + 1)) * q a (costcFirst a (Q ^ r)) / ‖k‖ ≥
          1 / (8 * ((A : ℝ) + 1)) * Q ^ (100 : ℝ) / Q ^ (30 : ℝ) := by
        gcongr
        linarith
      have h2 : Q ^ (30 : ℝ) < 1 / (8 * ((A : ℝ) + 1)) * Q ^ (100 : ℝ) / Q ^ (30 : ℝ) := by
        rw [lt_div_iff₀ (by positivity)]
        have h60 : Q ^ (30 : ℝ) * Q ^ (30 : ℝ) = Q ^ (60 : ℝ) := by
          rw [← Real.rpow_add hQ0]; norm_num
        rw [h60]
        rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)]
        linarith
      linarith
    have hmem : (r, i, k, l) ∈ costsDirIdx a Q H g := by
      unfold costsDirIdx
      rw [Finset.mem_filter, Finset.mem_union]
      refine ⟨Or.inr ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and]
        refine ⟨⟨hr, hrH⟩, csmp3_mem_box (fun m => (cost_abs_le_norm k m).trans hkQ),
          costs_mem_icc hlQ⟩
      · intro h0
        have := congrFun h0 i
        simp only [costsForm, if_neg hr0, Pi.add_apply, Pi.zero_apply] at this
        rw [← hp] at this
        by_cases hig : i = g
        · subst hig
          rw [Pi.single_eq_same, Pi.single_eq_same] at this
          have h3 : (p : ℝ) = -l := by
            have : ((p + l : ℤ) : ℝ) = 0 := by rw [this]; simp
            push_cast at this; linarith
          rw [h3, abs_neg] at hpbig
          linarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hig, add_zero] at this
          exact hne this
    have h := hf _ hmem
    rw [show costsForm a Q g (r, i, k, l) = Pi.single i p + Pi.single g l by
      simp [costsForm, hr0, hp], costs_form_val] at h
    exact h

/-- Paper: c:ostrowski-sampling. The number of forms. -/
theorem costs_dirIdx_card {Q : ℝ} (hQ : 1 ≤ Q) (H : ℕ) {ng : ℕ} (g : Fin ng) :
    ((costsDirIdx a Q H g).card : ℝ) ≤ 27 * ng * (H + 1) * Q ^ (1800 : ℝ) := by
  classical
  have h600 : 1 ≤ Q ^ (600 : ℝ) := Real.one_le_rpow hQ (by norm_num)
  have h30 : 1 ≤ Q ^ (30 : ℝ) := Real.one_le_rpow hQ (by norm_num)
  have hQ0 : 0 < Q := by linarith
  refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    Nat.card_Icc, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hb1 := csmp3_box_card (n := 2) h600
  have hi1 := costs_icc_card h600
  have hb2 := csmp3_box_card (n := 2) h30
  have hi2 := costs_icc_card h30
  change ((costsBox (Q ^ (600 : ℝ))).card : ℝ) ≤ _ at hb1
  change ((costsBox (Q ^ (30 : ℝ))).card : ℝ) ≤ _ at hb2
  have hH : ((H + 1 - 100 : ℕ) : ℝ) ≤ H := by exact_mod_cast (by omega)
  have e1 : (3 * Q ^ (600 : ℝ)) ^ 2 * (3 * Q ^ (600 : ℝ)) = 27 * Q ^ (1800 : ℝ) := by
    rw [show (1800 : ℝ) = 600 + 600 + 600 by norm_num, Real.rpow_add hQ0, Real.rpow_add hQ0]
    ring
  have e2 : (3 * Q ^ (30 : ℝ)) ^ 2 * (3 * Q ^ (30 : ℝ)) ≤ 27 * Q ^ (1800 : ℝ) := by
    have : Q ^ (30 : ℝ) * Q ^ (30 : ℝ) * Q ^ (30 : ℝ) ≤ Q ^ (1800 : ℝ) := by
      rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]
      exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
    nlinarith
  have hng : (0 : ℝ) ≤ ng := Nat.cast_nonneg _
  have hQ18 : (0 : ℝ) ≤ Q ^ (1800 : ℝ) := by positivity
  calc (1 : ℝ) * (ng * ((costsBox (Q ^ (600 : ℝ))).card * (costsIcc (Q ^ (600 : ℝ))).card)) +
        ((H + 1 - 100 : ℕ) : ℝ) * (ng * ((costsBox (Q ^ (30 : ℝ))).card *
          (costsIcc (Q ^ (30 : ℝ))).card))
      ≤ 1 * (ng * ((3 * Q ^ (600 : ℝ)) ^ 2 * (3 * Q ^ (600 : ℝ)))) +
          H * (ng * ((3 * Q ^ (30 : ℝ)) ^ 2 * (3 * Q ^ (30 : ℝ)))) := by
        gcongr
    _ ≤ 1 * (ng * (27 * Q ^ (1800 : ℝ))) + H * (ng * (27 * Q ^ (1800 : ℝ))) := by
        rw [e1]; gcongr
    _ = 27 * ng * (H + 1) * Q ^ (1800 : ℝ) := by ring

/-- Paper: c:ostrowski-sampling. The entries of the forms are at most
`3(A+1)Q^{H+600}`. -/
theorem costs_dirIdx_size (hb : Bounded a A) {Q : ℝ} (hQ : 1 < Q) (H : ℕ) {ng : ℕ}
    (g : Fin ng) (τ : ℕ × Fin ng × (Fin 2 → ℤ) × ℤ) (hτ : τ ∈ costsDirIdx a Q H g)
    (i : Fin ng) : |((costsForm a Q g τ i : ℤ) : ℝ)| ≤ 3 * ((A : ℝ) + 1) * Q ^ ((H : ℝ) + 600) := by
  classical
  have hQ0 : 0 < Q := by linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have : (0 : ℝ) ≤ A := Nat.cast_nonneg _; linarith
  obtain ⟨r, i₀, k, l⟩ := τ
  unfold costsDirIdx at hτ
  rw [Finset.mem_filter, Finset.mem_union] at hτ
  have hsplit : ∀ p : ℤ, |((((Pi.single i₀ p + Pi.single g l : Fin ng → ℤ) i : ℤ)) : ℝ)| ≤
      |(p : ℝ)| + |(l : ℝ)| := by
    intro p
    simp only [Pi.add_apply, Int.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h : i = i₀
      · subst h; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]; simp
    · by_cases h : i = g
      · subst h; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]; simp
  have hQH : Q ^ (600 : ℝ) ≤ Q ^ ((H : ℝ) + 600) :=
    Real.rpow_le_rpow_of_exponent_le hQ.le (by have : (0 : ℝ) ≤ H := Nat.cast_nonneg _; linarith)
  rcases hτ.1 with h1 | h1
  · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, true_and] at h1
    obtain ⟨rfl, hk, hl⟩ := h1
    have hk0 := csmp3_box_coord (by positivity) hk 0
    have hl0 := costs_icc_abs (by positivity) hl
    rw [show costsForm a Q g (0, i₀, k, l) = Pi.single i₀ (k 0) + Pi.single g l by
      simp only [costsForm, ↓reduceIte]]
    refine (hsplit (k 0)).trans ?_
    have hQp : 0 ≤ Q ^ ((H : ℝ) + 600) := by positivity
    have h3 : 2 * Q ^ ((H : ℝ) + 600) ≤ 3 * ((A : ℝ) + 1) * Q ^ ((H : ℝ) + 600) := by
      nlinarith
    linarith
  · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and] at h1
    obtain ⟨⟨hr1, hrH⟩, hk, hl⟩ := h1
    have hr0 : r ≠ 0 := by omega
    have hkn : ‖k‖ ≤ Q ^ (30 : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => ?_
      rw [Int.norm_eq_abs]
      exact csmp3_box_coord (by positivity) hk m
    have hl0 := costs_icc_abs (by positivity) hl
    have hQr : 1 < Q ^ (r : ℕ) := one_lt_pow₀ hQ hr0
    obtain ⟨-, -, hqhi⟩ := costl_first_bounds hb hQr
    have hQrH : Q ^ (r : ℕ) ≤ Q ^ (H : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hQ.le (by exact_mod_cast hrH)
    have hkl := costs_kl_abs hb (costcFirst a (Q ^ r)) k
    have he : Q ^ (30 : ℝ) * Q ^ (H : ℝ) ≤ Q ^ ((H : ℝ) + 600) := by
      rw [← Real.rpow_add hQ0]
      exact Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith)
    have h30 : Q ^ (30 : ℝ) ≤ Q ^ ((H : ℝ) + 600) :=
      Real.rpow_le_rpow_of_exponent_le hQ.le (by have : (0 : ℝ) ≤ H := Nat.cast_nonneg _; linarith)
    rw [show costsForm a Q g (r, i₀, k, l) = Pi.single i₀ (k ⬝ᵥ lInt a (costcFirst a (Q ^ r))) +
      Pi.single g l by simp only [costsForm, if_neg hr0]]
    refine (hsplit _).trans ?_
    have hq0 : (0 : ℝ) ≤ q a (costcFirst a (Q ^ r)) := Nat.cast_nonneg _
    have hp : |((k ⬝ᵥ lInt a (costcFirst a (Q ^ r)) : ℤ) : ℝ)| ≤
        2 * ((A : ℝ) + 1) * Q ^ ((H : ℝ) + 600) := by
      refine hkl.trans ?_
      calc 2 * ‖k‖ * (q a (costcFirst a (Q ^ r)) : ℝ)
          ≤ 2 * Q ^ (30 : ℝ) * (((A : ℝ) + 1) * Q ^ (H : ℝ)) := by
            gcongr
            exact hqhi.trans (mul_le_mul_of_nonneg_left hQrH (by positivity))
        _ = 2 * ((A : ℝ) + 1) * (Q ^ (30 : ℝ) * Q ^ (H : ℝ)) := by ring
        _ ≤ 2 * ((A : ℝ) + 1) * Q ^ ((H : ℝ) + 600) := by gcongr
    have hQp : 0 ≤ Q ^ ((H : ℝ) + 600) := by positivity
    have h4 : Q ^ ((H : ℝ) + 600) ≤ ((A : ℝ) + 1) * Q ^ ((H : ℝ) + 600) :=
      le_mul_of_one_le_left hQp hA1
    linarith

end GelfondSarnak.PisotNumeration.COst
