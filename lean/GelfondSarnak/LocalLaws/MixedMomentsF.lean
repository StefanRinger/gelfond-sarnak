import GelfondSarnak.LocalLaws.MixedMomentsE

/-!
# Mixed laws: the modes as input of Lemma `cllt:sparse`

Paper, Lemma `cllt:jointmom`, proof: "For all other nonzero modes bound the arithmetic mean by
one and use Lemma `cllt:sparse`, with the absolute Fourier weights multiplied by `|a₁|` or
`|a₂|`." and Section `cllt:jointcentral`: "Both bounds fit the mass assumption of Lemma
`cllt:sparse` for large `X`."

* `mixedIdx_admissible`: every mode of the index set is admissible (heights in `[w, L-w]`,
  coefficients as in eq. `cllt:jointmodes` with `2K ≤ D₁`);
* `mixedIdx_level_mass`: the mass per height is at most the absolute Fourier sums;
* `mixed_near_le`: the near-cancellation sum over index lists is the near weight of the modes,
  hence bounded by `cllt:sparse`;
* `mixed_crit`: the zero-mode criterion for lists (`ℤ[φ] ∩ ℚ = ℤ`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

/-! ### Admissibility -/

theorem mixedIdx_admissible (q : ℕ) (η L : ℝ) (K : ℕ) (hKD : 2 * K ≤ mixedD1 L) {x : MixedIdx}
    (hx : x ∈ mixedIdxSet (zeckRetained η L) (ordRetained q η L) K) :
    (mixedIdxMode x).Admissible q η L := by
  rcases mixedIdxSet_mem hx with ⟨h, k, rfl, hh, hk, hkK⟩ | ⟨j, c, rfl, hj, hc, hcK⟩
  · obtain ⟨-, h1, h2⟩ := mixed_zeckRetained_mem hh
    refine ⟨h1, h2, ?_⟩
    simp only [mixedIdxMode, zeckMode, MixedMode.CoeffOK]
    have hD : (2 * K : ℤ) ≤ (mixedD1 L : ℤ) := by exact_mod_cast hKD
    have ha : |(-1 : ℤ) ^ h * (k 0 - k 1)| ≤ 2 * K := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have := abs_sub (k 0) (k 1)
      linarith [hkK 0, hkK 1]
    have hb : |(-1 : ℤ) ^ h * k 0| ≤ K := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hkK 0
    refine ⟨?_, max_le (ha.trans hD) (hb.trans (by omega))⟩
    by_contra hcon
    push Not at hcon
    have h0 : |(-1 : ℤ) ^ h * (k 0 - k 1)| = 0 := le_antisymm ((le_max_left _ _).trans hcon) (abs_nonneg _)
    have h0' : |(-1 : ℤ) ^ h * k 0| = 0 := le_antisymm ((le_max_right _ _).trans hcon) (abs_nonneg _)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_eq_zero] at h0 h0'
    apply hk; funext m; fin_cases m
    · exact h0'
    · show k 1 = 0; linarith
  · obtain ⟨-, h1, h2⟩ := mixed_ordRetained_mem hj
    refine ⟨h1, h2, ?_⟩
    simp only [mixedIdxMode, MixedMode.CoeffOK]
    exact ⟨Int.one_le_abs hc, hcK.trans (by exact_mod_cast (by omega : K ≤ mixedD1 L))⟩

/-! ### The mass per height -/

theorem mixedIdxCoeff_norm_zeck (q K : ℕ) (a₁ a₂ : ℝ) (ha₁ : |a₁| ≤ 1) (h : ℕ) (k : Fin 2 → ℤ) :
    ‖mixedIdxCoeff q K a₁ a₂ (.inl (h, k))‖ ≤ ‖mFourierCoeff (mixedZeckRd h) k‖ := by
  simp only [mixedIdxCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fejerWeight_nonneg K k)]
  have h1 := fejerWeight_le_one K k
  have h2 := norm_nonneg (mFourierCoeff (mixedZeckRd h) k)
  have h3 := abs_nonneg a₁
  have h4 := fejerWeight_nonneg K k
  calc |a₁| * (fejerWeight K k * ‖mFourierCoeff (mixedZeckRd h) k‖)
      ≤ 1 * (1 * ‖mFourierCoeff (mixedZeckRd h) k‖) := by gcongr
    _ = _ := by ring

theorem mixedIdxCoeff_norm_ord (q K : ℕ) (a₁ a₂ : ℝ) (ha₂ : |a₂| ≤ 1) (j : ℕ) (c : ℤ) :
    ‖mixedIdxCoeff q K a₁ a₂ (.inr (j, c))‖ ≤
      q * ‖mFourierCoeff (mixedOrdRd q) (fun _ => c)‖ := by
  simp only [mixedIdxCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    abs_of_nonneg (fejerWeight_nonneg K (fun _ : Fin 1 => c))]
  have h1 := fejerWeight_le_one K (fun _ : Fin 1 => c)
  have h2 := norm_nonneg (mFourierCoeff (mixedOrdRd q) (fun _ => c))
  have h3 := abs_nonneg a₂
  have h4 := fejerWeight_nonneg K (fun _ : Fin 1 => c)
  calc |a₂| * q * (fejerWeight K (fun _ : Fin 1 => c) * ‖mFourierCoeff (mixedOrdRd q) (fun _ => c)‖)
      ≤ 1 * q * (1 * ‖mFourierCoeff (mixedOrdRd q) (fun _ => c)‖) := by gcongr
    _ = _ := by ring

open Classical in
/-- Paper: "At each height attach [...] weights to its modes, of total mass at most
`(log L)^{10}`": the absolute Fourier weights of one retained digit. -/
theorem mixedIdx_level_mass (q : ℕ) (hq : 1 ≤ q) (η L : ℝ) (K : ℕ) (a₁ a₂ : ℝ)
    (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (Mass : ℝ)
    (hMz : 8 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (4 * K + 3))) ^ 2) ≤ Mass)
    (hMo : q * (4 * (1 + Real.log (K + 1))) ≤ Mass) (hM0 : 0 ≤ Mass) (ℓ : Bool × ℕ) :
    ∑ x ∈ (mixedIdxSet (zeckRetained η L) (ordRetained q η L) K).filter
        (fun x => (mixedIdxMode x).level = ℓ), ‖mixedIdxCoeff q K a₁ a₂ x‖ ≤ Mass := by
  rw [Finset.sum_filter]
  unfold mixedIdxSet
  rw [Finset.sum_disjSum, Finset.sum_product, Finset.sum_product]
  obtain ⟨bb, n0⟩ := ℓ
  cases bb
  · have h2 : ∑ j ∈ ordRetained q η L, ∑ c ∈ (Finset.Icc (-(K : ℤ)) K).erase 0,
        (if (mixedIdxMode (.inr (j, c))).level = (false, n0) then
          ‖mixedIdxCoeff q K a₁ a₂ (.inr (j, c))‖ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => by
        simp [mixedIdxMode, MixedMode.level]
    rw [h2, add_zero]
    have h1 : ∀ h ∈ zeckRetained η L, ∑ k ∈ (torusBox (ι := Fin 2) K).erase 0,
        (if (mixedIdxMode (.inl (h, k))).level = (false, n0) then
          ‖mixedIdxCoeff q K a₁ a₂ (.inl (h, k))‖ else 0) =
        if h = n0 then ∑ k ∈ (torusBox (ι := Fin 2) K).erase 0,
          ‖mixedIdxCoeff q K a₁ a₂ (.inl (h, k))‖ else 0 := by
      intro h _
      by_cases hh : h = n0
      · rw [if_pos hh]
        exact Finset.sum_congr rfl fun k _ => by simp [mixedIdxMode, zeckMode, MixedMode.level, hh]
      · rw [if_neg hh]
        exact Finset.sum_eq_zero fun k _ => by simp [mixedIdxMode, zeckMode, MixedMode.level, hh]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    split_ifs with hn
    · calc ∑ k ∈ (torusBox (ι := Fin 2) K).erase 0, ‖mixedIdxCoeff q K a₁ a₂ (.inl (n0, k))‖
          ≤ ∑ k ∈ torusBox (ι := Fin 2) K, ‖mFourierCoeff (mixedZeckRd n0) k‖ :=
            (Finset.sum_le_sum fun k _ => mixedIdxCoeff_norm_zeck q K a₁ a₂ ha₁ n0 k).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ => norm_nonneg _)
        _ ≤ _ := (mixed_zeck_mass (n0 - 2) (by have := hZh n0 hn; omega) K).trans hMz
    · exact hM0
  · have h1 : ∑ h ∈ zeckRetained η L, ∑ k ∈ (torusBox (ι := Fin 2) K).erase 0,
        (if (mixedIdxMode (.inl (h, k))).level = (true, n0) then
          ‖mixedIdxCoeff q K a₁ a₂ (.inl (h, k))‖ else 0) = 0 :=
      Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun k _ => by
        simp [mixedIdxMode, zeckMode, MixedMode.level]
    rw [h1, zero_add]
    have h2 : ∀ j ∈ ordRetained q η L, ∑ c ∈ (Finset.Icc (-(K : ℤ)) K).erase 0,
        (if (mixedIdxMode (.inr (j, c))).level = (true, n0) then
          ‖mixedIdxCoeff q K a₁ a₂ (.inr (j, c))‖ else 0) =
        if j = n0 then ∑ c ∈ (Finset.Icc (-(K : ℤ)) K).erase 0,
          ‖mixedIdxCoeff q K a₁ a₂ (.inr (j, c))‖ else 0 := by
      intro j _
      by_cases hj : j = n0
      · rw [if_pos hj]
        exact Finset.sum_congr rfl fun c _ => by simp [mixedIdxMode, MixedMode.level, hj]
      · rw [if_neg hj]
        exact Finset.sum_eq_zero fun c _ => by simp [mixedIdxMode, MixedMode.level, hj]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    split_ifs with hn
    · calc ∑ c ∈ (Finset.Icc (-(K : ℤ)) K).erase 0, ‖mixedIdxCoeff q K a₁ a₂ (.inr (n0, c))‖
          ≤ ∑ c ∈ Finset.Icc (-(K : ℤ)) K, q * ‖mFourierCoeff (mixedOrdRd q) (fun _ => c)‖ :=
            (Finset.sum_le_sum fun c _ => mixedIdxCoeff_norm_ord q K a₁ a₂ ha₂ n0 c).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ => by positivity)
        _ = q * ∑ k ∈ torusBox (ι := Fin 1) K, ‖mFourierCoeff (mixedOrdRd q) k‖ := by
            rw [mixed_sum_torusBox_one K (fun k => ‖mFourierCoeff (mixedOrdRd q) k‖),
              Finset.mul_sum]
        _ ≤ q * (4 * (1 + Real.log (K + 1))) :=
            mul_le_mul_of_nonneg_left (mixedOrdRd_mass q hq K) (Nat.cast_nonneg _)
        _ ≤ Mass := hMo
    · exact hM0

/-! ### The near weight -/

open Classical in
/-- Paper: the near-cancellation sum over index lists is the near weight of the modes. -/
theorem mixed_near_eq (q : ℕ) (η L : ℝ) (t : ℕ) (T : Finset MixedIdx) (γ : MixedIdx → ℂ) :
    ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T),
        (if 0 < |∑ i, MixedMode.freq q (mixedIdxMode (l i))| ∧
            |∑ i, MixedMode.freq q (mixedIdxMode (l i))| < Real.exp (-L + mixedW η L / 2)
          then ∏ i, ‖γ (l i)‖ else 0) =
      mixedNearWeight q η L t (T.image mixedIdxMode)
        (fun μ => ∑ x ∈ T.filter (fun x => mixedIdxMode x = μ), ‖γ x‖) := by
  unfold mixedNearWeight
  rw [show (fun _ : Fin t => T.image mixedIdxMode) = (fun _ : Fin t => T.image mixedIdxMode)
    from rfl, Fintype.piFinset_image (fun _ => mixedIdxMode) (fun _ : Fin t => T)]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Fintype.mem_piFinset.1 hl
    have hω : ∀ i, ∑ x ∈ T.filter (fun x => mixedIdxMode x = mixedIdxMode (l i)), ‖γ x‖ =
        ‖γ (l i)‖ := by
      intro i
      rw [Finset.sum_eq_single (l i)]
      · intro y hy hne
        exact absurd (mixedIdxMode_injective (Finset.mem_filter.1 hy).2) hne
      · intro h; exfalso; exact h (Finset.mem_filter.2 ⟨hl' i, rfl⟩)
    simp only [hω]
  · intro l _ l' _ he
    funext i
    exact mixedIdxMode_injective (congrFun he i)

/-- The near-cancellation sum through Lemma `cllt:sparse`. -/
theorem mixed_near_le (q : ℕ) (η L : ℝ) (t : ℕ) (T : Finset MixedIdx) (γ : MixedIdx → ℂ)
    (B : ℝ)
    (hsp : ∀ (M : Finset MixedMode) (ω : MixedMode → ℝ),
      (∀ μ ∈ M, μ.Admissible q η L) → (∀ μ, 0 ≤ ω μ) →
      (∀ ℓ : Bool × ℕ, ∑ μ ∈ M.filter (fun μ => μ.level = ℓ), ω μ ≤ Real.log L ^ 10) →
        mixedNearWeight q η L t M ω ≤ B)
    (hadm : ∀ x ∈ T, (mixedIdxMode x).Admissible q η L)
    (hmass : ∀ ℓ : Bool × ℕ,
      ∑ x ∈ T.filter (fun x => (mixedIdxMode x).level = ℓ), ‖γ x‖ ≤ Real.log L ^ 10) :
    ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T),
        (if 0 < |∑ i, MixedMode.freq q (mixedIdxMode (l i))| ∧
            |∑ i, MixedMode.freq q (mixedIdxMode (l i))| < Real.exp (-L + mixedW η L / 2)
          then ∏ i, ‖γ (l i)‖ else 0) ≤ B := by
  classical
  rw [mixed_near_eq]
  refine hsp _ _ ?_ (fun μ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  · intro μ hμ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hμ
    exact hadm x hx
  · intro ℓ
    refine le_trans (le_of_eq ?_) (hmass ℓ)
    rw [Finset.filter_image, Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_eq_single x]
      · intro y hy hne
        exact absurd (mixedIdxMode_injective (Finset.mem_filter.1 hy).2) hne
      · intro h; exfalso; exact h (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, rfl⟩)
    · intro x _ y _ he; exact mixedIdxMode_injective he

/-! ### The zero criterion for lists -/

theorem mixed_crit (q : ℕ) (hq : 2 ≤ q) (η L : ℝ) (K J t : ℕ) (hK : 1 ≤ K)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h)
    (hsmall : 4 * t * K * Real.exp (-mixedW η L) < 1 / 4)
    (hT : ∀ x ∈ mixedIdxSet (zeckRetained η L) (ordRetained q η L) K,
      ∃ z : ℤ, ((q : ℝ) ^ J) * mixedIdxTheta q x = z)
    (l : Fin t → MixedIdx)
    (hl : l ∈ Fintype.piFinset (fun _ : Fin t =>
      mixedIdxSet (zeckRetained η L) (ordRetained q η L) K)) :
    ((∑ i, mixedIdxU (l i)) = 0 ∧ ∃ z : ℤ, (∑ i, mixedIdxTheta q (l i)) = z) ↔
      ∑ i, MixedMode.freq q (mixedIdxMode (l i)) = 0 := by
  have hl' := Fintype.mem_piFinset.1 hl
  have h3 : ∀ i, ∀ h k, l i = .inl (h, k) → 3 ≤ h := by
    intro i h k he
    rcases mixedIdxSet_mem (hl' i) with ⟨h', k', he', hh', -⟩ | ⟨j, c, he', -⟩
    · rw [he] at he'; cases he'; exact hZh h hh'
    · rw [he] at he'; cases he'
  choose n hn using fun i => mixedIdx_freq_split q (l i) (h3 i)
  have hb := fun i => mixedIdx_freq_bounds q hq η L K hK hZh (hl' i)
  set Sz : ℝ := ∑ i, (MixedMode.freq q (mixedIdxMode (l i)) - mixedIdxTheta q (l i))
  set Sq : ℝ := ∑ i, mixedIdxTheta q (l i)
  have he := Real.exp_pos (-mixedW η L)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hSz : |Sz| < 1 / 4 := by
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hsmall
    calc ∑ i, |MixedMode.freq q (mixedIdxMode (l i)) - mixedIdxTheta q (l i)|
        ≤ ∑ _i : Fin t, 3 * K * Real.exp (-mixedW η L) := Finset.sum_le_sum fun i _ => (hb i).1
      _ = t * (3 * K * Real.exp (-mixedW η L)) := by simp
      _ ≤ 4 * t * K * Real.exp (-mixedW η L) := by
          have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hK0) he.le
          nlinarith
  have hSq : |Sq| < 1 / 4 := by
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hsmall
    calc ∑ i, |mixedIdxTheta q (l i)|
        ≤ ∑ _i : Fin t, K * Real.exp (-mixedW η L) := Finset.sum_le_sum fun i _ => (hb i).2.1
      _ = t * (K * Real.exp (-mixedW η L)) := by simp
      _ ≤ 4 * t * K * Real.exp (-mixedW η L) := by
          have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hK0) he.le
          nlinarith
  have hNq : ∃ z : ℤ, ((q ^ J : ℕ) : ℝ) * Sq = z := by
    choose z hz using fun i => hT (l i) (hl' i)
    refine ⟨∑ i, z i, ?_⟩
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hz i
  have hSzU : Sz = ((∑ i, mixedIdxU (l i) : ℤ) : ℝ) * φ⁻¹ + ((∑ i, n i : ℤ) : ℝ) := by
    simp only [Sz]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hn i]; ring
  have := mixed_zero_criterion (q ^ J) (Nat.one_le_pow _ _ (by omega)) _ _ hSzU hSz hSq hNq
  rw [this]
  have : Sz + Sq = ∑ i, MixedMode.freq q (mixedIdxMode (l i)) := by
    simp only [Sz, Sq]; rw [← Finset.sum_add_distrib]; simp
  rw [this]

end GelfondSarnak.LocalLaws
