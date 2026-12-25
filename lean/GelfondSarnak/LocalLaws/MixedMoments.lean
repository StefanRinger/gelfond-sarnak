import GelfondSarnak.LocalLaws.MixedMomentsJ
import GelfondSarnak.LocalLaws.MixedMinor
import GelfondSarnak.LocalLaws.MixedAsymp

/-!
# Mixed laws: Lemma `cllt:jointmom` from Lemma `cllt:sparse`

Paper, Lemma `cllt:jointmom` (Growing mixed moments). `mixedMoments_of_sparse` derives the
statement `MixedMomentsStatement` from Lemma `cllt:sparse` (`MixedSparseStatement`), with
Lemma `cllt:jointminor` (`mixedArithmeticModes_holds`, proved) and the smoothing inputs of
`MixedMomentsD.lean` (proved) inserted directly. The constant `c` is that of `cllt:sparse`, the
constant `C` is `2`: the near modes contribute `exp(-c (log L)²/log log L)` exactly, all other
errors are at most `exp(O((log L)²) - (log L)³/16) ≤ exp(-c (log L)²/log log L)` for large `X`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Filter Topology GelfondSarnak.PisotNumeration

/-! ### Auxiliary bounds -/

theorem mixed_count_le (η L : ℝ) (hL : 0 ≤ L) (q : ℕ) (hq : 2 ≤ q) :
    ((zeckRetained η L).card : ℝ) ≤ L / Real.log mixedPhi + 1 ∧
      ((ordRetained q η L).card : ℝ) ≤ L / Real.log 2 + 1 := by
  have hlφ := mixed_log_phi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlq : Real.log 2 ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  constructor
  · have h1 : (zeckRetained η L).card ≤ ⌊L / Real.log mixedPhi⌋₊ + 1 := by
      unfold zeckRetained
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have h2 := Nat.floor_le (div_nonneg hL hlφ.le)
    have : ((zeckRetained η L).card : ℝ) ≤ (⌊L / Real.log mixedPhi⌋₊ : ℝ) + 1 := by
      exact_mod_cast h1
    linarith
  · have h1 : (ordRetained q η L).card ≤ ⌊L / Real.log (q : ℝ)⌋₊ + 1 := by
      unfold ordRetained
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have h2 := Nat.floor_le (div_nonneg hL (hl2.trans_le hlq).le)
    have h3 : L / Real.log (q : ℝ) ≤ L / Real.log 2 := div_le_div_of_nonneg_left hL hl2 hlq
    have : ((ordRetained q η L).card : ℝ) ≤ (⌊L / Real.log (q : ℝ)⌋₊ : ℝ) + 1 := by
      exact_mod_cast h1
    linarith

theorem mixed_inv_sampleSize_le (b : Bool) {X : ℝ} (hX : 2 ≤ X) :
    (sampleSize b X)⁻¹ ≤ 6 * Real.log X / (Real.log 2 * X) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have h := mixed_sampleSize_lower b hX
  have hpos : 0 < Real.log 2 / 6 * X / Real.log X := by positivity
  calc (sampleSize b X)⁻¹ ≤ (Real.log 2 / 6 * X / Real.log X)⁻¹ := inv_anti₀ hpos h
    _ = 6 * Real.log X / (Real.log 2 * X) := by field_simp

theorem mixed_minor_tail (Cm cm w ℓ k2 : ℝ) (hCm : 0 ≤ Cm) (hk0 : 0 ≤ k2)
    (hk2 : k2 ≤ Real.exp (2 * ℓ ^ 3))
    (hg : Real.log (Cm + 1) + 2 * ℓ ^ 3 + ℓ ^ 3 / 16 ≤ cm * w) :
    k2 * (Cm * Real.exp (-(cm * w))) ≤ Real.exp (-(ℓ ^ 3 / 16)) := by
  have he := Real.exp_pos (-(cm * w))
  calc k2 * (Cm * Real.exp (-(cm * w))) ≤ Real.exp (2 * ℓ ^ 3) * ((Cm + 1) * Real.exp (-(cm * w))) :=
        mul_le_mul hk2 (mul_le_mul_of_nonneg_right (by linarith) he.le) (by positivity)
          (Real.exp_pos _).le
    _ = Real.exp (Real.log (Cm + 1) + 2 * ℓ ^ 3 - cm * w) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log (by linarith), Real.exp_neg]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem mixed_sample_tail (N ℓ u Bi k2 : ℝ) (hN : 0 ≤ N) (hℓ : 0 ≤ ℓ) (hk0 : 0 ≤ k2)
    (hk2 : k2 ≤ Real.exp (2 * ℓ ^ 3)) (hBi0 : 0 ≤ Bi)
    (hBi : Bi ≤ 6 * u / (Real.log 2 * Real.exp u)) (hu : 0 ≤ u) (hu' : u ≤ Real.exp (ℓ ^ 3))
    (hg : 4 * ℓ ^ 3 + Real.log (12 * N / Real.log 2 + 1) ≤ u) :
    k2 * (2 * N * Bi) ≤ Real.exp (-(ℓ ^ 3 / 16)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heu := Real.exp_pos u
  have hR : 0 ≤ 12 * N / Real.log 2 := by positivity
  have h1 : 2 * N * Bi ≤ 12 * N / Real.log 2 * u * Real.exp (-u) := by
    calc 2 * N * Bi ≤ 2 * N * (6 * u / (Real.log 2 * Real.exp u)) :=
          mul_le_mul_of_nonneg_left hBi (by positivity)
      _ = 12 * N / Real.log 2 * u * Real.exp (-u) := by
          rw [Real.exp_neg]; field_simp; ring
  have h2 : 12 * N / Real.log 2 * u * Real.exp (-u) ≤
      (12 * N / Real.log 2 + 1) * Real.exp (ℓ ^ 3) * Real.exp (-u) := by
    have := Real.exp_pos (-u)
    have : 12 * N / Real.log 2 * u ≤ (12 * N / Real.log 2 + 1) * Real.exp (ℓ ^ 3) := by
      have := Real.exp_pos (ℓ ^ 3)
      nlinarith
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  calc k2 * (2 * N * Bi) ≤ Real.exp (2 * ℓ ^ 3) *
        ((12 * N / Real.log 2 + 1) * Real.exp (ℓ ^ 3) * Real.exp (-u)) :=
        mul_le_mul hk2 (h1.trans h2) (by positivity) (Real.exp_pos _).le
    _ = Real.exp (Real.log (12 * N / Real.log 2 + 1) + 3 * ℓ ^ 3 - u) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log (by linarith), Real.exp_neg,
          show 3 * ℓ ^ 3 = 2 * ℓ ^ 3 + ℓ ^ 3 by ring, Real.exp_add]
        field_simp
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : 0 ≤ ℓ ^ 3 := by positivity
        linarith

theorem mixed_err_nonneg (q Nz No K : ℕ) (C₁ C₂ B₂ C₃ B₃ C₄ ηA ew : ℝ) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hB₂ : 0 ≤ B₂) (hC₃ : 0 ≤ C₃) (hB₃ : 0 ≤ B₃) (hC₄ : 0 ≤ C₄) (hηA : 0 ≤ ηA)
    (hew : 0 ≤ ew) :
    0 ≤ mixedErrX q Nz No K C₁ C₂ B₂ ηA ew + mixedErr0 q Nz No K C₃ B₃ C₄ ew := by
  unfold mixedErrX mixedErr0
  positivity

/-! ### Lemma `cllt:jointmom` at one large sample size -/

set_option maxHeartbeats 1000000 in
/-- Paper: Lemma `cllt:jointmom` at one sample size `X` satisfying the size conditions. -/
theorem mixed_moments_at (P : Polynomial ℚ) (q : ℕ) (hq : 2 ≤ q) (b0 : Bool) (η c C₀ cm Cm : ℝ)
    (hc : 0 < c) (hC₀ : 0 < C₀) (N₀ : ℕ) (hN₀ : ∀ n : ℕ, N₀ ≤ n → 0 ≤ intEval P n)
    (C₁ C₂ B₂ C₃ B₃ C₄ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB₂ : 1 ≤ B₂) (hC₃ : 0 ≤ C₃)
    (hB₃ : 1 ≤ B₃) (hC₄ : 0 ≤ C₄) (hSm : MixedSmoothInputs C₁ C₂ B₂ C₃ B₃ C₄)
    (CN CA D M' Cm' : ℝ) (hCN : CN = 1 / Real.log mixedPhi + 1 / Real.log 2 + 2)
    (hCA : CA = (2 + 2 * q) * CN)
    (hD : D = C₂ * (B₂ + 1) + C₃ * B₃ + 6 + q * (C₁ * (2 * q + 1) + 2 * q * C₄))
    (hM' : M' = C₀ * D * CN) (hCm' : Cm' = max Cm 0)
    (hs : 1 ≤ P.natDegree) (X : ℝ) (hX2 : 2 ≤ X) (L : ℝ) (hLX : L = mixedL P.natDegree X)
    (hmin : ∀ (b : ℤ) (α : ℝ), Real.exp (-L + mixedW η L / 2) ≤ |α| →
      |α| ≤ Real.exp (-(mixedW η L / 2)) →
        ‖sampleMean b0 X (fun n => if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
            eR (α * (intEval P n : ℝ)) else 0)‖ ≤ Cm * Real.exp (-(cm * mixedW η L)) ∧
        ‖sampleMean b0 X (fun n => eR (α * (intEval P n : ℝ)))‖ ≤
          Cm * Real.exp (-(cm * mixedW η L)))
    (hsp0 : ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ C₀ * Real.log L →
      ∀ (M : Finset MixedMode) (ω : MixedMode → ℝ),
        (∀ μ ∈ M, μ.Admissible q η L) → (∀ μ, 0 ≤ ω μ) →
        (∀ ℓ : Bool × ℕ, ∑ μ ∈ M.filter (fun μ => μ.level = ℓ), ω μ ≤ Real.log L ^ 10) →
        mixedNearWeight q η L t M ω ≤
          L ^ ((t : ℝ) / 2) * Real.exp (-(c * Real.log L ^ 2 / Real.log (Real.log L))))
    (g2 : 44 + 16 * (q : ℝ) ≤ Real.log L)
    (g3 : 16 * (C₀ * Real.log L + 1) * Real.exp (Real.log L ^ 3) ≤ Real.exp (mixedW η L / 2))
    (g4 : 2 ≤ mixedW η L)
    (g7 : Real.log (Cm' + 1) + 2 * Real.log L ^ 3 + Real.log L ^ 3 / 16 ≤ cm * mixedW η L)
    (g8 : 4 * Real.log L ^ 3 + Real.log (12 * N₀ / Real.log 2 + 1) ≤ L / P.natDegree)
    (g9 : Real.log L ^ 3 / 16 ≤ mixedW η L) (g10 : Real.log L ^ 10 ≤ L)
    (g11 : Real.log (4 * (M' + 1)) + (C₀ * Real.log L + 1) * (Real.log CA + 2 * Real.log L) +
      c * Real.log L ^ 2 ≤ Real.log L ^ 3 / 16)
    (b : ℤ) (a₁ a₂ : ℝ) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (t : ℕ) (ht : 1 ≤ t)
    (htC : (t : ℝ) ≤ C₀ * Real.log L) :
    |sampleMeanR b0 X (fun n =>
        if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
          (mixedZ q η L a₁ a₂ (zeckDigit (intEval P n).toNat) (ordDigit q (intEval P n).toNat) /
            Real.sqrt L) ^ t
        else 0) -
      mixedResidueMass P q b0 X b *
        mixedModelMean q (zeckModelLength L) (ordModelLength q L)
          (fun δ d => (mixedZ q η L a₁ a₂ δ d / Real.sqrt L) ^ t)| ≤
      2 * Real.exp (-(c * Real.log L ^ 2 / Real.log (Real.log L))) := by
  have hs0 : (0 : ℝ) < P.natDegree := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hs
  have hlφ := mixed_log_phi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hCN2 : 2 ≤ CN := by
    have := div_pos one_pos hlφ; have := div_pos one_pos hl2; rw [hCN]; linarith
  have hCNA : CN ≤ CA := by
    rw [hCA]; have := mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ CN); nlinarith
  have hCA1 : 1 ≤ CA := by linarith
  have hD0 : 0 ≤ D := by
    have h1 := mul_nonneg hC₂ (by linarith : (0 : ℝ) ≤ B₂ + 1)
    have h2 := mul_nonneg hC₃ (by linarith : (0 : ℝ) ≤ B₃)
    have h3 := mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ 2 * q + 1)
    have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq0) hC₄
    have h5 := mul_nonneg hq0 (add_nonneg h3 h4)
    rw [hD]; linarith
  have hM'0 : 0 ≤ M' := by rw [hM']; have := hC₀.le; positivity
  have hCm'0 : 0 ≤ Cm' := by rw [hCm']; exact le_max_right _ _
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hLpos : 0 < L := by rw [hLX]; unfold mixedL; positivity
  have hlogX : Real.log X = L / P.natDegree := by
    rw [hLX]; unfold mixedL; field_simp
  set ℓ := Real.log L with hℓdef
  set w := mixedW η L with hw
  have hℓ3 : 3 ≤ ℓ := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hLℓ : L = Real.exp ℓ := (Real.exp_log hLpos).symm
  have hL1 : 1 ≤ L := by have := Real.add_one_le_exp ℓ; linarith
  have hℓL : ℓ ≤ L := by have := Real.add_one_le_exp ℓ; linarith
  have hℓℓ3 : ℓ ≤ ℓ ^ 3 := by
    have h := one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ ℓ by linarith)
    calc ℓ = ℓ * 1 := (mul_one _).symm
      _ ≤ ℓ * ℓ ^ 2 := mul_le_mul_of_nonneg_left h hℓ0
      _ = ℓ ^ 3 := by ring
  obtain ⟨hK2, hKD, hKup, hKlo⟩ := mixed_box_size hℓ3
  set K := mixedD1 L / 2 with hKdef
  set y := Real.exp (ℓ ^ 3) with hy
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hw0 : 0 ≤ w := by linarith
  obtain ⟨h2K, hbig, hsmall, hKw⟩ := mixed_size_conditions t K C₀ ℓ y w ht0 htC hK0 hKup
    (by positivity) (Real.exp_pos _) hw0 g3
  obtain ⟨hZh, hOj⟩ := mixed_retained_conditions q hq η L K g4 hKw
  obtain ⟨hMz, hMo⟩ := mixed_mass_conditions q g2 hKup
  set E : ℝ := Cm' * Real.exp (-(cm * w)) with hE_def
  have hE : 0 ≤ E := by positivity
  have hminor : ∀ (b' : ℤ) (α : ℝ), Real.exp (-L + w / 2) ≤ |α| → |α| ≤ Real.exp (-(w / 2)) →
      ‖sampleMean b0 X (fun n => if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then
          eR (α * (intEval P n : ℝ)) else 0)‖ ≤ E ∧
      ‖sampleMean b0 X (fun n => eR (α * (intEval P n : ℝ)))‖ ≤ E := by
    intro b' α h1 h2
    obtain ⟨m1, m2⟩ := hmin b' α h1 h2
    have : Cm * Real.exp (-(cm * w)) ≤ E := by
      rw [hE_def, hCm']; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact ⟨m1.trans this, m2.trans this⟩
  have hgood := mixed_moment_good P q hq b0 η L X hX2 hL1 b a₁ a₂ ha₁ ha₂ K t hK2 ht hKD hZh hOj
    h2K hbig hsmall N₀ hN₀ E hE hminor C₁ C₂ B₂ C₃ B₃ C₄ hSm hMz hMo _ (hsp0 t ht htC)
  refine hgood.trans ?_
  -- the near modes give exactly the bound of `cllt:sparse`
  set ex := Real.exp (-(c * ℓ ^ 2 / Real.log ℓ)) with hex
  have hT3 : ((Real.sqrt L)⁻¹) ^ t * (L ^ ((t : ℝ) / 2) * ex) = ex := by
    have hsq : L ^ ((t : ℝ) / 2) = (Real.sqrt L) ^ t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; ring_nf
    have hs0' : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hLpos).ne'
    rw [hsq, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0', one_pow, one_mul]
  rw [hT3]
  -- the small quantity `δ₀ = 4 exp(-ℓ³/16)`
  set δ₁ := Real.exp (-(ℓ ^ 3 / 16)) with hδ₁
  have hδ₁0 : 0 < δ₁ := Real.exp_pos _
  set Bi := (sampleSize b0 X)⁻¹ with hBi
  have hBpos := mixed_sampleSize_pos b0 hX2
  have hBi0 : 0 ≤ Bi := (inv_pos.2 hBpos).le
  set ηA := E + 2 * N₀ / sampleSize b0 X with hηA
  have hηA0 : 0 ≤ ηA := by positivity
  have hk2 : (K : ℝ) ^ 2 ≤ Real.exp (2 * ℓ ^ 3) := by
    have : (K : ℝ) ≤ y := le_trans hKup (half_le_self (Real.exp_pos _).le)
    calc (K : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hK0 this 2
      _ = Real.exp (2 * ℓ ^ 3) := by rw [hy, ← Real.exp_nat_mul]; norm_num
  have hk20 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hKE := mixed_minor_tail Cm' cm w ℓ _ hCm'0 hk20 hk2 g7
  have hKB : (K : ℝ) ^ 2 * (2 * N₀ * Bi) ≤ δ₁ := by
    refine mixed_sample_tail N₀ ℓ (L / P.natDegree) Bi _ (Nat.cast_nonneg _) hℓ0 hk20 hk2 hBi0 ?_
      (by positivity) ?_ g8
    · have := mixed_inv_sampleSize_le b0 hX2
      calc Bi ≤ 6 * Real.log X / (Real.log 2 * X) := this
        _ = 6 * (L / P.natDegree) / (Real.log 2 * Real.exp (L / P.natDegree)) := by
            rw [← hlogX, Real.exp_log (by linarith)]
    · calc L / P.natDegree ≤ L := div_le_self hLpos.le hs1
        _ = Real.exp ℓ := hLℓ
        _ ≤ y := Real.exp_le_exp.2 hℓℓ3
  have hK2ηA : (K : ℝ) ^ 2 * ηA ≤ 4 * δ₁ := by
    have : 2 * (N₀ : ℝ) / sampleSize b0 X = 2 * N₀ * Bi := by rw [hBi, div_eq_mul_inv]
    rw [hηA, this, mul_add]
    linarith only [hKE, hKB, hδ₁0]
  have hK2ηA0 : 0 ≤ (K : ℝ) ^ 2 * ηA := by positivity
  have hKK : (K : ℝ) ≤ (K : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hK0 hK1
  have hKηA : (K : ℝ) * ηA ≤ (K : ℝ) ^ 2 * ηA := mul_le_mul_of_nonneg_right hKK hηA0
  have hηAδ : ηA ≤ 4 * δ₁ :=
    le_trans (le_mul_of_one_le_left hηA0 (one_le_pow₀ hK1)) hK2ηA
  have hk8 := mixed_box_neg_pow hKlo
  have hk80 : 0 ≤ (K : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hK0 _
  have hew : Real.exp (-w) ≤ δ₁ := Real.exp_le_exp.2 (by linarith only [g9])
  have herr := mixed_err_bound q (zeckRetained η L).card (ordRetained q η L).card K C₁ C₂ B₂ C₃ B₃
    C₄ ηA (Real.exp (-w)) (4 * δ₁) hC₁ hC₂ hB₂ hC₃ hB₃ hC₄ (by linarith only [hk8, hδ₁0]) hK2ηA
    (hKηA.trans hK2ηA) (by linarith only [hew, hδ₁0]) hk80 hK2ηA0 (by positivity)
  rw [← hD] at herr
  -- the counts
  obtain ⟨hNz, hNo⟩ := mixed_count_le η L hLpos.le q hq
  set Nz : ℝ := ((zeckRetained η L).card : ℝ) with hNz_def
  set No : ℝ := ((ordRetained q η L).card : ℝ) with hNo_def
  have hNz0 : 0 ≤ Nz := Nat.cast_nonneg _
  have hNo0 : 0 ≤ No := Nat.cast_nonneg _
  have hS : Nz + No ≤ CN * L := by
    have e : CN * L = L / Real.log mixedPhi + L / Real.log 2 + 2 * L := by rw [hCN]; ring
    rw [e]; linarith only [hNz, hNo, hL1]
  set Λ : ℝ := CA * L ^ 2 with hΛ
  have hL2 : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hLpos.le hL1
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hCA1 (one_le_pow₀ hL1)
  have hAΛ : 2 * Nz + 2 * q * No ≤ Λ := by
    have : 2 * Nz + 2 * q * No ≤ (2 + 2 * q) * (Nz + No) := by
      have e : (2 + 2 * (q : ℝ)) * (Nz + No) = 2 * Nz + 2 * q * No + (2 * No + 2 * q * Nz) := by
        ring
      rw [e]; have := mul_nonneg hq0 hNz0; linarith only [this, hNo0]
    calc 2 * Nz + 2 * q * No ≤ (2 + 2 * q) * (Nz + No) := this
      _ ≤ (2 + 2 * q) * (CN * L) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = CA * L := by rw [hCA]; ring
      _ ≤ Λ := mul_le_mul_of_nonneg_left hL2 (by linarith only [hCA1])
  have hSΛ : (Nz + No) * ℓ ^ 10 ≤ Λ := by
    calc (Nz + No) * ℓ ^ 10 ≤ (CN * L) * L :=
          mul_le_mul hS g10 (by positivity) (by positivity)
      _ = CN * L ^ 2 := by ring
      _ ≤ CA * L ^ 2 := mul_le_mul_of_nonneg_right hCNA (by positivity)
  have htM : (t : ℝ) * (D * (Nz + No)) ≤ M' * Λ := by
    have hCNL : 0 ≤ CN * L := by positivity
    calc (t : ℝ) * (D * (Nz + No)) ≤ (C₀ * ℓ) * (D * (CN * L)) :=
          mul_le_mul htC (mul_le_mul_of_nonneg_left hS hD0) (mul_nonneg hD0 (add_nonneg hNz0 hNo0))
            (mul_nonneg hC₀.le hℓ0)
      _ ≤ (C₀ * L) * (D * (CN * L)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓL hC₀.le)
            (mul_nonneg hD0 hCNL)
      _ = C₀ * D * CN * L ^ 2 := by ring
      _ ≤ C₀ * D * CN * (CA * L ^ 2) := by
          refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg L) hCA1) ?_
          exact mul_nonneg (mul_nonneg hC₀.le hD0) (by linarith only [hCN2])
      _ = M' * Λ := by rw [hM']
  have herr0 : 0 ≤ mixedErrX q (zeckRetained η L).card (ordRetained q η L).card K C₁ C₂ B₂ ηA
      (Real.exp (-w)) + mixedErr0 q (zeckRetained η L).card (ordRetained q η L).card K C₃ B₃ C₄
      (Real.exp (-w)) := by
    exact mixed_err_nonneg q _ _ K C₁ C₂ B₂ C₃ B₃ C₄ ηA _ hC₁ hC₂ (by linarith only [hB₂]) hC₃
      (by linarith only [hB₃]) hC₄ hηA0 (Real.exp_pos _).le
  have htot := mixed_err_total t ht (2 * Nz + 2 * q * No) _ (D * (Nz + No)) M' (4 * δ₁) ηA Λ
    ((Nz + No) * ℓ ^ 10) (by have := mul_nonneg hq0 hNo0; linarith only [this, hNz0]) hAΛ hΛ1
    herr0 herr (by linarith only [hδ₁0]) (mul_nonneg hD0 (add_nonneg hNz0 hNo0)) htM hηA0 hηAδ
    (mul_nonneg (add_nonneg hNz0 hNo0) (pow_nonneg hℓ0 10)) hSΛ
  have hpow := mixed_pow_le_exp t Λ C₀ ℓ hΛ1 htC
  have hlogΛ : Real.log Λ = Real.log CA + 2 * ℓ := by
    rw [hΛ, Real.log_mul (by linarith only [hCA1]) (by positivity), Real.log_pow]; push_cast; ring
  rw [hlogΛ] at hpow
  have hlogℓ : 1 ≤ Real.log ℓ := by
    rw [Real.le_log_iff_exp_le (by linarith only [hℓ3])]
    have := Real.exp_one_lt_d9; linarith only [this, hℓ3]
  have hfin : (M' + 1) * Λ ^ (t + 1) * (4 * δ₁) ≤ ex := by
    calc (M' + 1) * Λ ^ (t + 1) * (4 * δ₁)
        ≤ (M' + 1) * Real.exp ((C₀ * ℓ + 1) * (Real.log CA + 2 * ℓ)) * (4 * δ₁) := by
          gcongr
      _ = Real.exp (Real.log (4 * (M' + 1)) + (C₀ * ℓ + 1) * (Real.log CA + 2 * ℓ) -
            ℓ ^ 3 / 16) := by
          rw [Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), hδ₁, Real.exp_neg]
          field_simp
      _ ≤ Real.exp (-(c * ℓ ^ 2)) := Real.exp_le_exp.2 (by linarith only [g11])
      _ ≤ ex := by
          rw [hex]
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          exact div_le_self (by positivity) hlogℓ
  have hsum := htot.trans hfin
  calc _ ≤ ex + ex := add_le_add hsum le_rfl
    _ = 2 * ex := by ring

/-! ### Lemma `cllt:jointmom` -/

set_option maxHeartbeats 1000000 in
/-- Paper: Lemma `cllt:jointmom` (Growing mixed moments), from Lemma `cllt:sparse`. -/
theorem mixedMoments_of_sparse (hSp : MixedSparseStatement) : MixedMomentsStatement := by
  intro P hP hdeg hlead q hq b0 η hη hη4
  obtain ⟨c, hc, hspC⟩ := hSp q hq η hη hη4
  obtain ⟨cm, hcm, Cm, Xm, hmin⟩ := mixedArithmeticModes_holds P hP hdeg hlead q hq b0 η hη hη4
  obtain ⟨N₀, hN₀⟩ := mixed_intEval_nonneg_eventually hP hdeg hlead
  obtain ⟨C₁, C₂, B₂, C₃, B₃, C₄, hC₁, hC₂, hB₂, hC₃, hB₃, hC₄, hSm⟩ := mixedSmoothInputs_exists
  refine ⟨c, hc, fun C₀ hC₀ => ?_⟩
  obtain ⟨L₀, hL₀⟩ := hspC C₀ hC₀
  have hs : 1 ≤ P.natDegree := hdeg
  have hs0 : (0 : ℝ) < P.natDegree := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hs
  have hlφ := mixed_log_phi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  set CN : ℝ := 1 / Real.log mixedPhi + 1 / Real.log 2 + 2 with hCN
  set CA : ℝ := (2 + 2 * q) * CN with hCA
  set D : ℝ := C₂ * (B₂ + 1) + C₃ * B₃ + 6 + q * (C₁ * (2 * q + 1) + 2 * q * C₄) with hD
  set M' : ℝ := C₀ * D * CN with hM'
  set Cm' : ℝ := max Cm 0 with hCm'
  have hCN2 : 2 ≤ CN := by
    have := div_pos one_pos hlφ; have := div_pos one_pos hl2; linarith
  have hCNA : CN ≤ CA := by nlinarith
  have hCA1 : 1 ≤ CA := by linarith
  have hD0 : 0 ≤ D := by
    have h1 := mul_nonneg hC₂ (by linarith : (0 : ℝ) ≤ B₂ + 1)
    have h2 := mul_nonneg hC₃ (by linarith : (0 : ℝ) ≤ B₃)
    have h3 := mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ 2 * q + 1)
    have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq0) hC₄
    have h5 := mul_nonneg hq0 (add_nonneg h3 h4)
    linarith
  have hM'0 : 0 ≤ M' := by positivity
  have hCm'0 : 0 ≤ Cm' := le_max_right _ _
  -- the eventual size conditions in `L`
  have hev : ∀ᶠ L : ℝ in atTop, L₀ ≤ L ∧ 44 + 16 * (q : ℝ) ≤ Real.log L ∧
      16 * (C₀ * Real.log L + 1) * Real.exp (Real.log L ^ 3) ≤ Real.exp (mixedW η L / 2) ∧
      2 ≤ mixedW η L ∧
      Real.log (Cm' + 1) + 2 * Real.log L ^ 3 + Real.log L ^ 3 / 16 ≤ cm * mixedW η L ∧
      4 * Real.log L ^ 3 + Real.log (12 * N₀ / Real.log 2 + 1) ≤ L / P.natDegree ∧
      Real.log L ^ 3 / 16 ≤ mixedW η L ∧ Real.log L ^ 10 ≤ L ∧
      Real.log (4 * (M' + 1)) + (C₀ * Real.log L + 1) * (Real.log CA + 2 * Real.log L) +
          c * Real.log L ^ 2 ≤ Real.log L ^ 3 / 16 := by
    have hη3 : 0 < η / 3 := by positivity
    have e3 := mixed_ev_logcube (1 / (2 * (16 * C₀ + 17))) (η / 3) (by positivity) hη3
    have e7 := mixed_ev_logcube (8 * cm / 33) (η / 3) (by positivity) hη3
    have e7' := mixed_ev_w η (2 * Real.log (Cm' + 1) / cm) hη
    have e8 := mixed_ev_logcube (1 / (8 * P.natDegree)) 1 (by positivity) one_pos
    have e8' := eventually_ge_atTop (2 * P.natDegree * Real.log (12 * N₀ / Real.log 2 + 1))
    have e9 := mixed_ev_logcube 16 (η / 3) (by norm_num) hη3
    have e10 := mixed_eventually_logpow_le 10 1 one_pos
    have e11 := Real.tendsto_log_atTop.eventually (mixed_ev_poly
      (Real.log (4 * (M' + 1)) + Real.log CA) (C₀ * Real.log CA + 2) (2 * C₀ + c))
    filter_upwards [eventually_ge_atTop L₀, Real.tendsto_log_atTop.eventually_ge_atTop
      (44 + 16 * (q : ℝ)), e3, mixed_ev_w η 2 hη, e7, e7', e8, e8', e9, e10, e11,
      eventually_ge_atTop (1 : ℝ)] with L g1 g2 h3 g4 h7 h7' h8 h8' h9 h10 h11 hL1
    have hℓ1 : 1 ≤ Real.log L := by have : (0 : ℝ) ≤ q := Nat.cast_nonneg _; linarith
    have hℓℓ3 : Real.log L ≤ Real.log L ^ 3 := by
      have : 1 ≤ Real.log L ^ 2 := one_le_pow₀ hℓ1; nlinarith
    have hw : mixedW η L = L ^ (η / 3) := rfl
    refine ⟨g1, g2, ?_, g4, ?_, ?_, ?_, ?_, ?_⟩
    · -- `16 (C₀ ℓ + 1) e^{ℓ³} ≤ e^{w/2}`
      have hpos : 0 < 16 * (C₀ * Real.log L + 1) := by positivity
      have hlog : Real.log (16 * (C₀ * Real.log L + 1)) ≤ (16 * C₀ + 16) * Real.log L ^ 3 := by
        refine (Real.log_le_sub_one_of_pos hpos).trans ?_
        have : 1 ≤ Real.log L ^ 3 := by nlinarith
        nlinarith
      rw [← Real.exp_log hpos, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [hw]
      have : (16 * C₀ + 17) * Real.log L ^ 3 ≤ L ^ (η / 3) / 2 := by
        have h' := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 16 * C₀ + 17)
        calc (16 * C₀ + 17) * Real.log L ^ 3
            ≤ (16 * C₀ + 17) * (1 / (2 * (16 * C₀ + 17)) * L ^ (η / 3)) := h'
          _ = L ^ (η / 3) / 2 := by field_simp
      linarith
    · rw [hw] at h7' ⊢
      have a1 : 2 * Real.log (Cm' + 1) / cm * cm = 2 * Real.log (Cm' + 1) := by field_simp
      have a2 := mul_le_mul_of_nonneg_right h7' hcm.le
      rw [a1] at a2
      have a3 : 33 / 16 * Real.log L ^ 3 ≤ cm * L ^ (η / 3) / 2 := by
        have := mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 33 / 16)
        calc 33 / 16 * Real.log L ^ 3 ≤ 33 / 16 * (8 * cm / 33 * L ^ (η / 3)) := this
          _ = cm * L ^ (η / 3) / 2 := by ring
      linarith
    · rw [Real.rpow_one] at h8
      have a1 : 4 * Real.log L ^ 3 ≤ L / P.natDegree / 2 := by
        have := mul_le_mul_of_nonneg_left h8 (by norm_num : (0 : ℝ) ≤ 4)
        calc 4 * Real.log L ^ 3 ≤ 4 * (1 / (8 * P.natDegree) * L) := this
          _ = L / P.natDegree / 2 := by field_simp; ring
      have a2 : Real.log (12 * N₀ / Real.log 2 + 1) ≤ L / P.natDegree / 2 := by
        rw [le_div_iff₀ (by norm_num), le_div_iff₀ hs0]; linarith
      linarith
    · rw [hw]; linarith
    · rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one] at h10
      exact h10
    · calc _ = Real.log (4 * (M' + 1)) + Real.log CA + (C₀ * Real.log CA + 2) * Real.log L +
            (2 * C₀ + c) * Real.log L ^ 2 := by ring
        _ ≤ _ := h11
  -- transfer to `X`
  have hevX := ((mixed_tendsto_L hs).eventually hev).and
    ((eventually_ge_atTop (2 : ℝ)).and (eventually_ge_atTop Xm))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 hevX
  refine ⟨2, X₀, fun X hX b a₁ a₂ ha₁ ha₂ t ht htC => ?_⟩
  obtain ⟨⟨g1, g2, g3, g4, g7, g8, g9, g10, g11⟩, hX2, hXm⟩ := hX₀ X hX
  exact mixed_moments_at P q hq b0 η c C₀ cm Cm hc hC₀ N₀ hN₀ C₁ C₂ B₂ C₃ B₃ C₄ hC₁ hC₂ hB₂
    hC₃ hB₃ hC₄ hSm CN CA D M' Cm' rfl rfl rfl rfl rfl hs X hX2 _ rfl (hmin X hXm)
    (fun t ht htC M ω h1 h2 h3 => hL₀ _ g1 t ht htC M ω h1 h2 h3) g2 g3 g4 g7 g8 g9 g10 g11
    b a₁ a₂ ha₁ ha₂ t ht htC

end GelfondSarnak.LocalLaws
