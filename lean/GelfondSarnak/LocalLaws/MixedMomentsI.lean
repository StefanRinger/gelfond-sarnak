import GelfondSarnak.LocalLaws.MixedMomentsH

/-!
# Mixed laws: Lemma `cllt:jointmom` at one sample size

Paper, Lemma `cllt:jointmom`, proof. For one `X` (with `L`, `w = L^{η/3}`, the box size `K`
and the order `t` satisfying explicit numerical conditions) the moment of the retained sum in
the arithmetic sample is compared with the model moment:

* the digits are replaced by their smoothed readouts (`MixedMomentsD`), the means `μ_z` by the
  readout means `m_h` (error `O(e^{-w})`, `mixed_zeck_mean_err`), `μ_q` is exact;
* the `t`-th power of the trigonometric sum is expanded (`mixed_compare`): zero modes match the
  model (`mixed_crit`, `ℤ[φ] ∩ ℚ = ℤ`), far modes are minor arcs (`cllt:jointminor`), near modes
  go to Lemma `cllt:sparse` (`mixed_near_le`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

theorem mixedIdxSet_inl_mem {Zh Oj : Finset ℕ} {K : ℕ} {h : ℕ} {k : Fin 2 → ℤ} (hh : h ∈ Zh)
    (hk : k ≠ 0) (hK : ∀ i, |k i| ≤ (K : ℤ)) : (.inl (h, k) : MixedIdx) ∈ mixedIdxSet Zh Oj K := by
  unfold mixedIdxSet
  simp only [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_erase, torusBox,
    Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨hh, hk, fun i => abs_le.1 (hK i)⟩

theorem mixedIdxSet_inr_mem {Zh Oj : Finset ℕ} {K : ℕ} {j : ℕ} {c : ℤ} (hj : j ∈ Oj)
    (hc : c ≠ 0) (hK : |c| ≤ (K : ℤ)) : (.inr (j, c) : MixedIdx) ∈ mixedIdxSet Zh Oj K := by
  unfold mixedIdxSet
  simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_erase, Finset.mem_Icc]
  exact ⟨hj, hc, abs_le.1 hK⟩

/-- The arithmetic replacement error at one sample size. -/
def mixedErrX (q Nz No K : ℕ) (C₁ C₂ B₂ ηA ew : ℝ) : ℝ :=
  Nz * (C₂ * (B₂ * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * ηA)) + Nz * (3 * ew) +
    q * (No * (C₁ * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ)) + K * ηA)))

/-- The model replacement error. -/
def mixedErr0 (q Nz No K : ℕ) (C₃ B₃ C₄ ew : ℝ) : ℝ :=
  (Nz * (C₃ * (B₃ * (K : ℝ) ^ (-(1 / 8 : ℝ)))) + Nz * (3 * ew)) +
    q * (No * (C₄ * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ)))))

set_option maxHeartbeats 1000000 in
/-- Paper: Lemma `cllt:jointmom` for one sample size, with explicit error terms. -/
theorem mixed_moment_good (P : Polynomial ℚ) (q : ℕ) (hq : 2 ≤ q) (b0 : Bool) (η L X : ℝ)
    (hX : 2 ≤ X) (hL : 1 ≤ L) (b : ℤ) (a₁ a₂ : ℝ) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (K t : ℕ) (hK : 2 ≤ K) (ht : 1 ≤ t) (hKD : 2 * K ≤ mixedD1 L)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h ∧ (K : ℤ) < Nat.fib h)
    (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j ∧ (K : ℤ) < (q : ℤ) ^ j)
    (h2K : 2 * (K : ℝ) ≤ Real.exp (mixedW η L / 2))
    (hbig : 3 * t * K * Real.exp (-mixedW η L) ≤ Real.exp (-(mixedW η L / 2)))
    (hsmall : 4 * t * K * Real.exp (-mixedW η L) < 1 / 4)
    (N₀ : ℕ) (hN₀ : ∀ n : ℕ, N₀ ≤ n → 0 ≤ intEval P n) (E : ℝ) (hE : 0 ≤ E)
    (hminor : ∀ (b' : ℤ) (α : ℝ), Real.exp (-L + mixedW η L / 2) ≤ |α| →
      |α| ≤ Real.exp (-(mixedW η L / 2)) →
        ‖sampleMean b0 X (fun n => if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then
            eR (α * (intEval P n : ℝ)) else 0)‖ ≤ E ∧
        ‖sampleMean b0 X (fun n => eR (α * (intEval P n : ℝ)))‖ ≤ E)
    (C₁ C₂ B₂ C₃ B₃ C₄ : ℝ) (hSm : MixedSmoothInputs C₁ C₂ B₂ C₃ B₃ C₄)
    (hMz : 8 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (4 * K + 3))) ^ 2) ≤
      Real.log L ^ 10)
    (hMo : q * (4 * (1 + Real.log (K + 1))) ≤ Real.log L ^ 10)
    (Bsp : ℝ)
    (hsp : ∀ (M : Finset MixedMode) (ω : MixedMode → ℝ),
      (∀ μ ∈ M, μ.Admissible q η L) → (∀ μ, 0 ≤ ω μ) →
      (∀ ℓ : Bool × ℕ, ∑ μ ∈ M.filter (fun μ => μ.level = ℓ), ω μ ≤ Real.log L ^ 10) →
        mixedNearWeight q η L t M ω ≤ Bsp) :
    |sampleMeanR b0 X (fun n =>
        if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
          (mixedZ q η L a₁ a₂ (zeckDigit (intEval P n).toNat) (ordDigit q (intEval P n).toNat) /
            Real.sqrt L) ^ t
        else 0) -
      mixedResidueMass P q b0 X b *
        mixedModelMean q (zeckModelLength L) (ordModelLength q L)
          (fun δ d => (mixedZ q η L a₁ a₂ δ d / Real.sqrt L) ^ t)| ≤
      t * (2 * ((zeckRetained η L).card : ℝ) + 2 * q * (ordRetained q η L).card) ^ (t - 1) *
          (mixedErrX q (zeckRetained η L).card (ordRetained q η L).card K C₁ C₂ B₂
              (E + 2 * N₀ / sampleSize b0 X) (Real.exp (-mixedW η L)) +
            mixedErr0 q (zeckRetained η L).card (ordRetained q η L).card K C₃ B₃ C₄
              (Real.exp (-mixedW η L))) +
        (E + 2 * N₀ / sampleSize b0 X) *
          ((((zeckRetained η L).card : ℝ) + (ordRetained q η L).card) * Real.log L ^ 10) ^ t +
        ((Real.sqrt L)⁻¹) ^ t * Bsp := by
  haveI := mixedSampleMeasure_isProbabilityMeasure b0 hX
  have hq1 : 1 ≤ q := by omega
  have hK1 : 1 ≤ K := by omega
  have hZh3 : ∀ h ∈ zeckRetained η L, 3 ≤ h := fun h hh => (hZh h hh).1
  have hOj1 : ∀ j ∈ ordRetained q η L, 1 ≤ j := fun j hj => (hOj j hj).1
  set w := mixedW η L with hw
  set Nz := (zeckRetained η L).card with hNz
  set No := (ordRetained q η L).card with hNo
  set J := ordModelLength q L with hJ
  set H := zeckModelLength L with hH
  set T := mixedT q η L K with hT_def
  set γ := mixedGam q K a₁ a₂ L with hγ
  set A : ℝ := 2 * (Nz : ℝ) + 2 * q * No with hA_def
  set ηA : ℝ := E + 2 * N₀ / sampleSize b0 X with hηA_def
  set thr : ℝ := Real.exp (-L + w / 2) with hthr_def
  set ι : ℕ → ℝ := fun n => if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then 1 else 0 with hι
  set μ := mixedSampleMeasure b0 X with hμ
  have hBpos := mixed_sampleSize_pos b0 hX
  have hηA : 0 ≤ ηA := add_nonneg hE (div_nonneg (by positivity) hBpos.le)
  have hA : 0 ≤ A := by positivity
  have he := Real.exp_pos (-w)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  -- the frequencies of the index set
  have hfb := fun x (hx : x ∈ T) => mixedIdx_freq_bounds q hq η L K hK1 hZh3 hx
  have hrange : ∀ x ∈ T, thr ≤ |MixedMode.freq q (mixedIdxMode x)| ∧
      |MixedMode.freq q (mixedIdxMode x)| ≤ Real.exp (-(w / 2)) := by
    intro x hx
    obtain ⟨-, -, h3, h4⟩ := hfb x hx
    constructor
    · refine le_trans ?_ h3
      rw [hthr_def, le_div_iff₀ (by positivity)]
      calc Real.exp (-L + w / 2) * (2 * K) ≤ Real.exp (-L + w / 2) * Real.exp (w / 2) :=
            mul_le_mul_of_nonneg_left h2K (Real.exp_pos _).le
        _ = Real.exp (-(L - w)) := by rw [← Real.exp_add]; ring_nf
    · refine h4.trans (le_trans ?_ hbig)
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have : 0 ≤ 3 * K * Real.exp (-w) := by positivity
      nlinarith
  have hsingle : ∀ x ∈ T, ‖∫ n, eR (((intEval P n).toNat : ℝ) *
      MixedMode.freq q (mixedIdxMode x)) ∂μ‖ ≤ ηA := by
    intro x hx
    have hm := hminor b _ (hrange x hx).1 (hrange x hx).2
    exact (mixed_arith_mean_le P q b0 X N₀ hN₀ b _ E hm.1 hm.2).2
  -- the bounds on the sums
  have hZ := fun n => mixedZr_norm_le P q hq1 η L a₁ a₂ hL ha₁ ha₂ hZh3 hOj1 n
  have hZ' : ∀ n, ‖mixedTrig q T γ (intEval P n).toNat‖ ≤ A := fun n =>
    mixedTrig_norm_le q hq1 η L a₁ a₂ hL K hK1 ha₁ ha₂ hZh3 _
  have hZ0 := fun s V => mixedZ0r_norm_le q hq1 η L a₁ a₂ hL ha₁ ha₂ hZh3 hOj1 s V
  have hZ0' : ∀ s V, ‖mixedTrig0 q T γ s V‖ ≤ A := fun s V =>
    mixedTrig0_norm_le q hq1 η L a₁ a₂ hL K hK1 ha₁ ha₂ hZh3 s V
  -- the arithmetic replacement error
  have hεX : ∫ n, ‖mixedZr P q η L a₁ a₂ n - mixedTrig q T γ (intEval P n).toNat‖ ∂μ ≤
      mixedErrX q Nz No K C₁ C₂ B₂ ηA (Real.exp (-w)) := by
    refine (integral_mono (mixed_integrable_sampleMeasure _ _ _)
      (mixed_integrable_sampleMeasure _ _ _)
      (fun n => mixed_diffX_le P q hq1 η L a₁ a₂ hL K hK1 ha₁ ha₂ hZh3 hOj1 n)).trans ?_
    rw [integral_add (mixed_integrable_sampleMeasure _ _ _) (mixed_integrable_sampleMeasure _ _ _),
      integral_add (mixed_integrable_sampleMeasure _ _ _) (mixed_integrable_sampleMeasure _ _ _),
      integral_finsetSum _ (fun h _ => mixed_integrable_sampleMeasure _ _ _), integral_const,
      integral_const_mul, integral_finsetSum _ (fun j _ => mixed_integrable_sampleMeasure _ _ _)]
    simp only [probReal_univ, one_smul]
    have h1 : ∀ h ∈ zeckRetained η L, ∫ n, mixedEz K h (intEval P n).toNat ∂μ ≤
        C₂ * (B₂ * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * ηA) := fun h hh =>
      hSm.1 q b0 X hX h K (hZh3 h hh) hK ηA (fun n => (intEval P n).toNat)
        (fun k hk hkK => hsingle _ (mixedIdxSet_inl_mem hh hk hkK))
    have h2 : ∀ j ∈ ordRetained q η L, ∫ n, mixedEo q K j (intEval P n).toNat ∂μ ≤
        C₁ * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ)) + K * ηA) := by
      intro j hj
      refine hSm.2.1 q hq1 b0 X hX j K hK ηA (fun n => (intEval P n).toNat) fun c hc hcK => ?_
      have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun i => by fin_cases i; exact h0)
      exact hsingle _ (mixedIdxSet_inr_mem hj hc0 (hcK 0))
    have s1 := Finset.sum_le_card_nsmul _ _ _ h1
    have s2 := Finset.sum_le_card_nsmul _ _ _ h2
    rw [nsmul_eq_mul] at s1 s2
    unfold mixedErrX
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left s2 hq0
    linarith
  -- the model replacement error
  have hEz0nn : ∀ h s, 0 ≤ mixedEz0 K h s := fun h s => by unfold mixedEz0; exact norm_nonneg _
  have hEz0int : ∀ h ∈ zeckRetained η L, IntegrableOn (mixedEz0 K h) (Set.Ico (0 : ℝ) 1) :=
    fun h hh => mixed_integrableOn_Ico (mixedEz0_measurable K h hK1 (hZh3 h hh)) (C := 2)
      fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hEz0nn h s)]
        exact mixedEz0_le K h hK1 (hZh3 h hh) s
  have hvol : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hα : IntegrableOn (fun s => ∑ h ∈ zeckRetained η L, mixedEz0 K h s +
      (Nz : ℝ) * (3 * Real.exp (-w))) (Set.Ico (0 : ℝ) 1) :=
    (integrable_finsetSum _ hEz0int).add (integrableOn_const hvol)
  have hε₀ : ∫ s in Set.Ico (0 : ℝ) 1, ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J),
      ‖mixedZ0r q η L a₁ a₂ s V - mixedTrig0 q T γ s V‖ ≤
      mixedErr0 q Nz No K C₃ B₃ C₄ (Real.exp (-w)) := by
    have hG1 : ∀ V, IntegrableOn (fun s => ‖mixedZ0r q η L a₁ a₂ s V - mixedTrig0 q T γ s V‖)
        (Set.Ico (0 : ℝ) 1) := fun V =>
      mixed_integrableOn_Ico ((mixedZ0r_measurable q hq1 η L a₁ a₂ hZh3 hOj1 V).sub
        (mixedTrig0_continuous q T γ V).aestronglyMeasurable).norm (C := 2 * A) fun s => by
          rw [norm_norm]
          exact (norm_sub_le _ _).trans (by linarith [hZ0 s V, hZ0' s V])
    have hG2 : ∀ V, IntegrableOn (fun s => (∑ h ∈ zeckRetained η L, mixedEz0 K h s +
        (Nz : ℝ) * (3 * Real.exp (-w))) + (q : ℝ) * ∑ j ∈ ordRetained q η L, mixedEo q K j V)
        (Set.Ico (0 : ℝ) 1) := fun V => hα.add (integrableOn_const hvol)
    refine (mixedE0R_mono q J _ _ hG1 hG2
      (fun s V => mixed_diff0_le q hq1 η L a₁ a₂ hL K hK1 ha₁ ha₂ hZh3 hOj1 s V)).trans ?_
    rw [mixedE0R_split q J hq1 (fun s => ∑ h ∈ zeckRetained η L, mixedEz0 K h s +
      (Nz : ℝ) * (3 * Real.exp (-w))) (fun V => (q : ℝ) * ∑ j ∈ ordRetained q η L,
        mixedEo q K j V) hα]
    rw [integral_add (integrable_finsetSum _ hEz0int) (integrableOn_const hvol),
      integral_finsetSum _ hEz0int, setIntegral_const, Measure.real, Real.volume_Ico]
    simp only [sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
    have h1 : ∀ h ∈ zeckRetained η L, ∫ s in Set.Ico (0 : ℝ) 1, mixedEz0 K h s ≤
        C₃ * (B₃ * (K : ℝ) ^ (-(1 / 8 : ℝ))) := fun h hh =>
      hSm.2.2.1 h K (hZh3 h hh) hK (hZh h hh).2
    have hjJ : ∀ j ∈ ordRetained q η L, j ≤ J := fun j hj => by
      have := (mixed_ordRetained_mem hj).1; rw [hJ, ordModelLength]; omega
    have h2 : ∀ j ∈ ordRetained q η L, ∑ V ∈ range (q ^ J), ((q : ℝ) ^ J)⁻¹ * mixedEo q K j V ≤
        C₄ * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ))) := fun j hj =>
      hSm.2.2.2 q hq j J K (hjJ j hj) hK (hOj j hj).2
    have e : ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), (q : ℝ) * ∑ j ∈ ordRetained q η L,
        mixedEo q K j V = (q : ℝ) * ∑ j ∈ ordRetained q η L, ∑ V ∈ range (q ^ J),
          ((q : ℝ) ^ J)⁻¹ * mixedEo q K j V := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    have s1 := Finset.sum_le_card_nsmul _ _ _ h1
    have s2 := Finset.sum_le_card_nsmul _ _ _ h2
    rw [nsmul_eq_mul] at s1 s2
    unfold mixedErr0
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left s2 hq0
    linarith
  -- the integrality of the model ordinary frequencies
  have hT : ∀ x ∈ T, ∃ z : ℤ, ((q : ℝ) ^ J) * mixedIdxTheta q x = z := by
    intro x hx
    rcases mixedIdxSet_mem hx with ⟨h, k, rfl, -⟩ | ⟨j, c, rfl, hj, -⟩
    · exact ⟨0, by simp [mixedIdxTheta]⟩
    · have hjJ : j ≤ J := by
        have := (mixed_ordRetained_mem hj).1; rw [hJ, ordModelLength]; omega
      refine ⟨c * (q : ℤ) ^ (J - j), ?_⟩
      simp only [mixedIdxTheta]
      push_cast
      have hq0 : (q : ℝ) ^ j ≠ 0 := by positivity
      have hsplit : (q : ℝ) ^ J = (q : ℝ) ^ (J - j) * (q : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjJ]
      rw [hsplit]
      field_simp
  -- zero modes and far modes
  have hcrit := fun l hl => mixed_crit q hq η L K J t hK1 hZh3 hsmall hT l hl
  have hfar : ∀ l ∈ Fintype.piFinset (fun _ : Fin t => T),
      ∑ i, MixedMode.freq q (mixedIdxMode (l i)) ≠ 0 →
      thr ≤ |∑ i, MixedMode.freq q (mixedIdxMode (l i))| →
        ‖∫ n, (ι n : ℂ) * eR (((intEval P n).toNat : ℝ) *
          ∑ i, MixedMode.freq q (mixedIdxMode (l i))) ∂μ‖ ≤ ηA := by
    intro l hl _ hthr
    have hl' := Fintype.mem_piFinset.1 hl
    have hup : |∑ i, MixedMode.freq q (mixedIdxMode (l i))| ≤ Real.exp (-(w / 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |MixedMode.freq q (mixedIdxMode (l i))|
          ≤ ∑ _i : Fin t, 3 * K * Real.exp (-w) :=
            Finset.sum_le_sum fun i _ => (hfb _ (hl' i)).2.2.2
        _ = 3 * t * K * Real.exp (-w) := by simp; ring
        _ ≤ _ := hbig
    have hm := hminor b _ hthr hup
    exact (mixed_arith_mean_le P q b0 X N₀ hN₀ b _ E hm.1 hm.2).1
  have hι0 : ∀ n, 0 ≤ ι n := fun n => by simp only [hι]; split_ifs <;> norm_num
  have hι1 : ∀ n, ι n ≤ 1 := fun n => by simp only [hι]; split_ifs <;> norm_num
  have hZ0m := fun V => mixedZ0r_measurable q hq1 η L a₁ a₂ hZh3 hOj1 V
  have key := mixed_compare q J hq1 b0 X hX ι hι0 hι1 (fun n => (intEval P n).toNat) T γ
    (mixedZr P q η L a₁ a₂) (mixedZ0r q η L a₁ a₂) hZ0m A hA hZ hZ' hZ0 hZ0'
    (mixedErrX q Nz No K C₁ C₂ B₂ ηA (Real.exp (-w)))
    (mixedErr0 q Nz No K C₃ B₃ C₄ (Real.exp (-w))) ηA thr hηA hεX hε₀ hT t hcrit hfar
  -- the near modes
  have hnear : ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T),
      (if 0 < |∑ i, MixedMode.freq q (mixedIdxMode (l i))| ∧
          |∑ i, MixedMode.freq q (mixedIdxMode (l i))| < thr
        then ∏ i, ‖γ (l i)‖ else 0) ≤ ((Real.sqrt L)⁻¹) ^ t * Bsp := by
    have hσ : 0 ≤ (Real.sqrt L)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg L)
    have e : ∀ l : Fin t → MixedIdx,
        (if 0 < |∑ i, MixedMode.freq q (mixedIdxMode (l i))| ∧
          |∑ i, MixedMode.freq q (mixedIdxMode (l i))| < thr then ∏ i, ‖γ (l i)‖ else 0) =
        ((Real.sqrt L)⁻¹) ^ t * (if 0 < |∑ i, MixedMode.freq q (mixedIdxMode (l i))| ∧
          |∑ i, MixedMode.freq q (mixedIdxMode (l i))| < thr then
            ∏ i, ‖mixedIdxCoeff q K a₁ a₂ (l i)‖ else 0) := by
      intro l
      split_ifs
      · simp only [hγ, mixedGam, norm_mul, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hσ]
        ring
      · simp
    rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hσ t)
    exact mixed_near_le q η L t T _ Bsp hsp (fun x hx => mixedIdx_admissible q η L K hKD hx)
      (fun ℓ => mixedIdx_level_mass q hq1 η L K a₁ a₂ ha₁ ha₂ hZh3 _ hMz hMo
        (pow_nonneg (Real.log_nonneg hL) _) ℓ)
  -- the total mass
  have htot : (∑ x ∈ T, ‖γ x‖) ^ t ≤ (((Nz : ℝ) + No) * Real.log L ^ 10) ^ t := by
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_ t
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (mixedIdx_total_mass q hq1 η L K a₁ a₂
      ha₁ ha₂ hZh3 _ hMz hMo)
    simp only [hγ, mixedGam, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mixed_sigma_norm hL)
  -- the left side
  have hLHS1 : ∫ n, (ι n : ℂ) * mixedZr P q η L a₁ a₂ n ^ t ∂μ =
      ((sampleMeanR b0 X (fun n =>
        if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
          (mixedZ q η L a₁ a₂ (zeckDigit (intEval P n).toNat) (ordDigit q (intEval P n).toNat) /
            Real.sqrt L) ^ t
        else 0) : ℝ) : ℂ) := by
    rw [← mixed_integral_sampleMeasure_real, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
    simp only [hι, mixedZr]
    split_ifs <;> simp [Complex.ofReal_pow]
  have hLHS2 : ∫ n, ι n ∂μ = mixedResidueMass P q b0 X b := by
    rw [mixed_integral_sampleMeasure_real]
    unfold mixedResidueMass sampleProb
    congr 1
    funext n
    simp only [hι]
    split_ifs <;> rfl
  have hFδ : ∀ δ δ' d, (∀ i, 1 ≤ i → i ≤ H + 1 → δ i = δ' i) →
      (fun δ d => (mixedZ q η L a₁ a₂ δ d / Real.sqrt L) ^ t) δ d =
        (fun δ d => (mixedZ q η L a₁ a₂ δ d / Real.sqrt L) ^ t) δ' d := by
    intro δ δ' d hδ
    have e : ∑ h ∈ zeckRetained η L, ((δ (h - 1) : ℝ) - mixedMuZ) =
        ∑ h ∈ zeckRetained η L, ((δ' (h - 1) : ℝ) - mixedMuZ) :=
      Finset.sum_congr rfl fun h hh => by
        have h3 := hZh3 h hh
        have h4 := (mixed_zeckRetained_mem hh).1
        rw [hδ (h - 1) (by omega) (by rw [hH, zeckModelLength]; omega)]
    show (mixedZ q η L a₁ a₂ δ d / Real.sqrt L) ^ t = (mixedZ q η L a₁ a₂ δ' d / Real.sqrt L) ^ t
    unfold mixedZ
    rw [e]
  have hFd : ∀ δ d d', (∀ j, j < J → d j = d' j) →
      (fun δ d => (mixedZ q η L a₁ a₂ δ d / Real.sqrt L) ^ t) δ d =
        (fun δ d => (mixedZ q η L a₁ a₂ δ d / Real.sqrt L) ^ t) δ d' := by
    intro δ d d' hd
    have e : ∑ j ∈ ordRetained q η L, ((d (j - 1) : ℝ) - mixedMuQ q) =
        ∑ j ∈ ordRetained q η L, ((d' (j - 1) : ℝ) - mixedMuQ q) :=
      Finset.sum_congr rfl fun j hj => by
        have h4 := (mixed_ordRetained_mem hj).1
        rw [hd (j - 1) (by rw [hJ, ordModelLength]; omega)]
    show (mixedZ q η L a₁ a₂ δ d / Real.sqrt L) ^ t = (mixedZ q η L a₁ a₂ δ d' / Real.sqrt L) ^ t
    unfold mixedZ
    rw [e]
  have hLHS3 : mixedE0 q J (fun s V => mixedZ0r q η L a₁ a₂ s V ^ t) =
      ((mixedModelMean q H J (fun δ d => (mixedZ q η L a₁ a₂ δ d / Real.sqrt L) ^ t) : ℝ) : ℂ) := by
    rw [mixed_modelMean_eq q H J _ hFδ hFd]
    congr 1
    funext s V
    simp only [mixedZ0r, Complex.ofReal_pow]
  calc _ = ‖∫ n, (ι n : ℂ) * mixedZr P q η L a₁ a₂ n ^ t ∂μ -
        ((∫ n, ι n ∂μ : ℝ) : ℂ) * mixedE0 q J (fun s V => mixedZ0r q η L a₁ a₂ s V ^ t)‖ := by
        rw [hLHS1, hLHS2, hLHS3, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
    _ ≤ _ := key
    _ ≤ _ := by
        refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left htot hηA)) hnear

end GelfondSarnak.LocalLaws
