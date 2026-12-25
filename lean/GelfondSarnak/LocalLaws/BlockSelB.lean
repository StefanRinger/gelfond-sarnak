import GelfondSarnak.LocalLaws.BlockSelA
import GelfondSarnak.LocalLaws.ToolsReadoutMain

/-!
# The core comparison of Lemma `cllt:blockselected`

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockselected`: replace the `t` cell
indicators by their Fejér smoothings (`readoutSmoothing_holds` for the sample via
`ost_readout_finite` and for the Haar line measure, `readoutProduct_holds` for the
telescoping), expand the product of trigonometric polynomials (each smoothed factor has
coefficient mass at most `(2K+1)²`); along the line `x • l_h` every mode is `e(ux)` with an
integer `u = ∑_j k_j · l_{h_j}`. The mode `u = 0` agrees exactly, the others have chain mean
zero and sample mean at most `η`. At one height no nonzero frequency with `‖k‖ ≤ K < F_h` is a
relation (`blkFreq_ne`, coprimality of `F_h, F_{h+1}`).
* `blk_core`: `|𝔼_X ∏_j 1_j − 𝔼_0 ∏_j 1_j| ≤ C₁ t (K^{-1/8} + K²η) + (2K+1)^{2t} η`.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio
open Classical

/-- The point `x • l_h` of the line on `𝕋²`. -/
def blkZ (h : ℕ) (x : ℝ) : UnitAddTorus (Fin 2) := ostProj (x • lvec fibOneA h)

lemma blkZ_continuous (h : ℕ) : Continuous (blkZ h) := by
  unfold blkZ ostProj
  refine continuous_pi fun i => ?_
  exact (AddCircle.continuous_mk' 1).comp ((continuous_apply i).comp (continuous_id.smul continuous_const))

/-- The integer frequency of `k` along the line: `k · l_h`. -/
def blkFreq (h : ℕ) (k : Fin 2 → ℤ) : ℤ := k 0 * Nat.fib h + k 1 * Nat.fib (h + 1)

lemma blk_lvec (h : ℕ) (hh : 1 ≤ h) : lvec fibOneA h = ![(Nat.fib h : ℝ), (Nat.fib (h + 1) : ℝ)] :=
  (fibInterface_holds.2.2.2.2.2.2 h hh).1

lemma blk_mFourier_line (k : Fin 2 → ℤ) (h : ℕ) (hh : 1 ≤ h) (x : ℝ) :
    mFourier k (blkZ h x) = eR (x * (blkFreq h k : ℝ)) := by
  unfold blkZ
  rw [ost_mFourier_proj, blk_lvec h hh, Fin.sum_univ_two]
  congr 1
  simp [blkFreq]; ring

lemma blkFreq_ne {h K : ℕ} (hh : 1 ≤ h) (hK : K < Nat.fib h) {k : Fin 2 → ℤ} (hk : k ≠ 0)
    (hkK : ∀ i, |k i| ≤ (K : ℤ)) : blkFreq h k ≠ 0 := by
  intro e
  unfold blkFreq at e
  have hcop : IsCoprime (Nat.fib h : ℤ) (Nat.fib (h + 1) : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (by
      rw [Int.gcd_natCast_natCast]; exact Nat.fib_coprime_fib_succ h)
  have hd : (Nat.fib h : ℤ) ∣ k 1 := by
    have : (Nat.fib h : ℤ) ∣ k 1 * Nat.fib (h + 1) := ⟨-k 0, by linarith⟩
    exact hcop.dvd_of_dvd_mul_right this
  have hfpos : 0 < (Nat.fib h : ℤ) := by exact_mod_cast Nat.fib_pos.2 (by omega)
  have h1 : k 1 = 0 := by
    by_contra hne
    have := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)
    have := hkK 1
    omega
  have h0 : k 0 = 0 := by
    rw [h1, zero_mul, add_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact h
    · omega
  exact hk (funext fun i => by fin_cases i <;> simp [h0, h1])

lemma blkFreq_le {h K : ℕ} {k : Fin 2 → ℤ} (hkK : ∀ i, |k i| ≤ (K : ℤ)) :
    (|blkFreq h k| : ℝ) ≤ 2 * K * Nat.fib (h + 1) := by
  unfold blkFreq
  have hf : (Nat.fib h : ℝ) ≤ Nat.fib (h + 1) := by exact_mod_cast Nat.fib_le_fib_succ
  have h0 : (|k 0| : ℝ) ≤ K := by exact_mod_cast hkK 0
  have h1 : (|k 1| : ℝ) ≤ K := by exact_mod_cast hkK 1
  push_cast
  calc |(k 0 : ℝ) * Nat.fib h + k 1 * Nat.fib (h + 1)|
      ≤ |(k 0 : ℝ)| * Nat.fib h + |(k 1 : ℝ)| * Nat.fib (h + 1) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    _ ≤ K * Nat.fib (h + 1) + K * Nat.fib (h + 1) := by
        have : (0 : ℝ) ≤ Nat.fib h := by positivity
        gcongr
    _ = 2 * K * Nat.fib (h + 1) := by ring

lemma blk_eR_prod {t : ℕ} (y : ℝ) (f : Fin t → ℤ) :
    ∏ j, eR (y * (f j : ℝ)) = eR (y * ((∑ j, f j : ℤ) : ℝ)) := by
  unfold eR
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, mul_sum]

lemma blk_int_eR (c : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, eR (x * (c : ℝ)) = if c = 0 then 1 else 0 := by
  by_cases hc : c = 0
  · simp [hc, eR]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    unfold eR
    have hne : (2 * Real.pi * Complex.I * c : ℂ) ≠ 0 := by
      have : (c : ℂ) ≠ 0 := by exact_mod_cast hc
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp_all [Complex.I_ne_zero]
    have e : ∀ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((x * c : ℝ) : ℂ)) =
        Complex.exp ((2 * Real.pi * Complex.I * c) * x) := fun x => by push_cast; ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hne]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * c * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * Complex.I * c * ((1 : ℝ) : ℂ)) = (c : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I c
    rw [h1]; simp

lemma blk_prod_sub_le {t : ℕ} (a b : Fin t → ℂ) (ha : ∀ j, ‖a j‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖∏ j, a j - ∏ j, b j‖ ≤ ∑ j, ‖a j - b j‖ := by
  have := readoutProduct_holds Unit (Measure.dirac ()) (Fin t) univ (fun j _ => a j)
    (fun j _ => b j) 1 zero_le_one (fun _ _ => aestronglyMeasurable_const)
    (fun _ _ => aestronglyMeasurable_const) (fun j _ _ => ha j) (fun j _ _ => hb j)
  simpa [integral_dirac] using this

/-- The smoothed readout as a trigonometric polynomial is measurable. -/
lemma blk_trig_measurable (K : ℕ) (c : (Fin 2 → ℤ) → ℂ) :
    Measurable fun z : UnitAddTorus (Fin 2) => ∑ k ∈ torusBox K, c k * mFourier k z :=
  Finset.measurable_sum _ fun k _ => measurable_const.mul (mFourier k).continuous.measurable

/-- The core of Lemma `cllt:blockselected`: a sample along the line against the Haar circle,
for `t` word readouts, with the readout smoothing `readoutSmoothing_holds` and an
exponential-sum bound `η` for the nonzero integer frequencies up to `2tKF_{H+1}`. -/
theorem blk_core (m : ℕ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (t : ℕ) (lo hc M : Fin t → ℕ) (H K : ℕ)
    (S : Finset ℕ) (ω : ℕ → ℝ) (V : ℕ → ℝ) (η : ℝ),
    (∀ j, 1 ≤ lo j ∧ lo j < hc j ∧ hc j ≤ lo j + m ∧ hc j ≤ H ∧
      M j ∈ topWords fibOneA (lo j) (hc j)) →
    2 ≤ K → (∀ j, K < Nat.fib (hc j)) →
    (∀ n ∈ S, 0 ≤ ω n) → ∑ n ∈ S, ω n = 1 → 0 ≤ η →
    (∀ c : ℤ, c ≠ 0 → (|c| : ℝ) ≤ 2 * t * K * Nat.fib (H + 1) →
      ‖∑ n ∈ S, (ω n : ℂ) * eR (V n * c)‖ ≤ η) →
    ‖∑ n ∈ S, (ω n : ℂ) * ∏ j, blkRd (lo j) (hc j) (M j) (blkZ (hc j) (V n)) -
        ∫ x in Set.Ico (0 : ℝ) 1, ∏ j, blkRd (lo j) (hc j) (M j) (blkZ (hc j) x)‖ ≤
      C₁ * t * ((K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) + (2 * K + 1) ^ (2 * t) * η := by
  obtain ⟨B, hB1, hthick⟩ := blkRd_thick m
  obtain ⟨Cs, hCs0, hsamp⟩ := ost_readout_finite readoutSmoothing_holds (Fin 2)
  obtain ⟨Cc, hCc0, hchain⟩ := readoutSmoothing_holds (Fin 2)
  refine ⟨(Cs + Cc) * B, by positivity, fun t lo hc M H K S ω V η hj hK hKf hω hω1 hη hexp => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set g : Fin t → UnitAddTorus (Fin 2) → ℂ := fun j => blkRd (lo j) (hc j) (M j) with hg
  set G : Fin t → UnitAddTorus (Fin 2) → ℂ := fun j => fejerSmooth K (g j) with hG
  set cf : Fin t → (Fin 2 → ℤ) → ℂ :=
    fun j k => (fejerWeight K k : ℂ) * mFourierCoeff (g j) k with hcf
  have hhc1 : ∀ j, 1 ≤ hc j := fun j => by have := hj j; omega
  have hthick' : ∀ j, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 →
      volume (Metric.thickening δ (ostJump (g j))) ≤ ENNReal.ofReal (B * δ) :=
    fun j δ hδ _ => hthick (lo j) (hc j) (M j) (hj j).1 (hj j).2.1 (hj j).2.2.1 (hj j).2.2.2.2 δ hδ
  have hfreq : ∀ j (k : Fin 2 → ℤ), (∀ i, |k i| ≤ (K : ℤ)) →
      (|blkFreq (hc j) k| : ℝ) ≤ 2 * t * K * Nat.fib (H + 1) := by
    intro j k hk
    have h1 := blkFreq_le (h := hc j) hk
    have h2 : (Nat.fib (hc j + 1) : ℝ) ≤ Nat.fib (H + 1) := by
      exact_mod_cast Nat.fib_mono (by have := hj j; omega)
    have ht : (1 : ℝ) ≤ t := by exact_mod_cast (by have := j.2; omega : 1 ≤ t)
    have : (0 : ℝ) ≤ 2 * K := by positivity
    calc (|blkFreq (hc j) k| : ℝ) ≤ 2 * K * Nat.fib (hc j + 1) := h1
      _ ≤ 2 * K * Nat.fib (H + 1) := by gcongr
      _ ≤ 2 * t * K * Nat.fib (H + 1) := by
          have : (0 : ℝ) ≤ 2 * K * Nat.fib (H + 1) := by positivity
          nlinarith
  -- sample readouts
  have hS : ∀ j, ∑ n ∈ S, ω n * ‖g j (blkZ (hc j) (V n)) - G j (blkZ (hc j) (V n))‖ ≤
        Cs * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) ∧
      (∀ x, ‖G j x‖ ≤ 1) ∧ (∀ x, G j x = ∑ k ∈ torusBox K, cf j k * mFourier k x) ∧
      ∑ k ∈ torusBox K, ‖cf j k‖ ≤ (2 * (K : ℝ) + 1) ^ 2 := by
    intro j
    have := hsamp (g j) B K η S ω (fun n => blkZ (hc j) (V n)) (blkRd_measurable _ _ _)
      (blkRd_norm_le _ _ _) hB1 (hthick' j) hω hω1.le hK (fun k hk hkK => by
        have e : ∀ n, mFourier k (blkZ (hc j) (V n)) = eR (V n * (blkFreq (hc j) k : ℝ)) :=
          fun n => blk_mFourier_line k (hc j) (hhc1 j) (V n)
        simp only [e]
        exact hexp _ (blkFreq_ne (hhc1 j) (hKf j) hk hkK) (hfreq j k hkK))
    rw [Fintype.card_fin] at this
    exact this
  -- chain readouts
  have hmeasZ : ∀ j, Measurable (blkZ (hc j)) := fun j => (blkZ_continuous _).measurable
  have hC : ∀ j, ∫ x in Set.Ico (0 : ℝ) 1, ‖g j (blkZ (hc j) x) - G j (blkZ (hc j) x)‖ ≤
      Cc * (B * (K : ℝ) ^ (-(1 / 8 : ℝ))) := by
    intro j
    set ν := Measure.map (blkZ (hc j)) (volume.restrict (Set.Ico (0 : ℝ) 1))
    have hν : ν Set.univ ≤ 1 := by
      rw [Measure.map_apply (hmeasZ j) MeasurableSet.univ]; simp
    have hfour : ∀ k : Fin 2 → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
        ‖∫ z, mFourier k z ∂ν‖ ≤ 0 := by
      intro k hk hkK
      rw [integral_map (hmeasZ j).aemeasurable (mFourier k).continuous.aestronglyMeasurable]
      simp only [blk_mFourier_line k (hc j) (hhc1 j)]
      rw [blk_int_eR, ite_eq_right_of_eq_false _ _ (eq_false (blkFreq_ne (hhc1 j) (hKf j) hk hkK))]
      simp
    obtain ⟨h1, -, -, -⟩ := hchain (g j) (ostJump (g j)) B ν K 0 (blkRd_measurable _ _ _)
      (blkRd_norm_le _ _ _) (ostJump_closed _) (ostJump_const _) hB1 (hthick' j) hν hK hfour
    have hGm : Measurable (G j) := by
      have : G j = fun z => ∑ k ∈ torusBox K, cf j k * mFourier k z := funext (hS j).2.2.1
      rw [this]; exact blk_trig_measurable K (cf j)
    have e : ∫ z, ‖g j z - G j z‖ ∂ν =
        ∫ x in Set.Ico (0 : ℝ) 1, ‖g j (blkZ (hc j) x) - G j (blkZ (hc j) x)‖ :=
      integral_map (hmeasZ j).aemeasurable
        (((blkRd_measurable _ _ _).sub hGm).norm.aestronglyMeasurable)
    rw [← e]
    have := le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1
    simpa using this
  have hGform : ∀ j, G j = fun z => ∑ k ∈ torusBox K, cf j k * mFourier k z :=
    fun j => funext (hS j).2.2.1
  have hGm : ∀ j, Measurable (G j) := fun j => by rw [hGform j]; exact blk_trig_measurable K (cf j)
  have hgn : ∀ j z, ‖g j z‖ ≤ 1 := fun j z => blkRd_norm_le _ _ _ z
  have hGn : ∀ j z, ‖G j z‖ ≤ 1 := fun j => (hS j).2.1
  -- integrability on the circle
  have hint : ∀ f : Fin t → UnitAddTorus (Fin 2) → ℂ, (∀ j, Measurable (f j)) →
      (∀ j z, ‖f j z‖ ≤ 1) → Integrable (fun x => ∏ j, f j (blkZ (hc j) x))
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    intro f hfm hfn
    refine Integrable.of_bound (Finset.measurable_prod _ fun j _ =>
      (hfm j).comp (hmeasZ j)).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hfn j _)
  -- (1) the sample smoothing error
  have h1 : ‖∑ n ∈ S, (ω n : ℂ) * ∏ j, g j (blkZ (hc j) (V n)) -
      ∑ n ∈ S, (ω n : ℂ) * ∏ j, G j (blkZ (hc j) (V n))‖ ≤
      t * (Cs * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η)) := by
    rw [← sum_sub_distrib]
    calc ‖∑ n ∈ S, ((ω n : ℂ) * ∏ j, g j (blkZ (hc j) (V n)) -
          (ω n : ℂ) * ∏ j, G j (blkZ (hc j) (V n)))‖
        ≤ ∑ n ∈ S, ω n * ∑ j, ‖g j (blkZ (hc j) (V n)) - G j (blkZ (hc j) (V n))‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hω n hn)]
          exact mul_le_mul_of_nonneg_left (blk_prod_sub_le _ _ (fun j => hgn j _)
            (fun j => hGn j _)) (hω n hn)
      _ = ∑ j, ∑ n ∈ S, ω n * ‖g j (blkZ (hc j) (V n)) - G j (blkZ (hc j) (V n))‖ := by
          simp_rw [mul_sum]; exact sum_comm
      _ ≤ ∑ _j : Fin t, Cs * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) :=
          sum_le_sum fun j _ => (hS j).1
      _ = t * (Cs * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η)) := by
          simp
  -- (3) the circle smoothing error
  have h3 : ‖(∫ x in Set.Ico (0 : ℝ) 1, ∏ j, G j (blkZ (hc j) x)) -
      ∫ x in Set.Ico (0 : ℝ) 1, ∏ j, g j (blkZ (hc j) x)‖ ≤
      t * (Cc * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)))) := by
    rw [← integral_sub (hint G hGm hGn) (hint g (fun j => blkRd_measurable _ _ _) hgn)]
    have hint2 : ∀ j, Integrable (fun x => ‖g j (blkZ (hc j) x) - G j (blkZ (hc j) x)‖)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      intro j
      refine Integrable.of_bound ((((blkRd_measurable _ _ _).comp (hmeasZ j)).sub
        ((hGm j).comp (hmeasZ j))).norm.aestronglyMeasurable) 2 (ae_of_all _ fun x => ?_)
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (by linarith [hgn j (blkZ (hc j) x), hGn j (blkZ (hc j) x)])
    calc ‖∫ x in Set.Ico (0 : ℝ) 1, (∏ j, G j (blkZ (hc j) x) - ∏ j, g j (blkZ (hc j) x))‖
        ≤ ∫ x in Set.Ico (0 : ℝ) 1, ‖∏ j, G j (blkZ (hc j) x) - ∏ j, g j (blkZ (hc j) x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ico (0 : ℝ) 1, ∑ j, ‖g j (blkZ (hc j) x) - G j (blkZ (hc j) x)‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
            (integrable_finsetSum _ fun j _ => hint2 j) (ae_of_all _ fun x => ?_)
          simp only
          rw [norm_sub_rev]
          exact blk_prod_sub_le _ _ (fun j => hgn j _) (fun j => hGn j _)
      _ = ∑ j, ∫ x in Set.Ico (0 : ℝ) 1, ‖g j (blkZ (hc j) x) - G j (blkZ (hc j) x)‖ :=
          integral_finsetSum _ fun j _ => hint2 j
      _ ≤ ∑ _j : Fin t, Cc * (B * (K : ℝ) ^ (-(1 / 8 : ℝ))) := sum_le_sum fun j _ => hC j
      _ = t * (Cc * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)))) := by simp
  -- (2) the main terms
  set P := Fintype.piFinset fun _ : Fin t => (torusBox K : Finset (Fin 2 → ℤ)) with hP
  set u : (Fin t → Fin 2 → ℤ) → ℤ := fun p => ∑ j, blkFreq (hc j) (p j) with hu
  set A : (Fin t → Fin 2 → ℤ) → ℂ := fun p => ∏ j, cf j (p j) with hA
  have hexpand : ∀ y : ℝ, ∏ j, G j (blkZ (hc j) y) = ∑ p ∈ P, A p * eR (y * (u p : ℝ)) := by
    intro y
    simp only [hGform]
    rw [Finset.prod_univ_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [prod_mul_distrib]
    simp only [blk_mFourier_line _ _ (hhc1 _)]
    rw [blk_eR_prod]
  have hbox : ∀ p ∈ P, ∀ j i, |p j i| ≤ (K : ℤ) := by
    intro p hp j i
    have := Fintype.mem_piFinset.1 hp j
    simp only [torusBox, Fintype.mem_piFinset, Finset.mem_Icc] at this
    exact abs_le.2 (this i)
  have hfreq1 : ∀ j (k : Fin 2 → ℤ), (∀ i, |k i| ≤ (K : ℤ)) →
      (|blkFreq (hc j) k| : ℝ) ≤ 2 * K * Nat.fib (H + 1) := by
    intro j k hk
    have h2 : (Nat.fib (hc j + 1) : ℝ) ≤ Nat.fib (H + 1) := by
      exact_mod_cast Nat.fib_mono (by have := hj j; omega)
    have : (0 : ℝ) ≤ 2 * K := by positivity
    exact (blkFreq_le hk).trans (by gcongr)
  have hub : ∀ p ∈ P, (|u p| : ℝ) ≤ 2 * t * K * Nat.fib (H + 1) := by
    intro p hp
    have : (|u p| : ℝ) ≤ ∑ j, (|blkFreq (hc j) (p j)| : ℝ) := by
      simp only [hu]; push_cast; exact Finset.abs_sum_le_sum_abs _ _
    refine this.trans ((sum_le_sum fun j _ => hfreq1 j (p j) (hbox p hp j)).trans ?_)
    simp; ring_nf; rfl
  have h2 : ‖∑ n ∈ S, (ω n : ℂ) * ∏ j, G j (blkZ (hc j) (V n)) -
      ∫ x in Set.Ico (0 : ℝ) 1, ∏ j, G j (blkZ (hc j) x)‖ ≤ (2 * K + 1) ^ (2 * t) * η := by
    have eX : ∑ n ∈ S, (ω n : ℂ) * ∏ j, G j (blkZ (hc j) (V n)) =
        ∑ p ∈ P, A p * ∑ n ∈ S, (ω n : ℂ) * eR (V n * (u p : ℝ)) := by
      simp only [hexpand, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun n _ => by ring
    have e0 : ∫ x in Set.Ico (0 : ℝ) 1, ∏ j, G j (blkZ (hc j) x) =
        ∑ p ∈ P, A p * (if u p = 0 then 1 else 0) := by
      simp only [hexpand]
      rw [integral_finsetSum]
      · refine sum_congr rfl fun p _ => ?_
        rw [integral_const_mul, blk_int_eR]
      · intro p _
        refine Integrable.const_mul ?_ _
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold eR; fun_prop)) 1
          (ae_of_all _ fun x => ?_)
        rw [ost_eR_norm]
    rw [eX, e0, ← sum_sub_distrib]
    calc ‖∑ p ∈ P, (A p * ∑ n ∈ S, (ω n : ℂ) * eR (V n * (u p : ℝ)) -
          A p * (if u p = 0 then 1 else 0))‖
        ≤ ∑ p ∈ P, ‖A p‖ * η := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
          rw [← mul_sub, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          by_cases hu0 : u p = 0
          · rw [hu0]
            simp only [Int.cast_zero, mul_zero, ↓reduceIte]
            have : eR 0 = 1 := by simp [eR]
            simp only [this, mul_one]
            rw [show ∑ n ∈ S, (ω n : ℂ) = ((∑ n ∈ S, ω n : ℝ) : ℂ) by push_cast; rfl, hω1]
            simp [hη]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hu0), sub_zero]
            exact hexp _ hu0 (hub p hp)
      _ = η * ∏ j, ∑ k ∈ torusBox K, ‖cf j k‖ := by
          rw [← sum_mul, mul_comm]
          congr 1
          simp only [hA, norm_prod]
          rw [Finset.prod_univ_sum]
      _ ≤ η * ∏ _j : Fin t, (2 * (K : ℝ) + 1) ^ 2 := by
          gcongr with j
          exact (hS j).2.2.2
      _ = (2 * K + 1) ^ (2 * t) * η := by
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 t, mul_comm]
  -- combine
  have htri : ‖∑ n ∈ S, (ω n : ℂ) * ∏ j, g j (blkZ (hc j) (V n)) -
        ∫ x in Set.Ico (0 : ℝ) 1, ∏ j, g j (blkZ (hc j) x)‖ ≤
      ‖∑ n ∈ S, (ω n : ℂ) * ∏ j, g j (blkZ (hc j) (V n)) -
          ∑ n ∈ S, (ω n : ℂ) * ∏ j, G j (blkZ (hc j) (V n))‖ +
        (‖∑ n ∈ S, (ω n : ℂ) * ∏ j, G j (blkZ (hc j) (V n)) -
          ∫ x in Set.Ico (0 : ℝ) 1, ∏ j, G j (blkZ (hc j) x)‖ +
        ‖(∫ x in Set.Ico (0 : ℝ) 1, ∏ j, G j (blkZ (hc j) x)) -
          ∫ x in Set.Ico (0 : ℝ) 1, ∏ j, g j (blkZ (hc j) x)‖) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (∑ n ∈ S, (ω n : ℂ) * ∏ j, G j (blkZ (hc j) (V n))) _).trans ?_
    exact add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
  have hfinal : ‖∑ n ∈ S, (ω n : ℂ) * ∏ j, g j (blkZ (hc j) (V n)) -
        ∫ x in Set.Ico (0 : ℝ) 1, ∏ j, g j (blkZ (hc j) x)‖ ≤
      t * (Cs * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η)) +
        (2 * K + 1) ^ (2 * t) * η + t * (Cc * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)))) := by
    linarith
  refine hfinal.trans ?_
  have hKp : (0 : ℝ) ≤ (K : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 * η := by positivity
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have e1 : Cs * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) ≤
      Cs * B * ((K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) := by
    have : (K : ℝ) ^ 2 * η ≤ B * ((K : ℝ) ^ 2 * η) := le_mul_of_one_le_left hK2 hB1
    nlinarith
  have e2 : Cc * (B * (K : ℝ) ^ (-(1 / 8 : ℝ))) ≤
      Cc * B * ((K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) := by
    have : 0 ≤ Cc * B := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left e1 ht0
  have := mul_le_mul_of_nonneg_left e2 ht0
  nlinarith

end GelfondSarnak.LocalLaws
