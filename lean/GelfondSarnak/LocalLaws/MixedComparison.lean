import GelfondSarnak.LocalLaws.MixedModelMeasure
import GelfondSarnak.LocalLaws.MixedOffCentre

/-!
# Mixed laws: the moment comparison of Section `cllt:mixed-inversion`

"For directions `(a₁, a₂) = (θ, α)/u_*` with `u_* = max(|θ|, |α|)`, apply the directional form of
Lemma `a:central-comparison` with the selector `1_{E_b}`, multiplier `R_b(X)`, `M = 6` and
`C₀ = 3C₁`. Lemma `cllt:jointmom` gives the weighted moment errors in its second regime. Summing
its weighted estimates over the `d_q` fixed classes gives the unweighted even comparison."

`mixedCentralComparison_of_moments` derives `MixedCentralComparisonStatement` from
`CentralComparisonDirectionalStatement`, `MixedMomentsStatement` and the moment bound
of `MixedModelStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory Filter
open scoped BigOperators

/-! ## Auxiliary identities -/

theorem mixed_sampleMean_ofReal (b : Bool) (X : ℝ) (f : ℕ → ℝ) :
    sampleMean b X (fun n => ((f n : ℝ) : ℂ)) = ((sampleMeanR b X f : ℝ) : ℂ) := by
  unfold sampleMean sampleMeanR
  push_cast
  rfl

/-- The real residue decomposition. -/
theorem mixed_sum_residue_indicator_real (d : ℕ) (hd : 1 ≤ d) (v : ℤ) :
    ∑ b ∈ Finset.range d, (if v ≡ (b : ℤ) [ZMOD (d : ℤ)] then (1 : ℝ) else 0) = 1 := by
  have h := mixed_sum_residue_indicator d hd v
  have : ((∑ b ∈ Finset.range d, (if v ≡ (b : ℤ) [ZMOD (d : ℤ)] then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((1 : ℝ) : ℂ) := by
    push_cast
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  exact_mod_cast this

theorem mixed_sampleMeanR_residue_sum (P : Polynomial ℚ) {q : ℕ} (hq : 2 ≤ q) (b : Bool) (X : ℝ)
    (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (q - 1), sampleMeanR b X (fun n =>
      if intEval P n ≡ (r : ℤ) [ZMOD ((q : ℤ) - 1)] then f n else 0) = sampleMeanR b X f := by
  have h2 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  unfold sampleMeanR
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hsum := mixed_sum_residue_indicator_real (q - 1) (by omega) (intEval P n)
  rw [h2] at hsum
  calc ∑ r ∈ Finset.range (q - 1), (if intEval P n ≡ (r : ℤ) [ZMOD ((q : ℤ) - 1)] then f n else 0)
      = ∑ r ∈ Finset.range (q - 1),
          (if intEval P n ≡ (r : ℤ) [ZMOD ((q : ℤ) - 1)] then (1 : ℝ) else 0) * f n :=
        Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    _ = f n := by rw [← Finset.sum_mul, hsum, one_mul]

/-- `K exp(−c (log L)²/log log L) ≤ 1` eventually. -/
theorem mixed_eventually_exp_loglog_le (K c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, K * Real.exp (-(c * Real.log L ^ 2 / Real.log (Real.log L))) ≤ 1 := by
  have h1 : Tendsto (fun L : ℝ => Real.exp (c * Real.log L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop hc)
  filter_upwards [h1.eventually (eventually_ge_atTop (max K 1)),
    eventually_ge_atTop (Real.exp (Real.exp 1))] with L hL hLe
  have hL1 : 1 < L := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (Real.exp 1)
    have := Real.exp_pos 1
    linarith) hLe
  have hlogL : Real.exp 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hLe
  have hlogpos : 0 < Real.log L := lt_of_lt_of_le (Real.exp_pos 1) hlogL
  have hll : 1 ≤ Real.log (Real.log L) := by
    rw [Real.le_log_iff_exp_le hlogpos]; exact hlogL
  have hll2 : Real.log (Real.log L) ≤ Real.log L := by
    have := Real.log_le_sub_one_of_pos hlogpos
    linarith
  have hratio : Real.log L ≤ Real.log L ^ 2 / Real.log (Real.log L) := by
    rw [le_div_iff₀ (by linarith), sq]
    exact mul_le_mul_of_nonneg_left hll2 hlogpos.le
  have hexp : Real.exp (-(c * Real.log L ^ 2 / Real.log (Real.log L))) ≤
      Real.exp (-(c * Real.log L)) := by
    apply Real.exp_le_exp.mpr
    have : c * Real.log L ≤ c * (Real.log L ^ 2 / Real.log (Real.log L)) :=
      mul_le_mul_of_nonneg_left hratio hc.le
    rw [mul_div_assoc]; linarith
  have hK : K ≤ Real.exp (c * Real.log L) := le_trans (le_max_left _ _) hL
  have hpos := Real.exp_pos (-(c * Real.log L ^ 2 / Real.log (Real.log L)))
  calc K * Real.exp (-(c * Real.log L ^ 2 / Real.log (Real.log L)))
      ≤ Real.exp (c * Real.log L) * Real.exp (-(c * Real.log L)) := by
        rcases le_or_gt K 0 with hK0 | hK0
        · have : K * Real.exp (-(c * Real.log L ^ 2 / Real.log (Real.log L))) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hK0 hpos.le
          have : 0 ≤ Real.exp (c * Real.log L) * Real.exp (-(c * Real.log L)) := by positivity
          linarith
        · exact mul_le_mul hK hexp hpos.le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem mixed_sampleMeanR_mul (b : Bool) (X k : ℝ) (f : ℕ → ℝ) :
    sampleMeanR b X (fun n => k * f n) = k * sampleMeanR b X f := by
  unfold sampleMeanR
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

theorem mixedModelMean_mul (q H J : ℕ) (k : ℝ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) :
    mixedModelMean q H J (fun δ d => k * F δ d) = k * mixedModelMean q H J F := by
  unfold mixedModelMean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem mixed_sampleMeanR_one (b : Bool) {X : ℝ} (hX : 2 ≤ X) :
    sampleMeanR b X (fun _ => 1) = 1 := by
  unfold sampleMeanR
  simp only [mul_one]
  rw [mixed_sum_sampleWeight, inv_mul_cancel₀ (mixed_sampleSize_pos b hX).ne']

theorem mixedModelMeanC_one {q : ℕ} (hq : 1 ≤ q) (H J : ℕ) :
    mixedModelMeanC q H J (fun _ _ => 1) = 1 := by
  haveI := mixedModelMeasure_isProbabilityMeasure hq H J
  rw [← mixed_integral_modelMeasure_complex q H J (fun _ _ => (1 : ℂ))]
  simp

/-- The retained centred sums as a vector `(Z_z, Z_q)`. -/
def mixedZvec (q : ℕ) (η L : ℝ) (δ d : ℕ → ℕ) : Fin 2 → ℝ :=
  ![∑ h ∈ zeckRetained η L, ((δ (h - 1) : ℝ) - mixedMuZ),
    ∑ j ∈ ordRetained q η L, ((d (j - 1) : ℝ) - mixedMuQ q)]

theorem mixedZvec_dir (q : ℕ) (η L a₁ a₂ : ℝ) (δ d : ℕ → ℕ) :
    ∑ i, ![a₁, a₂] i * mixedZvec q η L δ d i = mixedZ q η L a₁ a₂ δ d := by
  simp [mixedZvec, mixedZ, Fin.sum_univ_two]

theorem mixedZ_smul (q : ℕ) (η L u a₁ a₂ : ℝ) (δ d : ℕ → ℕ) :
    u * mixedZ q η L a₁ a₂ δ d = mixedZ q η L (u * a₁) (u * a₂) δ d := by
  unfold mixedZ; ring

/-- Paper: Section `cllt:mixed-inversion`, the moment comparison, from Lemma
`a:central-comparison` (directional form), Lemma `cllt:jointmom` and the model moment bound. -/
theorem mixedCentralComparison_of_moments (hD : CentralComparisonDirectionalStatement)
    (hMo : MixedMomentsStatement) (hM : MixedModelStatement) :
    MixedCentralComparisonStatement := by
  intro P hP hdeg hlead q hq primeStarts η hη hη4 Cstar hCstar
  obtain ⟨c, hc, hMom⟩ := hMo P hP hdeg hlead q hq primeStarts η hη hη4
  obtain ⟨Cm, Lm, hCm⟩ := hM q hq η hη hη4 Cstar hCstar
  set Cmod := 2 * (|Cm| + 1) with hCmod
  obtain ⟨C₁₀, hC₁₀⟩ := hD Cstar 6 Cmod (c / 2) hCstar (by norm_num) (by positivity)
    (by positivity)
  set C₁ := max C₁₀ 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  obtain ⟨A, L₀, hA⟩ := hC₁₀ C₁ (le_max_left _ _)
  obtain ⟨Cmo, Xmo, hMom'⟩ := hMom (3 * C₁) (by positivity)
  set s := P.natDegree with hs
  have hq1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hLt := mixed_tendsto_L (s := s) hdeg
  have hev : ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ Xmo ≤ X ∧ L₀ ≤ mixedL s X ∧ Lm ≤ mixedL s X ∧
      Real.exp 2 ≤ mixedL s X ∧
      ((q : ℝ) - 1) * |Cmo| * Real.exp (-((c / 2) * Real.log (mixedL s X) ^ 2 /
        Real.log (Real.log (mixedL s X)))) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop Xmo,
      hLt.eventually (eventually_ge_atTop L₀), hLt.eventually (eventually_ge_atTop Lm),
      hLt.eventually (eventually_ge_atTop (Real.exp 2)),
      hLt.eventually (mixed_eventually_exp_loglog_le (((q : ℝ) - 1) * |Cmo|) (c / 2)
        (by positivity))] with X h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  refine ⟨|A|, X₁, fun X hX b θ α hθ hα => ?_⟩
  obtain ⟨hX2, hXmo, hL0, hLm, hLe2, hsmall⟩ := hX₁ X hX
  set L := mixedL s X with hL
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hLe2
  have hlogL : 2 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hLpos]; exact hLe2
  set H := zeckModelLength L
  set J := ordModelLength q L
  set R := mixedResidueMass P q primeStarts X b with hR
  have hR0 : 0 ≤ R := mixed_sampleProb_nonneg _ _ _
  have hR1 : R ≤ 1 := mixed_sampleProb_le_one _ hX2 _
  have hRind : R = sampleMeanR primeStarts X
      (fun n => if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then 1 else 0) := by
    rw [hR, mixedResidueMass, mixed_sampleProb_eq]
  set u := max |θ| |α| with hu
  have hu0 : 0 ≤ u := le_trans (abs_nonneg _) (le_max_left _ _)
  have hL6 : 0 ≤ L ^ (-(6 : ℝ)) := by positivity
  by_cases hu0' : u = 0
  · -- the zero frequency
    have hθ0 : θ = 0 := by
      have := le_max_left |θ| |α|; rw [← hu, hu0'] at this; exact abs_eq_zero.mp
        (le_antisymm this (abs_nonneg _))
    have hα0 : α = 0 := by
      have := le_max_right |θ| |α|; rw [← hu, hu0'] at this; exact abs_eq_zero.mp
        (le_antisymm this (abs_nonneg _))
    subst hθ0 hα0
    have hz : ∀ δ d : ℕ → ℕ, mixedZ q η L 0 0 δ d = 0 := fun δ d => by simp [mixedZ]
    simp only [hz, mixed_eR_zero]
    rw [mixedModelMeanC_one (by omega)]
    have h1 : sampleMean primeStarts X (fun n =>
        if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then (1 : ℂ) else 0) = (R : ℂ) := by
      rw [hRind, ← mixed_sampleMean_ofReal]
      congr 1; funext n; split_ifs <;> simp
    rw [h1, mul_one, sub_self, norm_zero]
    positivity
  have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
  -- the setting of `a:central-comparison`
  haveI := mixedSampleMeasure_isProbabilityMeasure primeStarts hX2
  haveI := mixedModelMeasure_isProbabilityMeasure (show 1 ≤ q by omega) H J
  set r := centralOrder C₁ L with hr
  have hClog : 2 ≤ C₁ * Real.log L := by nlinarith
  have hr1 : 1 ≤ r := by
    rw [hr, centralOrder]; exact Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
  have hr2 : (2 * r : ℝ) ≤ 3 * C₁ * Real.log L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C₁ * Real.log L by linarith)
    rw [hr, centralOrder]
    push_cast
    linarith
  set bv : Fin 2 → ℝ := ![θ / u, α / u] with hbv
  have hb : ∀ i, |bv i| ≤ 1 := by
    intro i
    fin_cases i
    · show |θ / u| ≤ 1
      rw [abs_div, abs_of_pos hupos, div_le_one hupos]; exact le_max_left _ _
    · show |α / u| ≤ 1
      rw [abs_div, abs_of_pos hupos, div_le_one hupos]; exact le_max_right _ _
  set Xv : ℕ → Fin 2 → ℝ := fun n =>
    mixedZvec q η L (zeckDigit (intEval P n).toNat) (ordDigit q (intEval P n).toNat) with hXv
  set Yv : MixedModelSpace q H J → Fin 2 → ℝ := fun ω =>
    mixedZvec q η L (mixedModelDigitsZ ω) (mixedModelDigitsQ ω) with hYv
  set χ : ℕ → ℂ := fun n => if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then 1 else 0 with hχ
  set Zb : ℕ → ℝ := fun n => mixedZ q η L (θ / u) (α / u) (zeckDigit (intEval P n).toNat)
    (ordDigit q (intEval P n).toNat) with hZb
  have hXdir : ∀ n, ∑ i, bv i * Xv n i = Zb n := fun n => mixedZvec_dir _ _ _ _ _ _ _
  have hYdir : ∀ ω, ∑ i, bv i * Yv ω i =
      mixedZ q η L (θ / u) (α / u) (mixedModelDigitsZ ω) (mixedModelDigitsQ ω) :=
    fun ω => mixedZvec_dir _ _ _ _ _ _ _
  have hχnorm : ∀ n, ‖χ n‖ ≤ 1 := fun n => by simp only [hχ]; split_ifs <;> simp
  have hanorm : ‖(R : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0]; exact hR1
  have hχint : ∫ n, χ n ∂(mixedSampleMeasure primeStarts X) = (R : ℂ) := by
    rw [mixed_integral_sampleMeasure_complex, hRind, ← mixed_sampleMean_ofReal]
    congr 1; funext n; simp only [hχ]; split_ifs <;> simp
  -- the moment errors
  set ε := Real.exp (-((c / 2) * Real.log L ^ 2 / Real.log (Real.log L))) with hε
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hεc : Real.exp (-(c * Real.log L ^ 2 / Real.log (Real.log L))) = ε * ε := by
    rw [hε, ← Real.exp_add]; congr 1; ring
  have hsmall' : ((q : ℝ) - 1) * |Cmo| * ε ≤ 1 := hsmall
  have hCε : |Cmo| * ε ≤ 1 := by
    have : |Cmo| * ε ≤ ((q : ℝ) - 1) * |Cmo| * ε := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hq1
    linarith
  have hweighted : ∀ (b' : ℤ) (j : ℕ), 1 ≤ j → (j : ℝ) ≤ 3 * C₁ * Real.log L →
      |sampleMeanR primeStarts X (fun n =>
          if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then Zb n ^ j else 0) -
        mixedResidueMass P q primeStarts X b' *
          mixedModelMean q H J (fun δ d => mixedZ q η L (θ / u) (α / u) δ d ^ j)| ≤
        L ^ ((j : ℝ) / 2) * |Cmo| * (ε * ε) := by
    intro b' j hj1 hj
    have h := hMom' X hXmo b' (θ / u) (α / u) (hb 0) (hb 1) j hj1 hj
    have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
    have hscale : ∀ z : ℝ, (z / Real.sqrt L) ^ j = (Real.sqrt L ^ j)⁻¹ * z ^ j := by
      intro z; rw [div_pow]; field_simp
    have e1 : sampleMeanR primeStarts X (fun n =>
        if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then
          (mixedZ q η L (θ / u) (α / u) (zeckDigit (intEval P n).toNat)
            (ordDigit q (intEval P n).toNat) / Real.sqrt L) ^ j else 0) =
        (Real.sqrt L ^ j)⁻¹ * sampleMeanR primeStarts X (fun n =>
          if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then Zb n ^ j else 0) := by
      rw [← mixed_sampleMeanR_mul]
      congr 1; funext n; split_ifs <;> simp [hscale, hZb]
    have e2 : mixedModelMean q H J (fun δ d => (mixedZ q η L (θ / u) (α / u) δ d /
        Real.sqrt L) ^ j) = (Real.sqrt L ^ j)⁻¹ *
        mixedModelMean q H J (fun δ d => mixedZ q η L (θ / u) (α / u) δ d ^ j) := by
      rw [← mixedModelMean_mul]
      congr 1; funext δ d; rw [hscale]
    rw [e1, e2] at h
    have hpow : Real.sqrt L ^ j = L ^ ((j : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; ring_nf
    have hpj : 0 < Real.sqrt L ^ j := pow_pos hsq j
    have heq : sampleMeanR primeStarts X (fun n =>
          if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then Zb n ^ j else 0) -
        mixedResidueMass P q primeStarts X b' *
          mixedModelMean q H J (fun δ d => mixedZ q η L (θ / u) (α / u) δ d ^ j) =
        Real.sqrt L ^ j * ((Real.sqrt L ^ j)⁻¹ * sampleMeanR primeStarts X (fun n =>
          if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then Zb n ^ j else 0) -
          mixedResidueMass P q primeStarts X b' * ((Real.sqrt L ^ j)⁻¹ *
          mixedModelMean q H J (fun δ d => mixedZ q η L (θ / u) (α / u) δ d ^ j))) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hpj]
    refine (mul_le_mul_of_nonneg_left h hpj.le).trans ?_
    rw [hpow, hεc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hErr : CentralMomentErrors (mixedSampleMeasure primeStarts X) (mixedModelMeasure q H J)
      (fun n => ∑ i, bv i * Xv n i) (fun ω => ∑ i, bv i * Yv ω i) χ (R : ℂ) r
      (centralRegimeTwo (c / 2) L) := by
    constructor
    · intro j hj1 hj2
      simp only [hXdir, hYdir]
      rw [mixed_integral_sampleMeasure_complex,
        mixed_integral_modelMeasure_real q H J (fun δ d => mixedZ q η L (θ / u) (α / u) δ d ^ j)]
      have hcast : sampleMean primeStarts X (fun n => χ n * ((Zb n ^ j : ℝ) : ℂ)) =
          ((sampleMeanR primeStarts X (fun n =>
            if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then Zb n ^ j else 0) : ℝ) : ℂ) := by
        rw [← mixed_sampleMean_ofReal]
        congr 1; funext n; simp only [hχ]; split_ifs <;> simp
      rw [hcast, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hj' : (j : ℝ) ≤ 3 * C₁ * Real.log L := by
        have : (j : ℝ) < 2 * r := by exact_mod_cast hj2
        linarith
      refine (hweighted b j hj1 hj').trans ?_
      unfold centralRegimeTwo
      rw [show -(c / 2) * Real.log L ^ 2 / Real.log (Real.log L) =
        -((c / 2) * Real.log L ^ 2 / Real.log (Real.log L)) by ring, ← hε]
      have : 0 ≤ L ^ ((j : ℝ) / 2) := by positivity
      calc L ^ ((j : ℝ) / 2) * |Cmo| * (ε * ε) = L ^ ((j : ℝ) / 2) * ε * (|Cmo| * ε) := by ring
        _ ≤ L ^ ((j : ℝ) / 2) * ε * 1 := by gcongr
        _ = L ^ ((j : ℝ) / 2) * ε := mul_one _
    · simp only [hXdir, hYdir]
      rw [mixed_integral_sampleMeasure_real,
        mixed_integral_modelMeasure_real q H J
          (fun δ d => mixedZ q η L (θ / u) (α / u) δ d ^ (2 * r))]
      rw [← mixed_sampleMeanR_residue_sum P hq primeStarts X (fun n => Zb n ^ (2 * r))]
      have hRsum : ∑ b' ∈ Finset.range (q - 1), mixedResidueMass P q primeStarts X b' = 1 := by
        have := mixed_sampleMeanR_residue_sum P hq primeStarts X (fun _ => (1 : ℝ))
        rw [mixed_sampleMeanR_one primeStarts hX2] at this
        rw [← this]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [mixedResidueMass, mixed_sampleProb_eq]
      have hsplit : mixedModelMean q H J (fun δ d => mixedZ q η L (θ / u) (α / u) δ d ^ (2 * r)) =
          ∑ b' ∈ Finset.range (q - 1), mixedResidueMass P q primeStarts X (b' : ℤ) *
            mixedModelMean q H J (fun δ d => mixedZ q η L (θ / u) (α / u) δ d ^ (2 * r)) := by
        rw [← Finset.sum_mul, hRsum, one_mul]
      rw [hsplit, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h2r : ((2 * r : ℕ) : ℝ) ≤ 3 * C₁ * Real.log L := by push_cast; linarith
      have hterm := fun b' (_ : b' ∈ Finset.range (q - 1)) =>
        hweighted (b' : ℤ) (2 * r) (by omega) h2r
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      unfold centralRegimeTwo
      rw [show -(c / 2) * Real.log L ^ 2 / Real.log (Real.log L) =
        -((c / 2) * Real.log L ^ 2 / Real.log (Real.log L)) by ring, ← hε]
      have : 0 ≤ L ^ (((2 * r : ℕ) : ℝ) / 2) := by positivity
      calc ((q : ℝ) - 1) * (L ^ (((2 * r : ℕ) : ℝ) / 2) * |Cmo| * (ε * ε))
          = L ^ (((2 * r : ℕ) : ℝ) / 2) * ε * (((q : ℝ) - 1) * |Cmo| * ε) := by ring
        _ ≤ L ^ (((2 * r : ℕ) : ℝ) / 2) * ε * 1 := by gcongr
        _ = L ^ (((2 * r : ℕ) : ℝ) / 2) * ε := mul_one _
  -- the moment bound of the model
  have hYmom : ∫ ω, |∑ i, bv i * Yv ω i| ^ (2 * r) ∂(mixedModelMeasure q H J) ≤
      4 * (Cmod * L) ^ r * (r.factorial : ℝ) := by
    simp only [hYdir]
    rw [mixed_integral_modelMeasure_real q H J
      (fun δ d => |mixedZ q η L (θ / u) (α / u) δ d| ^ (2 * r))]
    refine ((hCm L hLm).1 (θ / u) (α / u) (hb 0) (hb 1) r hr1).trans ?_
    have hCL : |Cm * L| ≤ (|Cm| + 1) * L := by
      rw [abs_mul, abs_of_pos hLpos]; nlinarith
    have h1 : (Cm * L) ^ r ≤ ((|Cm| + 1) * L) ^ r :=
      (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hCL r)
    have h2 : (8 : ℝ) * ((|Cm| + 1) * L) ^ r ≤ 4 * (Cmod * L) ^ r := by
      have : (2 : ℝ) ≤ 2 ^ r := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr1
      have h0 : 0 ≤ ((|Cm| + 1) * L) ^ r := by positivity
      calc (8 : ℝ) * ((|Cm| + 1) * L) ^ r = 4 * (2 * ((|Cm| + 1) * L) ^ r) := by ring
        _ ≤ 4 * (2 ^ r * ((|Cm| + 1) * L) ^ r) := by gcongr
        _ = 4 * (Cmod * L) ^ r := by
            rw [hCmod, ← mul_pow, show 2 * ((|Cm| + 1) * L) = 2 * (|Cm| + 1) * L by ring]
    have hf : (0 : ℝ) ≤ r.factorial := by positivity
    calc 8 * (Cm * L) ^ r * (r.factorial : ℝ) ≤ 8 * ((|Cm| + 1) * L) ^ r * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hf
      _ ≤ 4 * (Cmod * L) ^ r * (r.factorial : ℝ) := mul_le_mul_of_nonneg_right h2 hf
  -- apply the directional comparison
  have hmeasX : AEMeasurable (fun n => ∑ i, bv i * Xv n i) (mixedSampleMeasure primeStarts X) :=
    (measurable_of_countable _).aemeasurable
  have hmeasY : AEMeasurable (fun ω => ∑ i, bv i * Yv ω i) (mixedModelMeasure q H J) :=
    (measurable_of_countable _).aemeasurable
  have hmeasχ : AEStronglyMeasurable χ (mixedSampleMeasure primeStarts X) :=
    (measurable_of_countable _).aestronglyMeasurable
  have hres := hA L hL0 2 ℕ (MixedModelSpace q H J) (mixedSampleMeasure primeStarts X)
    (mixedModelMeasure q H J) Xv Yv χ (R : ℂ) hχnorm hanorm hmeasχ bv hb hmeasX hmeasY
    (mixed_integrable_sampleMeasure _ _ _) (mixed_integrable_modelMeasure _ _ _ _) hYmom
    (Or.inr hErr) u (by rw [abs_of_pos hupos]; exact max_le hθ hα)
  rw [hχint, sub_self, norm_zero, zero_add, abs_of_pos hupos] at hres
  -- identify the two characteristic functions
  have hphaseX : ∀ n, u * ∑ i, bv i * Xv n i = mixedZ q η L θ α (zeckDigit (intEval P n).toNat)
      (ordDigit q (intEval P n).toNat) := by
    intro n
    rw [hXdir, hZb, mixedZ_smul, mul_div_cancel₀ _ hupos.ne', mul_div_cancel₀ _ hupos.ne']
  have hphaseY : ∀ ω, u * ∑ i, bv i * Yv ω i =
      mixedZ q η L θ α (mixedModelDigitsZ ω) (mixedModelDigitsQ ω) := by
    intro ω
    rw [hYdir, mixedZ_smul, mul_div_cancel₀ _ hupos.ne', mul_div_cancel₀ _ hupos.ne']
  simp only [hphaseX, hphaseY] at hres
  rw [mixed_integral_sampleMeasure_complex,
    mixed_integral_modelMeasure_complex q H J
      (fun δ d => GelfondSarnak.e (mixedZ q η L θ α δ d))] at hres
  have hc1 : sampleMean primeStarts X (fun n => χ n * GelfondSarnak.e (mixedZ q η L θ α
      (zeckDigit (intEval P n).toNat) (ordDigit q (intEval P n).toNat))) =
      sampleMean primeStarts X (fun n => if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
        eR (mixedZ q η L θ α (zeckDigit (intEval P n).toNat) (ordDigit q (intEval P n).toNat))
        else 0) := by
    congr 1; funext n; simp only [hχ, mixed_eR_eq_e]; split_ifs <;> simp
  have hc2 : mixedModelMeanC q H J (fun δ d => GelfondSarnak.e (mixedZ q η L θ α δ d)) =
      mixedModelMeanC q H J (fun δ d => eR (mixedZ q η L θ α δ d)) := by
    simp only [mixed_eR_eq_e]
  rw [hc1, hc2] at hres
  refine hres.trans ?_
  calc A * u * L ^ (-(6 : ℝ)) ≤ |A| * u * L ^ (-(6 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hL6
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hu0
    _ = _ := rfl

end GelfondSarnak.LocalLaws

namespace GelfondSarnak.LocalLaws

/-- Paper: Theorem `cllt:jointLLT`, reduced to Lemma `cllt:jointmom`, the model bounds, the last
sentence of Theorem `cllt:jointlarge` and the tools -/
theorem mixedJointLLT_of_parts (hLI : LatticeInversionStatement)
    (hTO : LatticeTorusOffCentreStatement) (hD : CentralComparisonDirectionalStatement)
    (hMo : MixedMomentsStatement) (hM : MixedModelStatement)
    (hS : MixedJointLargeSingleStatement) : MixedJointLLTStatement :=
  mixedJointLLT_of_gauss hLI hTO
    (mixedCentralGauss_of_comparison (mixedCentralComparison_of_moments hD hMo hM) hM)
    (mixedOffCentre_of_single hS)

end GelfondSarnak.LocalLaws
