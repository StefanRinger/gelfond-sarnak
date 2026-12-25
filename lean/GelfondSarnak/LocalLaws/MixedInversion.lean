import GelfondSarnak.LocalLaws.MixedAsymp
import GelfondSarnak.LocalLaws.Statements

/-!
# Mixed laws: mixed local inversion

Paper, Section `cllt:mixed-inversion`: "Apply Lemma `a:lattice-inversion` in dimension two,
with `D = (1, d_q)` and `Σ = diag(v_zL_z, v_qL_q)`." The off-centre hypothesis comes from
`MixedOffCentreStatement` (through the full-torus observation `LatticeTorusOffCentreStatement`),
the central one from eq. `cllt:jointgauss` (`MixedCentralGaussStatement`), with `w = L^{δ₀}`,
`δ = L^{-5}`, `M = 3/2`.

The measure is the sample probability measure on `ℕ` and the vector is
`S(n) = (z(P(n)), s_q(P(n)))` with the completion convention. The residue classes of `S`
modulo `D = (1, q − 1)` are the classes of `P(n)` modulo `q − 1` except at the finitely many
`n` with `P(n) < 0`; this changes all quantities by `O(1/B(X))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory Filter Matrix
open scoped BigOperators

/-- The lattice of Section `cllt:mixed-inversion`: `D = (1, q − 1)`. -/
def mixedDm (q : ℕ) : Fin 2 → ℕ := ![1, q - 1]

/-- The integer vector `S(n) = (z(P(n)), s_q(P(n)))`. -/
def mixedSvec (P : Polynomial ℚ) (q : ℕ) (n : ℕ) : Fin 2 → ℤ :=
  ![(zeckZ (intEval P n) : ℤ), (ordZ q (intEval P n) : ℤ)]

/-- The centre `m = (μ_z L_z, μ_q L_q)`. -/
def mixedCentre (q s : ℕ) (X : ℝ) : Fin 2 → ℝ :=
  ![mixedMuZ * mixedLz s X, mixedMuQ q * mixedLq q s X]

/-- The covariance `Σ = diag(v_z L_z, v_q L_q)`. -/
def mixedSig (q s : ℕ) (X : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![mixedVarZ * mixedLz s X, mixedVarQ q * mixedLq q s X]

theorem mixedPhi_gt_one : 1 < mixedPhi := by
  unfold mixedPhi
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem mixed_log_phi_pos : 0 < Real.log mixedPhi := Real.log_pos mixedPhi_gt_one

theorem mixedPhi_pos : 0 < mixedPhi := lt_trans one_pos mixedPhi_gt_one

theorem mixedVarZ_pos : 0 < mixedVarZ := by
  unfold mixedVarZ
  have := mixedPhi_pos
  positivity

theorem mixedVarQ_pos {q : ℕ} (hq : 2 ≤ q) : 0 < mixedVarQ q := by
  unfold mixedVarQ
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

theorem mixed_log_q_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log (q : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < q by omega))

/-! ## Identification of the lattice quantities with sample means -/

theorem mixedSvec_sum (P : Polynomial ℚ) (q : ℕ) (t : Fin 2 → ℝ) (n : ℕ) :
    ∑ i, t i * (mixedSvec P q n i : ℝ) =
      t 0 * (zeckZ (intEval P n) : ℝ) + t 1 * (ordZ q (intEval P n) : ℝ) := by
  simp [mixedSvec, Fin.sum_univ_two]

theorem mixed_residueSet_iff (P : Polynomial ℚ) {q : ℕ} (hq : 2 ≤ q) (r : Fin 2 → ℤ) (n : ℕ) :
    n ∈ latResidueSet (mixedSvec P q) (mixedDm q) r ↔
      ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ r 1 [ZMOD ((q : ℤ) - 1)] := by
  have h2 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  simp only [latResidueSet, Set.mem_setOf_eq, Fin.forall_fin_two, mixedDm, mixedSvec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Nat.cast_one, Int.modEq_one,
    true_and, h2]

theorem mixed_latFourier_eq (P : Polynomial ℚ) {q : ℕ} (hq : 2 ≤ q) (b : Bool) (X : ℝ)
    (r : Fin 2 → ℤ) (t : Fin 2 → ℝ) :
    latFourier (mixedSampleMeasure b X) (mixedSvec P q) (mixedDm q) r t =
      sampleMean b X (fun n => if ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ r 1 [ZMOD ((q : ℤ) - 1)]
        then eR (t 0 * (zeckZ (intEval P n) : ℝ) + t 1 * (ordZ q (intEval P n) : ℝ)) else 0) := by
  classical
  unfold latFourier
  rw [← integral_indicator MeasurableSet.of_discrete, mixed_integral_sampleMeasure_complex]
  congr 1
  funext n
  rw [Set.indicator_apply, mixedSvec_sum, ← mixed_eR_eq_e]
  simp only [mixed_residueSet_iff P hq]

theorem mixed_fullFourier_eq (P : Polynomial ℚ) (q : ℕ) (b : Bool) (X : ℝ) (t : Fin 2 → ℝ) :
    ∫ n, GelfondSarnak.e (∑ i, t i * (mixedSvec P q n i : ℝ)) ∂(mixedSampleMeasure b X) =
      sampleMean b X (fun n =>
        eR (t 0 * (zeckZ (intEval P n) : ℝ) + t 1 * (ordZ q (intEval P n) : ℝ))) := by
  rw [mixed_integral_sampleMeasure_complex]
  congr 1
  funext n
  rw [mixedSvec_sum, ← mixed_eR_eq_e]

theorem mixed_latMass_eq (P : Polynomial ℚ) {q : ℕ} (hq : 2 ≤ q) (b : Bool) (X : ℝ)
    (r : Fin 2 → ℤ) :
    latMass (mixedSampleMeasure b X) (mixedSvec P q) (mixedDm q) r =
      sampleProb b X (fun n => ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ r 1 [ZMOD ((q : ℤ) - 1)]) := by
  unfold latMass
  rw [← mixedSampleMeasure_real_apply]
  congr 2
  ext n
  exact mixed_residueSet_iff P hq r n

theorem mixed_pointMass_eq (P : Polynomial ℚ) (q : ℕ) (b : Bool) (X : ℝ) (a c : ℤ) :
    ((mixedSampleMeasure b X) ((mixedSvec P q) ⁻¹' {![a, c]})).toReal =
      sampleProb b X (fun n => (zeckZ (intEval P n) : ℤ) = a ∧ (ordZ q (intEval P n) : ℤ) = c) := by
  rw [← mixedSampleMeasure_real_apply]
  congr 2
  ext n
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [mixedSvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i <;> simp [mixedSvec, h0, h1]

/-! ## The main term -/

theorem mixed_sig_quad (q s : ℕ) (X : ℝ) (t : Fin 2 → ℝ) :
    t ⬝ᵥ (mixedSig q s X *ᵥ t) =
      mixedVarZ * mixedLz s X * t 0 ^ 2 + mixedVarQ q * mixedLq q s X * t 1 ^ 2 := by
  simp only [mixedSig, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem mixed_latGaussMain_eq {q : ℕ} (hq : 2 ≤ q) (s : ℕ) (X : ℝ)
    (hV1 : 0 < mixedVarZ * mixedLz s X) (hV2 : 0 < mixedVarQ q * mixedLq q s X)
    (ρ : ℝ) (a c : ℤ) :
    latGaussMain (mixedDm q) ρ (mixedCentre q s X) (mixedSig q s X) ![a, c] =
      ((q : ℝ) - 1) * ρ *
        mixedGauss a (mixedMuZ * mixedLz s X) (mixedVarZ * mixedLz s X) *
        mixedGauss c (mixedMuQ q * mixedLq q s X) (mixedVarQ q * mixedLq q s X) := by
  set V1 := mixedVarZ * mixedLz s X with hV1d
  set V2 := mixedVarQ q * mixedLq q s X with hV2d
  set m1 := mixedMuZ * mixedLz s X
  set m2 := mixedMuQ q * mixedLq q s X
  have hdet : (mixedSig q s X).det = V1 * V2 := by
    simp [mixedSig, Matrix.det_diagonal, Fin.prod_univ_two, hV1d, hV2d]
  have hinv : (mixedSig q s X)⁻¹ = Matrix.diagonal ![V1⁻¹, V2⁻¹] := by
    apply Matrix.inv_eq_left_inv
    rw [mixedSig, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    · show V1⁻¹ * V1 = 1
      exact inv_mul_cancel₀ hV1.ne'
    · show V2⁻¹ * V2 = 1
      exact inv_mul_cancel₀ hV2.ne'
  have hquad : (fun i => ((![a, c] i : ℤ) : ℝ) - mixedCentre q s X i) ⬝ᵥ
      ((mixedSig q s X)⁻¹ *ᵥ fun i => ((![a, c] i : ℤ) : ℝ) - mixedCentre q s X i) =
      ((a : ℝ) - m1) ^ 2 / V1 + ((c : ℝ) - m2) ^ 2 / V2 := by
    rw [hinv]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mixedCentre]
    field_simp
    ring
  unfold latGaussMain
  rw [hdet, hquad]
  simp only [mixedDm, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Nat.cast_one, one_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h2, Real.rpow_one]
  unfold mixedGauss
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs1 : Real.sqrt (2 * Real.pi * V1) * Real.sqrt (2 * Real.pi * V2) =
      2 * Real.pi * Real.sqrt (V1 * V2) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * V1 * (2 * Real.pi * V2) =
      (2 * Real.pi) ^ 2 * (V1 * V2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hexp : Real.exp (-(1 / 2) * (((a : ℝ) - m1) ^ 2 / V1 + ((c : ℝ) - m2) ^ 2 / V2)) =
      Real.exp (-((a : ℝ) - m1) ^ 2 / (2 * V1)) * Real.exp (-((c : ℝ) - m2) ^ 2 / (2 * V2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hexp]
  have hsq1 : 0 < Real.sqrt (2 * Real.pi * V1) := Real.sqrt_pos.mpr (by positivity)
  have hsq2 : 0 < Real.sqrt (2 * Real.pi * V2) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  rw [mul_assoc (((q : ℝ) - 1) * ρ), hs1]
  ring

theorem mixedGauss_le_one {k m V : ℝ} (hV : 1 ≤ V) : mixedGauss k m V ≤ 1 := by
  unfold mixedGauss
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi * V) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [div_le_one (by linarith)]
  refine le_trans ?_ h1
  rw [Real.exp_le_one_iff]
  have : 0 ≤ (k - m) ^ 2 / (2 * V) := by positivity
  linarith [show -(k - m) ^ 2 / (2 * V) = -((k - m) ^ 2 / (2 * V)) by ring]

theorem mixedGauss_nonneg (k m V : ℝ) : 0 ≤ mixedGauss k m V := by
  unfold mixedGauss
  positivity

/-! ## Residues of `s_q(P(n))` versus residues of `P(n)` -/

theorem mixed_ordZ_residue_iff {P : Polynomial ℚ} {q : ℕ} (hq : 2 ≤ q) {n : ℕ}
    (hn : 0 ≤ intEval P n) (r : ℤ) :
    ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ r [ZMOD ((q : ℤ) - 1)] ↔
      intEval P n ≡ r [ZMOD ((q : ℤ) - 1)] := by
  have h := mixed_ordZ_modEq hq hn
  constructor
  · intro h1; exact h.symm.trans h1
  · intro h1; exact h.trans h1

/-! ## The two hypotheses of `a:lattice-inversion` -/

theorem mixed_rpow_seven (L : ℝ) : L ^ (7 : ℝ) = L ^ (7 : ℕ) := by
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The full-torus off-centre bound for the sample measure, from the selected off-centre
bounds of all `q − 1` residue classes. -/
theorem mixed_offCentre_full (P : Polynomial ℚ) {q : ℕ} (hq : 2 ≤ q) (primeStarts : Bool)
    (X L cO CO A : ℝ) (hLpos : 0 < L) (hcO : 0 < cO) (hA : ((q : ℝ) - 1) * |CO| ≤ A)
    (hOff : ∀ (b : ℤ) (θ α : ℝ), ‖sampleMean primeStarts X (fun n =>
        if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
          eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ)) else 0)‖ ≤
      CO * L ^ 7 * Real.exp (-(cO * L * max (distZ θ ^ 2) (distZ (((q : ℝ) - 1) * α) ^ 2))))
    (t : Fin 2 → ℝ) (i : Fin 2) :
    ‖∫ ω, GelfondSarnak.e (∑ i, t i * (mixedSvec P q ω i : ℝ)) ∂(mixedSampleMeasure primeStarts X)‖ ≤
      A * L ^ (7 : ℝ) * Real.exp (-cO * L * GelfondSarnak.circleNorm
        (((mixedDm q) i : ℝ) * t i) ^ 2) := by
  rw [mixed_fullFourier_eq]
  have h2 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  have hqcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  set Φ : ℕ → ℂ := fun n =>
    eR (t 0 * (zeckZ (intEval P n) : ℝ) + t 1 * (ordZ q (intEval P n) : ℝ)) with hΦ
  have hsplit : sampleMean primeStarts X Φ =
      ∑ r ∈ Finset.range (q - 1), sampleMean primeStarts X (fun n =>
        if intEval P n ≡ (r : ℤ) [ZMOD ((q : ℤ) - 1)] then Φ n else 0) := by
    rw [← mixed_sampleMean_sum]
    congr 1
    funext n
    have hsum := mixed_sum_residue_indicator (q - 1) (by omega) (intEval P n)
    rw [h2] at hsum
    have : ∀ r ∈ Finset.range (q - 1),
        (if intEval P n ≡ (r : ℤ) [ZMOD ((q : ℤ) - 1)] then Φ n else 0) =
        (if intEval P n ≡ (r : ℤ) [ZMOD ((q : ℤ) - 1)] then (1 : ℂ) else 0) * Φ n := by
      intro r _; split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum, one_mul]
  rw [hsplit]
  set M := max (distZ (t 0) ^ 2) (distZ (((q : ℝ) - 1) * t 1) ^ 2) with hM
  have hterm : ∀ r ∈ Finset.range (q - 1), ‖sampleMean primeStarts X (fun n =>
        if intEval P n ≡ (r : ℤ) [ZMOD ((q : ℤ) - 1)] then Φ n else 0)‖ ≤
      |CO| * L ^ 7 * Real.exp (-(cO * L * M)) := by
    intro r _
    refine (hOff r (t 0) (t 1)).trans ?_
    gcongr
    exact le_abs_self _
  have hsumle := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hqcast] at hsumle
  refine hsumle.trans ?_
  have hdi : GelfondSarnak.circleNorm (((mixedDm q) i : ℝ) * t i) ^ 2 ≤ M := by
    fin_cases i
    · have : ((mixedDm q) 0 : ℝ) = 1 := by simp [mixedDm]
      simp only [Fin.zero_eta]
      rw [this, one_mul, ← mixed_distZ_eq_circleNorm]
      exact le_max_left _ _
    · have : ((mixedDm q) 1 : ℝ) = (q : ℝ) - 1 := by simp [mixedDm, hqcast]
      simp only [Fin.mk_one]
      rw [this, ← mixed_distZ_eq_circleNorm]
      exact le_max_right _ _
  have hexp : Real.exp (-(cO * L * M)) ≤
      Real.exp (-cO * L * GelfondSarnak.circleNorm (((mixedDm q) i : ℝ) * t i) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : cO * L * GelfondSarnak.circleNorm (((mixedDm q) i : ℝ) * t i) ^ 2 ≤ cO * L * M :=
      mul_le_mul_of_nonneg_left hdi (by positivity)
    linarith
  rw [mixed_rpow_seven]
  have hE := Real.exp_pos (-(cO * L * M))
  have hL7 := pow_pos hLpos 7
  calc ((q : ℝ) - 1) * (|CO| * L ^ 7 * Real.exp (-(cO * L * M)))
      = ((q : ℝ) - 1) * |CO| * (L ^ 7 * Real.exp (-(cO * L * M))) := by ring
    _ ≤ A * (L ^ 7 * Real.exp (-(cO * L * M))) := by gcongr
    _ ≤ A * (L ^ 7 * Real.exp (-cO * L * GelfondSarnak.circleNorm
        (((mixedDm q) i : ℝ) * t i) ^ 2)) := by
        have hA0 : 0 ≤ A := le_trans (by
          have : (1 : ℝ) ≤ (q : ℝ) - 1 := by
            have : (2 : ℝ) ≤ q := by exact_mod_cast hq
            linarith
          positivity) hA
        gcongr
    _ = _ := by ring

/-- The central hypothesis of `a:lattice-inversion` for the sample measure, from
eq. `cllt:jointgauss` and the comparison of the residues of `s_q(P(n))` and `P(n)`. -/
theorem mixed_central_hyp (P : Polynomial ℚ) {q : ℕ} (hq : 2 ≤ q) (primeStarts : Bool)
    (s : ℕ) (X η' CG K A : ℝ) (N₀ : ℕ) (hN₀ : ∀ n, N₀ ≤ n → 0 ≤ intEval P n) (hApos : 0 < A)
    (hLpos : 0 < mixedL s X)
    (hGauss : ∀ (b : ℤ) (θ α : ℝ),
      |θ| ≤ K * Real.sqrt (Real.log (mixedL s X) / mixedL s X) →
      |α| ≤ K * Real.sqrt (Real.log (mixedL s X) / mixedL s X) →
        ‖sampleMean primeStarts X (fun n =>
            if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
              eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ))
            else 0) -
          (mixedResidueMass P q primeStarts X b : ℂ) *
            eR (θ * mixedMuZ * mixedLz s X + α * mixedMuQ q * mixedLq q s X) *
            (Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * mixedLz s X * θ ^ 2 +
              mixedVarQ q * mixedLq q s X * α ^ 2))) : ℂ)‖ ≤
          CG * (max |θ| |α| * mixedW η' (mixedL s X) + mixedL s X ^ (-(5 : ℝ))))
    (r : Fin 2 → ℤ) (t : Fin 2 → ℝ)
    (ht : ‖t‖ ≤ K * Real.sqrt (Real.log (mixedL s X) / mixedL s X)) :
    ‖latFourier (mixedSampleMeasure primeStarts X) (mixedSvec P q) (mixedDm q) r t -
        (latMass (mixedSampleMeasure primeStarts X) (mixedSvec P q) (mixedDm q) r : ℂ) *
          GelfondSarnak.e (∑ i, t i * mixedCentre q s X i) *
          (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (mixedSig q s X *ᵥ t)))) : ℂ)‖ ≤
      A * ((|CG| / A * mixedW η' (mixedL s X)) * ‖t‖ +
        (|CG| * mixedL s X ^ (-(5 : ℝ)) + 4 * N₀ * (sampleSize primeStarts X)⁻¹) / A) := by
  have ht0 : |t 0| ≤ K * Real.sqrt (Real.log (mixedL s X) / mixedL s X) :=
    le_trans (by simpa using norm_le_pi_norm t 0) ht
  have ht1 : |t 1| ≤ K * Real.sqrt (Real.log (mixedL s X) / mixedL s X) :=
    le_trans (by simpa using norm_le_pi_norm t 1) ht
  have hu : max |t 0| |t 1| ≤ ‖t‖ :=
    max_le (by simpa using norm_le_pi_norm t 0) (by simpa using norm_le_pi_norm t 1)
  have hG' := hGauss (r 1) (t 0) (t 1) ht0 ht1
  rw [mixed_latFourier_eq P hq, mixed_latMass_eq P hq]
  set Binv := (sampleSize primeStarts X)⁻¹ with hBinv
  have hBinv0 : 0 ≤ Binv := inv_nonneg.mpr (mixed_sampleSize_nonneg _ _)
  set Ψ : ℕ → ℂ := fun n =>
    eR (t 0 * (zeckZ (intEval P n) : ℝ) + t 1 * (ordZ q (intEval P n) : ℝ)) with hΨ
  set f₁ : ℕ → ℂ := fun n =>
    if ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ r 1 [ZMOD ((q : ℤ) - 1)] then Ψ n else 0 with hf₁
  set f₂ : ℕ → ℂ := fun n =>
    if intEval P n ≡ r 1 [ZMOD ((q : ℤ) - 1)] then Ψ n else 0 with hf₂
  set g₁ : ℕ → ℝ := fun n =>
    if ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ r 1 [ZMOD ((q : ℤ) - 1)] then 1 else 0 with hg₁
  set g₂ : ℕ → ℝ := fun n =>
    if intEval P n ≡ r 1 [ZMOD ((q : ℤ) - 1)] then 1 else 0 with hg₂
  set Φ : ℂ := GelfondSarnak.e (∑ i, t i * mixedCentre q s X i) *
    (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (mixedSig q s X *ᵥ t)))) : ℂ) with hΦdef
  have hΦ : Φ = eR (t 0 * mixedMuZ * mixedLz s X + t 1 * mixedMuQ q * mixedLq q s X) *
      (Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * mixedLz s X * t 0 ^ 2 +
        mixedVarQ q * mixedLq q s X * t 1 ^ 2))) : ℂ) := by
    rw [hΦdef, mixed_sig_quad, mixed_eR_eq_e]
    simp only [mixedCentre, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    congr 2
    ring
  have hΦnorm : ‖Φ‖ ≤ 1 := by
    rw [hΦdef, norm_mul, GelfondSarnak.norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos, mixed_sig_quad]
    have h1 : 0 ≤ mixedVarZ * mixedLz s X := by
      unfold mixedLz
      have := mixedVarZ_pos
      have := mixed_log_phi_pos
      positivity
    have h2 : 0 ≤ mixedVarQ q * mixedLq q s X := by
      unfold mixedLq
      have := mixedVarQ_pos hq
      have := mixed_log_q_pos hq
      positivity
    positivity
  have hF : ‖sampleMean primeStarts X f₁ - sampleMean primeStarts X f₂‖ ≤ 2 * N₀ * Binv := by
    have := mixed_sampleMean_sub_le primeStarts X N₀ f₁ f₂
      (fun n => by simp only [hf₁, hΨ]; split_ifs <;> simp)
      (fun n => by simp only [hf₂, hΨ]; split_ifs <;> simp)
      (fun n hn => by simp only [hf₁, hf₂, mixed_ordZ_residue_iff hq (hN₀ n hn)])
    rwa [div_eq_mul_inv] at this
  have hR : |sampleProb primeStarts X
        (fun n => ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ r 1 [ZMOD ((q : ℤ) - 1)]) -
      mixedResidueMass P q primeStarts X (r 1)| ≤ 2 * N₀ * Binv := by
    have := mixed_sampleMeanR_sub_le primeStarts X N₀ g₁ g₂
      (fun n => by simp only [hg₁]; split_ifs <;> simp)
      (fun n => by simp only [hg₂]; split_ifs <;> simp)
      (fun n hn => by simp only [hg₁, hg₂, mixed_ordZ_residue_iff hq (hN₀ n hn)])
    rw [div_eq_mul_inv] at this
    rw [mixedResidueMass, mixed_sampleProb_eq, mixed_sampleProb_eq]
    exact this
  have hG'' : ‖sampleMean primeStarts X f₂ - (mixedResidueMass P q primeStarts X (r 1) : ℂ) * Φ‖ ≤
      CG * (max |t 0| |t 1| * mixedW η' (mixedL s X) + mixedL s X ^ (-(5 : ℝ))) := by
    rw [hΦ, ← mul_assoc]; exact hG'
  set R₁ := sampleProb primeStarts X
    (fun n => ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ r 1 [ZMOD ((q : ℤ) - 1)])
  set R₂ := mixedResidueMass P q primeStarts X (r 1)
  have hRΦ : ‖((R₂ : ℂ) - R₁) * Φ‖ ≤ 2 * N₀ * Binv := by
    rw [norm_mul]
    have : ‖((R₂ : ℂ) - R₁)‖ ≤ 2 * N₀ * Binv := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hR
    calc ‖((R₂ : ℂ) - R₁)‖ * ‖Φ‖ ≤ 2 * N₀ * Binv * 1 :=
          mul_le_mul this hΦnorm (norm_nonneg _) (by positivity)
      _ = 2 * N₀ * Binv := mul_one _
  have hW : 0 ≤ mixedW η' (mixedL s X) := by rw [mixedW]; positivity
  have hL5 : 0 ≤ mixedL s X ^ (-(5 : ℝ)) := by positivity
  have h1 : CG * (max |t 0| |t 1| * mixedW η' (mixedL s X) + mixedL s X ^ (-(5 : ℝ))) ≤
      |CG| * (‖t‖ * mixedW η' (mixedL s X) + mixedL s X ^ (-(5 : ℝ))) := by
    calc CG * (max |t 0| |t 1| * mixedW η' (mixedL s X) + mixedL s X ^ (-(5 : ℝ)))
        ≤ |CG| * (max |t 0| |t 1| * mixedW η' (mixedL s X) + mixedL s X ^ (-(5 : ℝ))) := by
          apply mul_le_mul_of_nonneg_right (le_abs_self _); positivity
      _ ≤ |CG| * (‖t‖ * mixedW η' (mixedL s X) + mixedL s X ^ (-(5 : ℝ))) := by gcongr
  have hAw : A * ((|CG| / A * mixedW η' (mixedL s X)) * ‖t‖ +
        (|CG| * mixedL s X ^ (-(5 : ℝ)) + 4 * N₀ * Binv) / A) =
      |CG| * (‖t‖ * mixedW η' (mixedL s X) + mixedL s X ^ (-(5 : ℝ))) + 4 * N₀ * Binv := by
    field_simp; ring
  rw [hAw, mul_assoc, ← hΦdef]
  have heq : sampleMean primeStarts X f₁ - (R₁ : ℂ) * Φ =
      (sampleMean primeStarts X f₁ - sampleMean primeStarts X f₂) +
        (sampleMean primeStarts X f₂ - (R₂ : ℂ) * Φ) + ((R₂ : ℂ) - R₁) * Φ := by ring
  rw [heq]
  refine (norm_add₃_le).trans ?_
  linarith

/-! ## The error terms -/

/-- The final bookkeeping of the inversion error. -/
theorem mixed_inversion_error (η η' L K CG A N₀ Binv w δ : ℝ) (hη : 0 < η) (hη'pos : 0 < η')
    (hη'le : η' ≤ η) (hL1 : 3 ≤ L) (hK : 1 ≤ K) (hA : 0 < A) (hN : 0 ≤ N₀) (hB0 : 0 ≤ Binv)
    (hlogL : Real.log L ^ (3 / 2 : ℝ) ≤ L ^ (2 * η' / 3))
    (hBinv : Binv ≤ L ^ (-(5 : ℝ)))
    (hw : w = |CG| / A * mixedW η' L)
    (hδ : δ = (|CG| * L ^ (-(5 : ℝ)) + 4 * N₀ * Binv) / A) :
    w * (K * Real.sqrt (Real.log L / L)) ^ (2 + 1) + δ * (K * Real.sqrt (Real.log L / L)) ^ 2 +
        L ^ (-(3 / 2 : ℝ)) ≤
      (|CG| / A * K ^ 3 + (|CG| + 4 * N₀) / A * K ^ 2 + 1) * L ^ (η - 3 / 2) := by
  have hLpos : 0 < L := by linarith
  have hL1' : 1 ≤ L := by linarith
  set T := K * Real.sqrt (Real.log L / L) with hT
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1'
  have hloglt : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
  have hy0 : 0 ≤ Real.log L / L := div_nonneg hlogL0 hLpos.le
  have hy1 : Real.log L / L ≤ 1 := (div_le_one hLpos).mpr hloglt
  have hT2 : T ^ 2 = K ^ 2 * (Real.log L / L) := by
    rw [hT, mul_pow, Real.sq_sqrt hy0]
  have hT3 : T ^ 3 ≤ K ^ 3 * L ^ (2 * η' / 3 - 3 / 2) := by
    have hsq : Real.sqrt (Real.log L / L) ^ 3 = Real.log L ^ (3 / 2 : ℝ) / L ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy0,
        Real.div_rpow hlogL0 hLpos.le]
      norm_num
    rw [hT, mul_pow, hsq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.rpow_sub hLpos, div_le_div_iff_of_pos_right (by positivity)]
    exact hlogL
  have hW0 : 0 ≤ |CG| / A * mixedW η' L := by rw [mixedW]; positivity
  have hwT : w * T ^ 3 ≤ |CG| / A * K ^ 3 * L ^ (η - 3 / 2) := by
    rw [hw]
    calc |CG| / A * mixedW η' L * T ^ 3
        ≤ |CG| / A * mixedW η' L * (K ^ 3 * L ^ (2 * η' / 3 - 3 / 2)) :=
          mul_le_mul_of_nonneg_left hT3 hW0
      _ = |CG| / A * K ^ 3 * (L ^ (η' / 3) * L ^ (2 * η' / 3 - 3 / 2)) := by
          rw [mixedW]; ring
      _ = |CG| / A * K ^ 3 * L ^ (η' - 3 / 2) := by
          rw [← Real.rpow_add hLpos]; ring_nf
      _ ≤ |CG| / A * K ^ 3 * L ^ (η - 3 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
  have hL5 : L ^ (-(5 : ℝ)) ≤ L ^ (η - 3 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
  have hL32 : L ^ (-(3 / 2 : ℝ)) ≤ L ^ (η - 3 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
  have hBL : Binv ≤ L ^ (η - 3 / 2) := hBinv.trans hL5
  have hδT : δ * T ^ 2 ≤ (|CG| + 4 * N₀) / A * K ^ 2 * L ^ (η - 3 / 2) := by
    rw [hT2, hδ]
    have hnum : |CG| * L ^ (-(5 : ℝ)) + 4 * N₀ * Binv ≤ (|CG| + 4 * N₀) * L ^ (η - 3 / 2) := by
      have h1 : |CG| * L ^ (-(5 : ℝ)) ≤ |CG| * L ^ (η - 3 / 2) :=
        mul_le_mul_of_nonneg_left hL5 (abs_nonneg _)
      have h2 : 4 * N₀ * Binv ≤ 4 * N₀ * L ^ (η - 3 / 2) :=
        mul_le_mul_of_nonneg_left hBL (by positivity)
      nlinarith
    have hnum0 : 0 ≤ |CG| * L ^ (-(5 : ℝ)) + 4 * N₀ * Binv := by positivity
    calc (|CG| * L ^ (-(5 : ℝ)) + 4 * N₀ * Binv) / A * (K ^ 2 * (Real.log L / L))
        ≤ (|CG| * L ^ (-(5 : ℝ)) + 4 * N₀ * Binv) / A * (K ^ 2 * 1) := by gcongr
      _ ≤ (|CG| + 4 * N₀) * L ^ (η - 3 / 2) / A * (K ^ 2 * 1) := by gcongr
      _ = (|CG| + 4 * N₀) / A * K ^ 2 * L ^ (η - 3 / 2) := by ring
  nlinarith

/-! ## The inversion -/

/-- Paper: Section `cllt:mixed-inversion`. Theorem `cllt:jointLLT` from eq. `cllt:jointgauss`
(strengthened form) and the off-centre bound, by Lemma `a:lattice-inversion` and the full-torus
observation of Section `a:local-tools`. -/
theorem mixedJointLLT_of_gauss (hLI : LatticeInversionStatement)
    (hTO : LatticeTorusOffCentreStatement) (hG : MixedCentralGaussStatement)
    (hO : MixedOffCentreStatement) : MixedJointLLTStatement := by
  intro P hP hdeg hlead q hq primeStarts η hη
  set s := P.natDegree with hsdef
  set η' := min η (1 / 8) with hη'
  have hη'pos : 0 < η' := lt_min hη (by norm_num)
  have hη'lt : η' < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη'le : η' ≤ η := min_le_left _ _
  set a1 := mixedVarZ / Real.log mixedPhi with ha1
  set a2 := mixedVarQ q / Real.log (q : ℝ) with ha2
  have ha1pos : 0 < a1 := div_pos mixedVarZ_pos mixed_log_phi_pos
  have ha2pos : 0 < a2 := div_pos (mixedVarQ_pos hq) (mixed_log_q_pos hq)
  obtain ⟨cO, hcO, CO, XO, hOff⟩ := hO P hP hdeg hlead q hq primeStarts
  set A := ((q : ℝ) - 1) * |CO| + 1 with hA
  have hq1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hApos : 0 < A := by rw [hA]; positivity
  have hDm : ∀ i, 1 ≤ mixedDm q i := fun i => by fin_cases i <;> simp [mixedDm] <;> omega
  obtain ⟨K₀, hK₀⟩ := hLI 2 (by norm_num) (mixedDm q) hDm
    (min a1 a2) (max a1 a2) A 7 cO (3 / 2) (lt_min ha1pos ha2pos)
    (lt_of_lt_of_le ha1pos (le_max_left _ _)) hApos (by norm_num) hcO (by norm_num)
  set K := max K₀ 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  obtain ⟨Cerr, hCerr⟩ := hK₀ K (le_max_left _ _)
  obtain ⟨CG, XG, hGauss⟩ := hG P hP hdeg hlead q hq primeStarts η' hη'pos hη'lt K
    (by linarith)
  obtain ⟨N₀, hN₀⟩ := mixed_intEval_nonneg_eventually hP hdeg hlead
  have hLt := mixed_tendsto_L (s := s) hdeg
  have hev : ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ XO ≤ X ∧ XG ≤ X ∧ 3 ≤ mixedL s X ∧
      1 / a1 ≤ mixedL s X ∧ 1 / a2 ≤ mixedL s X ∧
      Real.log (mixedL s X) ^ (3 / 2 : ℝ) ≤ mixedL s X ^ (2 * η' / 3) ∧
      (sampleSize primeStarts X)⁻¹ ≤ mixedL s X ^ (-(5 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop XO, eventually_ge_atTop XG,
      hLt.eventually (eventually_ge_atTop 3), hLt.eventually (eventually_ge_atTop (1 / a1)),
      hLt.eventually (eventually_ge_atTop (1 / a2)),
      hLt.eventually (mixed_eventually_logpow_le (3 / 2) (2 * η' / 3) (by positivity)),
      mixed_eventually_inv_sampleSize_le primeStarts hdeg 5] with X h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  refine ⟨|Cerr| * (|CG| / A * K ^ 3 + (|CG| + 4 * N₀) / A * K ^ 2 + 1) +
    2 * ((q : ℝ) - 1) * N₀, X₁, fun X hX a c => ?_⟩
  obtain ⟨hX2, hXO, hXG, hL3, hLa1, hLa2, hlogL, hBinv⟩ := hX₁ X hX
  have hLpos : 0 < mixedL s X := by linarith
  have hL1 : 1 ≤ mixedL s X := by linarith
  have hB := mixed_sampleSize_pos primeStarts hX2
  have hBinv0 : 0 ≤ (sampleSize primeStarts X)⁻¹ := inv_nonneg.mpr hB.le
  have hV1 : mixedVarZ * mixedLz s X = a1 * mixedL s X := by
    rw [ha1, mixedLz]; ring
  have hV2 : mixedVarQ q * mixedLq q s X = a2 * mixedL s X := by
    rw [ha2, mixedLq]; ring
  have hV1pos : 0 < mixedVarZ * mixedLz s X := by rw [hV1]; positivity
  have hV2pos : 0 < mixedVarQ q * mixedLq q s X := by rw [hV2]; positivity
  have hV1ge : 1 ≤ mixedVarZ * mixedLz s X := by
    rw [hV1]; rw [div_le_iff₀ ha1pos] at hLa1; linarith
  have hV2ge : 1 ≤ mixedVarQ q * mixedLq q s X := by
    rw [hV2]; rw [div_le_iff₀ ha2pos] at hLa2; linarith
  haveI := mixedSampleMeasure_isProbabilityMeasure primeStarts hX2
  have hνuniv : mixedSampleMeasure primeStarts X Set.univ ≤ 1 := by
    rw [mixedSampleMeasure_univ primeStarts hX2]
  have hOffLat := hTO 2 (by norm_num) (mixedDm q) hDm ℕ (mixedSampleMeasure primeStarts X)
    (mixedSvec P q) (measurable_of_countable _) A 7 cO (mixedL s X) hcO.le hLpos
    (mixed_offCentre_full P hq primeStarts X (mixedL s X) cO CO A hLpos hcO (by linarith)
      (hOff X hXO))
  have hsig : (mixedSig q s X).transpose = mixedSig q s X := by
    rw [mixedSig, Matrix.diagonal_transpose]
  have hsigbd : ∀ x : Fin 2 → ℝ, min a1 a2 * mixedL s X * (∑ i, x i ^ 2) ≤
      x ⬝ᵥ (mixedSig q s X *ᵥ x) ∧
      x ⬝ᵥ (mixedSig q s X *ᵥ x) ≤ max a1 a2 * mixedL s X * (∑ i, x i ^ 2) := by
    intro x
    rw [mixed_sig_quad, hV1, hV2, Fin.sum_univ_two]
    have hx0 := mul_nonneg hLpos.le (sq_nonneg (x 0))
    have hx1 := mul_nonneg hLpos.le (sq_nonneg (x 1))
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_left a1 a2) hx0,
        mul_le_mul_of_nonneg_right (min_le_right a1 a2) hx1]
    · nlinarith [mul_le_mul_of_nonneg_right (le_max_left a1 a2) hx0,
        mul_le_mul_of_nonneg_right (le_max_right a1 a2) hx1]
  have hw0 : 0 ≤ |CG| / A * mixedW η' (mixedL s X) := by rw [mixedW]; positivity
  have hδ0 : 0 ≤ (|CG| * mixedL s X ^ (-(5 : ℝ)) + 4 * N₀ * (sampleSize primeStarts X)⁻¹) / A := by
    positivity
  have hinv := hCerr (mixedL s X) hL3 ℕ (mixedSampleMeasure primeStarts X) hνuniv
    (mixedSvec P q) (measurable_of_countable _) (mixedCentre q s X) (mixedSig q s X) hsig hsigbd
    _ _ hw0 hδ0 (fun r t ht => hOffLat r t ht)
    (fun r t ht => mixed_central_hyp P hq primeStarts s X η' CG K A N₀ hN₀ hApos hLpos
      (hGauss X hXG) r t ht) ![a, c]
  rw [mixed_pointMass_eq, mixed_latMass_eq P hq,
    mixed_latGaussMain_eq hq s X hV1pos hV2pos] at hinv
  simp only [Matrix.cons_val_one, Matrix.head_cons] at hinv
  have herr := mixed_inversion_error η η' (mixedL s X) K CG A N₀ (sampleSize primeStarts X)⁻¹
    _ _ hη hη'pos hη'le hL3 hK1 hApos (by positivity) hBinv0 hlogL hBinv rfl rfl
  set G1 := mixedGauss a (mixedMuZ * mixedLz s X) (mixedVarZ * mixedLz s X)
  set G2 := mixedGauss c (mixedMuQ q * mixedLq q s X) (mixedVarQ q * mixedLq q s X)
  have hG1 : G1 ≤ 1 := mixedGauss_le_one hV1ge
  have hG2 : G2 ≤ 1 := mixedGauss_le_one hV2ge
  have hG10 : 0 ≤ G1 := mixedGauss_nonneg _ _ _
  have hG20 : 0 ≤ G2 := mixedGauss_nonneg _ _ _
  set R₁ := sampleProb primeStarts X
    (fun n => ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ c [ZMOD ((q : ℤ) - 1)])
  have hR : |R₁ - mixedResidueMass P q primeStarts X c| ≤
      2 * N₀ * (sampleSize primeStarts X)⁻¹ := by
    have := mixed_sampleMeanR_sub_le primeStarts X N₀
      (fun n => if ((ordZ q (intEval P n) : ℕ) : ℤ) ≡ c [ZMOD ((q : ℤ) - 1)] then 1 else 0)
      (fun n => if intEval P n ≡ c [ZMOD ((q : ℤ) - 1)] then 1 else 0)
      (fun n => by split_ifs <;> simp)
      (fun n => by split_ifs <;> simp)
      (fun n hn => by simp only [mixed_ordZ_residue_iff hq (hN₀ n hn)])
    rw [div_eq_mul_inv] at this
    rw [mixedResidueMass, mixed_sampleProb_eq,
      show R₁ = _ from mixed_sampleProb_eq primeStarts X _]
    exact this
  have hmass : |((q : ℝ) - 1) * R₁ * G1 * G2 -
      ((q : ℝ) - 1) * mixedResidueMass P q primeStarts X c * G1 * G2| ≤
      ((q : ℝ) - 1) * (2 * N₀ * (sampleSize primeStarts X)⁻¹) := by
    rw [show ((q : ℝ) - 1) * R₁ * G1 * G2 -
        ((q : ℝ) - 1) * mixedResidueMass P q primeStarts X c * G1 * G2 =
        ((q : ℝ) - 1) * (R₁ - mixedResidueMass P q primeStarts X c) * (G1 * G2) by ring,
      abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (q : ℝ) - 1),
      abs_of_nonneg (mul_nonneg hG10 hG20)]
    have hGG : G1 * G2 ≤ 1 := mul_le_one₀ hG1 hG20 hG2
    calc ((q : ℝ) - 1) * |R₁ - mixedResidueMass P q primeStarts X c| * (G1 * G2)
        ≤ ((q : ℝ) - 1) * (2 * N₀ * (sampleSize primeStarts X)⁻¹) * 1 := by gcongr
      _ = _ := mul_one _
  have hBL : (sampleSize primeStarts X)⁻¹ ≤ mixedL s X ^ (η - 3 / 2) :=
    hBinv.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hBL2 : ((q : ℝ) - 1) * (2 * N₀ * (sampleSize primeStarts X)⁻¹) ≤
      2 * ((q : ℝ) - 1) * N₀ * mixedL s X ^ (η - 3 / 2) := by
    have h := mul_le_mul_of_nonneg_left hBL (show (0 : ℝ) ≤ 2 * ((q : ℝ) - 1) * N₀ by positivity)
    calc ((q : ℝ) - 1) * (2 * N₀ * (sampleSize primeStarts X)⁻¹)
        = 2 * ((q : ℝ) - 1) * N₀ * (sampleSize primeStarts X)⁻¹ := by ring
      _ ≤ _ := h
  have hpos : 0 ≤ (|CG| / A * mixedW η' (mixedL s X)) *
      (K * Real.sqrt (Real.log (mixedL s X) / mixedL s X)) ^ (2 + 1) +
      ((|CG| * mixedL s X ^ (-(5 : ℝ)) + 4 * N₀ * (sampleSize primeStarts X)⁻¹) / A) *
      (K * Real.sqrt (Real.log (mixedL s X) / mixedL s X)) ^ 2 +
      mixedL s X ^ (-(3 / 2 : ℝ)) := by positivity
  have hE := hinv.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cerr) hpos).trans
    (mul_le_mul_of_nonneg_left herr (abs_nonneg Cerr)))
  calc _ ≤ |sampleProb primeStarts X (fun n =>
          (zeckZ (intEval P n) : ℤ) = a ∧ (ordZ q (intEval P n) : ℤ) = c) -
          ((q : ℝ) - 1) * R₁ * G1 * G2| +
        |((q : ℝ) - 1) * R₁ * G1 * G2 -
          ((q : ℝ) - 1) * mixedResidueMass P q primeStarts X c * G1 * G2| := abs_sub_le _ _ _
    _ ≤ |Cerr| * ((|CG| / A * K ^ 3 + (|CG| + 4 * N₀) / A * K ^ 2 + 1) *
          mixedL s X ^ (η - 3 / 2)) + 2 * ((q : ℝ) - 1) * N₀ * mixedL s X ^ (η - 3 / 2) :=
        add_le_add hE (hmass.trans hBL2)
    _ = _ := by
        rw [show -(3 / 2 : ℝ) + η = η - 3 / 2 by ring]
        ring

end GelfondSarnak.LocalLaws
