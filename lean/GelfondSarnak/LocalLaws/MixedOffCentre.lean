import GelfondSarnak.LocalLaws.MixedBasic

/-!
# Mixed laws: the off-centre bound

Paper, Section `cllt:mixed-inversion`: "On the fixed progressions making up `E_b`, Theorem
`cllt:jointlarge` gives `O_{P,q}(L^7 exp(−c' L max(‖θ‖², ‖d_q α‖²)))`."

`mixedOffCentre_of_single` derives `MixedOffCentreStatement` from the last sentence of
Theorem `cllt:jointlarge` (`MixedJointLargeSingleStatement`): the residue condition
`P(n) ≡ b (mod q − 1)` is expanded into `q − 1` additive characters `e(k(P(n) − b)/(q − 1))`,
which are absorbed into the polynomial twist `D` (degree at most `deg P`), and
`B(X) ≫ X / log X` turns `X log⁶(2X)` into `L^7`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped BigOperators

/-- The full cut `[1, X]` with the trivial progression. -/
def mixedFullCut (X : ℝ) : ProgressionCut where
  lower := 1
  upper := X
  residue := 0
  modulus := 1
  modulus_pos := le_rfl

theorem mixedFullCut_indices {X : ℝ} (hX : 0 ≤ X) :
    (mixedFullCut X).indices ⌊X⌋₊ = Finset.Icc 1 ⌊X⌋₊ := by
  classical
  unfold ProgressionCut.indices
  apply Finset.filter_true_of_mem
  intro n hn
  rw [Finset.mem_Icc] at hn
  refine ⟨by simp only [mixedFullCut]; exact_mod_cast hn.1, ?_, ?_⟩
  · simp only [mixedFullCut]
    exact le_trans (by exact_mod_cast hn.2) (Nat.floor_le hX)
  · simp only [mixedFullCut, Nat.cast_one]
    exact Int.modEq_one

/-- The twist `D_k(x) = (k/d)(P(x) − b)` that absorbs one character of the residue expansion. -/
def mixedResidueTwist (P : Polynomial ℚ) (d k : ℕ) (b : ℤ) : Polynomial ℝ :=
  Polynomial.C ((k : ℝ) / d) * mixedRealPoly P - Polynomial.C ((k : ℝ) * (b : ℝ) / d)

theorem mixedResidueTwist_natDegree (P : Polynomial ℚ) (d k : ℕ) (b : ℤ) :
    (mixedResidueTwist P d k b).natDegree ≤ P.natDegree := by
  unfold mixedResidueTwist
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  refine max_le ?_ (by simp)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (mixedRealPoly_natDegree P).le

theorem mixedResidueTwist_eval {P : Polynomial ℚ} (hP : IntValuedPos P) (d k : ℕ) (b : ℤ) {n : ℕ}
    (hn : 1 ≤ n) :
    (mixedResidueTwist P d k b).eval (n : ℝ) = (k : ℝ) * (((intEval P n - b : ℤ) : ℝ) / d) := by
  unfold mixedResidueTwist
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    ← mixed_intEval_cast_real hP hn]
  push_cast
  ring

/-- The mixed phase of the single system `r = 1`, `S_z = S_1 = {0}`. -/
theorem mixedPhase_single (P : Polynomial ℚ) (q : ℕ) (θ α : ℝ) (D : Polynomial ℝ) (n : ℕ) :
    mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α) D n =
      eR (D.eval (n : ℝ) + (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ))) := by
  unfold mixedPhase
  congr 1
  simp only [Finset.sum_singleton, add_zero, Fin.sum_univ_one]
  ring

/-- The residue expansion of the selected sample mean into `q − 1` mixed character sums. -/
theorem mixed_sampleMean_residue_expand {P : Polynomial ℚ} (hP : IntValuedPos P) {q : ℕ} (hq : 2 ≤ q)
    (b : Bool) {X : ℝ} (hX : 0 ≤ X) (r : ℤ) (θ α : ℝ) :
    sampleMean b X (fun n => if intEval P n ≡ r [ZMOD ((q : ℤ) - 1)] then
        eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ)) else 0) =
      (((q - 1 : ℕ) : ℂ))⁻¹ * ∑ k ∈ Finset.range (q - 1),
        ((sampleSize b X : ℝ) : ℂ)⁻¹ *
          mixedCharSum P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α)
            (mixedResidueTwist P (q - 1) k r) (sampleWeight b) (mixedFullCut X) X := by
  have hd : 1 ≤ q - 1 := by omega
  have hqz : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  unfold sampleMean mixedCharSum
  rw [mixedFullCut_indices hX]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hind := mixed_residue_indicator (q - 1) hd (intEval P n) r
  rw [hqz] at hind
  have hexp : (if intEval P n ≡ r [ZMOD ((q : ℤ) - 1)] then
        eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ)) else 0) =
      (if intEval P n ≡ r [ZMOD ((q : ℤ) - 1)] then (1 : ℂ) else 0) *
        eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ)) := by
    split_ifs <;> simp
  rw [hexp, hind]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mixedPhase_single, mixedResidueTwist_eval hP (q - 1) k r hn1]
  simp only [mixed_eR_add]
  ring

/-- `log(2X) ≤ 2 log X` for `X ≥ 2`. -/
theorem mixed_log_two_mul_le {X : ℝ} (hX : 2 ≤ X) : Real.log (2 * X) ≤ 2 * Real.log X := by
  rw [Real.log_mul (by norm_num) (by linarith)]
  have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  linarith

/-- Paper: Section `cllt:mixed-inversion`, the off-centre bound, from the last sentence of
Theorem `cllt:jointlarge`. -/
theorem mixedOffCentre_of_single (hS : MixedJointLargeSingleStatement) :
    MixedOffCentreStatement := by
  intro P hP hdeg hlead q hq primeStarts
  obtain ⟨c, hc, C, hC, hbound⟩ := hS P hP hdeg hlead q hq P.natDegree
  have hs : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hdeg
  have hspos : (0 : ℝ) < P.natDegree := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c / P.natDegree, div_pos hc hspos, 6 / Real.log 2 * C * 2 ^ 6, 2,
    fun X hX r θ α => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hlogX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlogXpos : 0 < Real.log X := lt_of_lt_of_le hlog2 hlogX
  have hB := mixed_sampleSize_pos primeStarts hX
  have hBl := mixed_sampleSize_lower primeStarts hX
  set M := max (distZ θ ^ 2) (distZ (((q : ℝ) - 1) * α) ^ 2) with hM
  set K := C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * M * Real.log X)) with hK
  -- each character sum is bounded by `K`
  have hk : ∀ k ∈ Finset.range (q - 1),
      ‖mixedCharSum P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α)
          (mixedResidueTwist P (q - 1) k r) (sampleWeight primeStarts) (mixedFullCut X) X‖ ≤ K := by
    intro k _
    obtain ⟨h1, h2⟩ := hbound X hX (sampleWeight primeStarts) (mixedFullCut X) le_rfl le_rfl θ α
      (mixedResidueTwist P (q - 1) k r) (mixedResidueTwist_natDegree P (q - 1) k r)
    rcases le_total (distZ θ ^ 2) (distZ (((q : ℝ) - 1) * α) ^ 2) with hle | hle
    · rw [hK, hM, max_eq_right hle]
      exact h2
    · rw [hK, hM, max_eq_left hle]
      exact h1
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- the expansion
  rw [mixed_sampleMean_residue_expand hP hq primeStarts hX0 r θ α]
  have hd : (1 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ q - 1 by omega)
  have hmean : ‖(((q - 1 : ℕ) : ℂ))⁻¹ * ∑ k ∈ Finset.range (q - 1),
        ((sampleSize primeStarts X : ℝ) : ℂ)⁻¹ *
          mixedCharSum P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α)
            (mixedResidueTwist P (q - 1) k r) (sampleWeight primeStarts) (mixedFullCut X) X‖ ≤
      (sampleSize primeStarts X)⁻¹ * K := by
    rw [norm_mul]
    have hsum : ‖∑ k ∈ Finset.range (q - 1), ((sampleSize primeStarts X : ℝ) : ℂ)⁻¹ *
          mixedCharSum P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α)
            (mixedResidueTwist P (q - 1) k r) (sampleWeight primeStarts) (mixedFullCut X) X‖ ≤
        ((q - 1 : ℕ) : ℝ) * ((sampleSize primeStarts X)⁻¹ * K) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ k ∈ Finset.range (q - 1), ‖((sampleSize primeStarts X : ℝ) : ℂ)⁻¹ *
          mixedCharSum P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α)
            (mixedResidueTwist P (q - 1) k r) (sampleWeight primeStarts) (mixedFullCut X) X‖ ≤
          (sampleSize primeStarts X)⁻¹ * K := by
        intro k hk'
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
        exact mul_le_mul_of_nonneg_left (hk k hk') (inv_nonneg.mpr hB.le)
      refine (Finset.sum_le_sum this).trans ?_
      simp
    rw [norm_inv, Complex.norm_natCast]
    calc ((q - 1 : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (q - 1),
          ((sampleSize primeStarts X : ℝ) : ℂ)⁻¹ *
          mixedCharSum P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α)
            (mixedResidueTwist P (q - 1) k r) (sampleWeight primeStarts) (mixedFullCut X) X‖
        ≤ ((q - 1 : ℕ) : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ) * ((sampleSize primeStarts X)⁻¹ * K)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (sampleSize primeStarts X)⁻¹ * K := by
          field_simp
  refine hmean.trans ?_
  -- `B(X)⁻¹ ≤ 6 log X / (log 2 · X)`
  have hBinv : (sampleSize primeStarts X)⁻¹ ≤ 6 / Real.log 2 * Real.log X / X := by
    have h := inv_anti₀ (by positivity) hBl
    refine h.trans (le_of_eq ?_)
    field_simp
  have hL : mixedL P.natDegree X = (P.natDegree : ℝ) * Real.log X := rfl
  have hlogL : Real.log X ≤ mixedL P.natDegree X := by
    rw [hL]; nlinarith
  have h2X : Real.log (2 * X) ≤ 2 * mixedL P.natDegree X :=
    (mixed_log_two_mul_le hX).trans (by linarith)
  have hlog2X : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hLnn : 0 ≤ mixedL P.natDegree X := by linarith
  have hexp : Real.exp (-(c * M * Real.log X)) =
      Real.exp (-(c / P.natDegree * mixedL P.natDegree X * M)) := by
    congr 1
    rw [hL]
    field_simp
  have hE : 0 ≤ Real.exp (-(c * M * Real.log X)) := (Real.exp_pos _).le
  calc (sampleSize primeStarts X)⁻¹ * K
      ≤ 6 / Real.log 2 * Real.log X / X * K :=
        mul_le_mul_of_nonneg_right hBinv hK0
    _ = 6 / Real.log 2 * C * (Real.log X * Real.log (2 * X) ^ 6) *
          Real.exp (-(c * M * Real.log X)) := by
        rw [hK]; field_simp
    _ ≤ 6 / Real.log 2 * C * (mixedL P.natDegree X * (2 * mixedL P.natDegree X) ^ 6) *
          Real.exp (-(c * M * Real.log X)) := by
        gcongr
    _ = 6 / Real.log 2 * C * 2 ^ 6 * mixedL P.natDegree X ^ 7 *
          Real.exp (-(c / P.natDegree * mixedL P.natDegree X * M)) := by
        rw [hexp]; ring

end GelfondSarnak.LocalLaws
