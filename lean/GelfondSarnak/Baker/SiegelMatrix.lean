import GelfondSarnak.Baker.ArithHouse
import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionExponent

/-!
# The integer Siegel matrix for three logarithms

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. Cijsouw–Waldschmidt, Compositio Math. 34 (1977),
§4, Step 1 (pp. 185–186) with Lemma 1 (Siegel, p. 179), for the frequencies
`i log u + j log v + l log w`, `w ∈ K` not necessarily integral.

Rows are `(r, k₁, k₂, s) ∈ [0,T)³ × [0,S)`, columns `(t, i, j, l)`. The common denominator is
`lcm(1..R)^T · N^{2T} · D_w^{L₃ S}` with `D_w w` integral. The entries are algebraic integers, a
nonzero integer kernel vector gives the initial integer jets (`tripleIntegerJets` at `J = 0`).
Structure follows `LambertDigits/Transcendence/LinearForms/AuxiliaryFunctionMatrix.lean`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix NumberField

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms Height

attribute [local instance] Matrix.seminormedAddCommGroup

abbrev TripleSeedRows (P : TripleParameters) := Fin P.T × Fin P.T × Fin P.T × Fin P.S

abbrev TripleSeedCols (P : TripleParameters) :=
  (Fin P.R × Fin P.M) × Fin (P.L₁ + 1) × Fin (P.L₂ + 1) × Fin (P.L₃ + 1)

/-- Common denominator `lcm(1..R)^T · N^T · N^T · D_w^{L₃ S}`. -/
def tripleSeedDenominator (P : TripleParameters) (N Dw : ℕ) : ℕ :=
  feldmanLcm P.R ^ P.T * N ^ P.T * N ^ P.T * Dw ^ (P.L₃ * P.S)

theorem tripleSeedDenominator_pos (P : TripleParameters) {N Dw : ℕ} (hN : 1 ≤ N)
    (hDw : 1 ≤ Dw) : 0 < tripleSeedDenominator P N Dw :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (feldmanLcm_pos P.R) _)
    (pow_pos (by omega) _)) (pow_pos (by omega) _)) (pow_pos (by omega) _)

/-- The frequency denominators `N` are cleared exactly. -/
theorem freq_sub_common_denominator_int {F : Type*} [Field F] [CharZero F]
    (i l : ℕ) (a : ℤ) (N k T : ℕ) (hN : 1 ≤ N) (hk : k ≤ T) :
    (N : F) ^ T * ((i : F) - (l : F) * ((a : F) / (N : F))) ^ k =
      (((N : ℤ) ^ (T - k) * ((N : ℤ) * (i : ℤ) - (l : ℤ) * a) ^ k : ℤ) : F) := by
  have hN0 : (N : F) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hfreq : (i : F) - (l : F) * ((a : F) / (N : F)) =
      ((N : F) * (i : F) - (l : F) * (a : F)) / (N : F) := by field_simp
  rw [hfreq, div_pow, show (N : F) ^ T = (N : F) ^ (T - k) * (N : F) ^ k by
    rw [← pow_add, Nat.sub_add_cancel hk]]
  push_cast
  field_simp

/-- The matrix entry at row `(r, k₁, k₂, s)` and column `(t, i, j, l)`. -/
def tripleSeedEntry (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ) (N Dw : ℕ)
    (row : TripleSeedRows P) (col : TripleSeedCols P) : b.K :=
  (tripleSeedDenominator P N Dw : b.K) *
    (((Polynomial.derivative^[(row.1 : ℕ)])
      (dyadicFeldmanBasis (F := b.K) P.R P.M col.1)).eval ((row.2.2.2 : ℕ) : b.K)) *
    (((col.2.1 : ℕ) : b.K) - ((col.2.2.2 : ℕ) : b.K) * ((b₁ : b.K) / (N : b.K))) ^
      (row.2.1 : ℕ) *
    (((col.2.2.1 : ℕ) : b.K) - ((col.2.2.2 : ℕ) : b.K) * ((b₂ : b.K) / (N : b.K))) ^
      (row.2.2.1 : ℕ) *
    b.u ^ ((col.2.1 : ℕ) * (row.2.2.2 : ℕ)) *
    b.v ^ ((col.2.2.1 : ℕ) * (row.2.2.2 : ℕ)) *
    w ^ ((col.2.2.2 : ℕ) * (row.2.2.2 : ℕ))

/-- Every entry is an algebraic integer. -/
theorem tripleSeedEntry_isIntegral (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N Dw : ℕ) (hN : 1 ≤ N) (hDw : IsIntegral ℤ ((Dw : b.K) * w))
    (row : TripleSeedRows P) (col : TripleSeedCols P) :
    IsIntegral ℤ (tripleSeedEntry b w P b₁ b₂ N Dw row col) := by
  have hu : IsIntegral ℤ b.u :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := b.K) (B := ℝ)).mp b.u_integral
  have hv : IsIntegral ℤ b.v :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := b.K) (B := ℝ)).mp b.v_integral
  obtain ⟨z, hz⟩ := feldmanBasis_common_denominator_eval_nat_int (F := b.K)
    P.R (col.1.1 : ℕ) ((col.1.2 : ℕ) + 1) (row.2.2.2 : ℕ) (row.1 : ℕ) P.T
    (Nat.le_of_lt row.1.isLt)
  change (feldmanLcm P.R : b.K) ^ P.T *
    (((Polynomial.derivative^[(row.1 : ℕ)])
      (dyadicFeldmanBasis (F := b.K) P.R P.M col.1)).eval ((row.2.2.2 : ℕ) : b.K)) =
    (z : b.K) at hz
  have hf₁ := freq_sub_common_denominator_int (F := b.K) (col.2.1 : ℕ) (col.2.2.2 : ℕ) b₁ N
    (row.2.1 : ℕ) P.T hN (Nat.le_of_lt row.2.1.isLt)
  have hf₂ := freq_sub_common_denominator_int (F := b.K) (col.2.2.1 : ℕ) (col.2.2.2 : ℕ) b₂ N
    (row.2.2.1 : ℕ) P.T hN (Nat.le_of_lt row.2.2.1.isLt)
  have hls : (col.2.2.2 : ℕ) * (row.2.2.2 : ℕ) ≤ P.L₃ * P.S :=
    Nat.mul_le_mul (Nat.le_of_lt_succ col.2.2.2.isLt) (Nat.le_of_lt row.2.2.2.isLt)
  have hw : (Dw : b.K) ^ (P.L₃ * P.S) * w ^ ((col.2.2.2 : ℕ) * (row.2.2.2 : ℕ)) =
      (Dw : b.K) ^ (P.L₃ * P.S - (col.2.2.2 : ℕ) * (row.2.2.2 : ℕ)) *
        ((Dw : b.K) * w) ^ ((col.2.2.2 : ℕ) * (row.2.2.2 : ℕ)) := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hls]
  have heq : tripleSeedEntry b w P b₁ b₂ N Dw row col =
      ((feldmanLcm P.R : b.K) ^ P.T *
        (((Polynomial.derivative^[(row.1 : ℕ)])
          (dyadicFeldmanBasis (F := b.K) P.R P.M col.1)).eval ((row.2.2.2 : ℕ) : b.K))) *
      ((N : b.K) ^ P.T *
        (((col.2.1 : ℕ) : b.K) - ((col.2.2.2 : ℕ) : b.K) * ((b₁ : b.K) / (N : b.K))) ^
          (row.2.1 : ℕ)) *
      ((N : b.K) ^ P.T *
        (((col.2.2.1 : ℕ) : b.K) - ((col.2.2.2 : ℕ) : b.K) * ((b₂ : b.K) / (N : b.K))) ^
          (row.2.2.1 : ℕ)) *
      b.u ^ ((col.2.1 : ℕ) * (row.2.2.2 : ℕ)) *
      b.v ^ ((col.2.2.1 : ℕ) * (row.2.2.2 : ℕ)) *
      ((Dw : b.K) ^ (P.L₃ * P.S) * w ^ ((col.2.2.2 : ℕ) * (row.2.2.2 : ℕ))) := by
    simp only [tripleSeedEntry, tripleSeedDenominator, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [heq, hz, hf₁, hf₂, hw]
  exact (((((isIntegral_intCast z).mul (isIntegral_intCast _)).mul (isIntegral_intCast _)).mul
    (hu.pow _)).mul (hv.pow _)).mul ((isIntegral_natCast _).pow _ |>.mul (hDw.pow _))

/-- The integer matrix with entries in `𝓞 K`. -/
def tripleSeedIntegerMatrix (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N Dw : ℕ) (hN : 1 ≤ N) (hDw : IsIntegral ℤ ((Dw : b.K) * w)) :
    Matrix (TripleSeedRows P) (TripleSeedCols P) (𝓞 b.K) := fun row col =>
  ⟨tripleSeedEntry b w P b₁ b₂ N Dw row col,
    tripleSeedEntry_isIntegral b w P b₁ b₂ N Dw hN hDw row col⟩

def tripleSeedCoordinateMatrix (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N Dw : ℕ) (hN : 1 ≤ N) (hDw : IsIntegral ℤ ((Dw : b.K) * w)) :
    Matrix (TripleSeedRows P × (b.K →+* ℂ)) (TripleSeedCols P) ℤ :=
  integerCoordinateMatrix (cwIntegralBasis b) (tripleSeedIntegerMatrix b w P b₁ b₂ N Dw hN hDw)

/-- Number of columns. -/
def tripleSeedColumns (P : TripleParameters) : ℕ :=
  P.R * P.M * ((P.L₁ + 1) * (P.L₂ + 1) * (P.L₃ + 1))

/-- The exact Siegel bound for the integer system. -/
def tripleSeedSiegelBound (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N Dw : ℕ) (hN : 1 ≤ N) (hDw : IsIntegral ℤ ((Dw : b.K) * w)) : ℝ :=
  ((tripleSeedColumns P : ℝ) * max 1 ‖tripleSeedCoordinateMatrix b w P b₁ b₂ N Dw hN hDw‖) ^
    (((b.degree * P.T ^ 3 * P.S : ℕ) : ℝ) /
      ((tripleSeedColumns P : ℝ) - ((b.degree * P.T ^ 3 * P.S : ℕ) : ℝ)))

/-! ## From the kernel to the jets -/

/-- The algebraic moment in `K` at a natural point. -/
def tripleSeedMoment (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N r k₁ k₂ s : ℕ) (c : TripleCoefficients P) : b.K :=
  ∑ t, ∑ i, ∑ j, ∑ l, (c t i j l : b.K) *
    (((Polynomial.derivative^[r]) (dyadicFeldmanBasis (F := b.K) P.R P.M t)).eval (s : b.K)) *
    (((i : ℕ) : b.K) - ((l : ℕ) : b.K) * ((b₁ : b.K) / (N : b.K))) ^ k₁ *
    (((j : ℕ) : b.K) - ((l : ℕ) : b.K) * ((b₂ : b.K) / (N : b.K))) ^ k₂ *
    b.u ^ ((i : ℕ) * s) * b.v ^ ((j : ℕ) * s) * w ^ ((l : ℕ) * s)

theorem subfield_eval_iterate_derivative_dyadicFeldmanBasis_nat
    (K : Subfield ℝ) (R M : ℕ) (t : Fin R × Fin M) (r s : ℕ) :
    ((((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := K) R M t)).eval (s : K) : K) : ℝ) =
      ((Polynomial.derivative^[r]) (dyadicFeldmanBasis (F := ℝ) R M t)).eval (s : ℝ) := by
  have h := map_eval_iterate_derivative_dyadicFeldmanBasis K.subtype R M t r (s : K)
  norm_num at h
  exact h

theorem tripleSeedMoment_coe (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N r k₁ k₂ s : ℕ) (c : TripleCoefficients P) :
    (tripleSeedMoment b w P b₁ b₂ N r k₁ k₂ s c : ℝ) =
      ∑ t, ∑ i, ∑ j, ∑ l, (c t i j l : ℝ) *
        (((Polynomial.derivative^[r]) (dyadicFeldmanBasis (F := ℝ) P.R P.M t)).eval (s : ℝ)) *
        (((i : ℕ) : ℝ) - ((l : ℕ) : ℝ) * ((b₁ : ℝ) / (N : ℝ))) ^ k₁ *
        (((j : ℕ) : ℝ) - ((l : ℕ) : ℝ) * ((b₂ : ℝ) / (N : ℝ))) ^ k₂ *
        (b.u : ℝ) ^ ((i : ℕ) * s) * (b.v : ℝ) ^ ((j : ℕ) * s) * (w : ℝ) ^ ((l : ℕ) * s) := by
  change b.K.subtype (tripleSeedMoment b w P b₁ b₂ N r k₁ k₂ s c) = _
  simp only [tripleSeedMoment, map_sum, map_mul, map_pow, map_sub, map_div₀, map_natCast,
    map_intCast, Subfield.subtype_apply, subfield_eval_iterate_derivative_dyadicFeldmanBasis_nat]

/-- The jet of order `J = 0` at a natural point is the cast of the algebraic moment. -/
theorem tripleJet_zero_nat_eq (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (P : TripleParameters) (b₁ b₂ : ℤ) (N r k₁ k₂ s : ℕ) (c : TripleCoefficients P) :
    tripleJet b w P b₁ b₂ N 0 r k₁ k₂ c (s : ℝ) =
      (tripleSeedMoment b w P b₁ b₂ N r k₁ k₂ s c : ℝ) := by
  rw [tripleSeedMoment_coe]
  unfold tripleJet
  simp only [zero_mul, pow_zero, inv_one, one_mul, div_one]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  have hexp : Real.exp ((((i : ℕ) : ℝ) * Real.log (b.u : ℝ) +
      ((j : ℕ) : ℝ) * Real.log (b.v : ℝ) + ((l : ℕ) : ℝ) * Real.log (w : ℝ)) * (s : ℝ)) =
      (b.u : ℝ) ^ ((i : ℕ) * s) * (b.v : ℝ) ^ ((j : ℕ) * s) * (w : ℝ) ^ ((l : ℕ) * s) := by
    rw [show (((i : ℕ) : ℝ) * Real.log (b.u : ℝ) + ((j : ℕ) : ℝ) * Real.log (b.v : ℝ) +
        ((l : ℕ) : ℝ) * Real.log (w : ℝ)) * (s : ℝ) =
        (((i : ℕ) * s : ℕ) : ℝ) * Real.log (b.u : ℝ) +
          (((j : ℕ) * s : ℕ) : ℝ) * Real.log (b.v : ℝ) +
          (((l : ℕ) * s : ℕ) : ℝ) * Real.log (w : ℝ) by push_cast; ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by linarith [b.u_gt_one]), Real.exp_log (by linarith [b.v_gt_one]),
      Real.exp_log hw]
  rw [hexp]
  ring

set_option backward.isDefEq.respectTransparency.types false in
/-- An integer kernel vector gives the initial integer jets. -/
theorem tripleSeed_kernel_gives_jets (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (P : TripleParameters) (b₁ b₂ : ℤ) (N Dw : ℕ) (hN : 1 ≤ N) (hDw1 : 1 ≤ Dw)
    (hDw : IsIntegral ℤ ((Dw : b.K) * w)) (c : TripleSeedCols P → ℤ)
    (hker : ∀ row, ∑ col, c col • tripleSeedIntegerMatrix b w P b₁ b₂ N Dw hN hDw row col = 0) :
    tripleIntegerJets b w P b₁ b₂ N 0 (fun t i j l => c (t, i, j, l)) := by
  classical
  intro r k₁ k₂ s hrs hs _hodd
  simp only [pow_zero, mul_one, one_mul] at hrs hs
  have hr : r < P.T := by omega
  have hk₁ : k₁ < P.T := by omega
  have hk₂ : k₂ < P.T := by omega
  let row : TripleSeedRows P := (⟨r, hr⟩, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨s, hs⟩)
  have hsum : ∑ col, (c col : b.K) * tripleSeedEntry b w P b₁ b₂ N Dw row col = 0 := by
    let f : (𝓞 b.K) →ₐ[ℤ] b.K := IsScalarTower.toAlgHom ℤ (𝓞 b.K) b.K
    have hh := congrArg f (hker row)
    simp only [map_sum, map_zero] at hh
    have hterm (col : TripleSeedCols P) :
        f (c col • tripleSeedIntegerMatrix b w P b₁ b₂ N Dw hN hDw row col) =
          (c col : b.K) * tripleSeedEntry b w P b₁ b₂ N Dw row col := by
      change ((c col • (⟨tripleSeedEntry b w P b₁ b₂ N Dw row col,
        tripleSeedEntry_isIntegral b w P b₁ b₂ N Dw hN hDw row col⟩ :
          integralClosure ℤ b.K) : integralClosure ℤ b.K) : b.K) = _
      rw [Subalgebra.coe_smul]
      exact zsmul_eq_mul _ _
    simpa only [hterm] using hh
  have heq : (∑ col, (c col : b.K) * tripleSeedEntry b w P b₁ b₂ N Dw row col) =
      (tripleSeedDenominator P N Dw : b.K) *
        tripleSeedMoment b w P b₁ b₂ N r k₁ k₂ s (fun t i j l => c (t, i, j, l)) := by
    simp only [TripleSeedCols, tripleSeedEntry, row, tripleSeedMoment, Fintype.sum_prod_type,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [heq] at hsum
  have hD0 : (tripleSeedDenominator P N Dw : b.K) ≠ 0 := by
    exact_mod_cast (tripleSeedDenominator_pos P hN hDw1).ne'
  have hmoment := (mul_eq_zero.mp hsum).resolve_left hD0
  rw [tripleJet_zero_nat_eq b w hw, hmoment]
  simp

/-! ## Siegel's lemma -/

/-- A nonzero integer auxiliary function with the exact Siegel bound. -/
theorem triple_integer_auxiliary_matrix_bound (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (P : TripleParameters) (b₁ b₂ : ℤ) (N Dw : ℕ) (hN : 1 ≤ N) (hDw1 : 1 ≤ Dw)
    (hDw : IsIntegral ℤ ((Dw : b.K) * w))
    (hsize : b.degree * P.T ^ 3 * P.S < tripleSeedColumns P)
    (hrows : 0 < b.degree * P.T ^ 3 * P.S) :
    ∃ c : TripleCoefficients P, tripleSupport P 0 c ∧ tripleNonzero P c ∧
      tripleCoefficientBound P c (tripleSeedSiegelBound b w P b₁ b₂ N Dw hN hDw) ∧
      tripleIntegerJets b w P b₁ b₂ N 0 c := by
  classical
  have hrowcard : Fintype.card (TripleSeedRows P) * Fintype.card (b.K →+* ℂ) =
      b.degree * P.T ^ 3 * P.S := by
    simp only [TripleSeedRows, Fintype.card_prod, Fintype.card_fin,
      NumberField.Embeddings.card, b.degree_eq]
    ring
  have hcolcard : Fintype.card (TripleSeedCols P) = tripleSeedColumns P := by
    simp only [TripleSeedCols, tripleSeedColumns, Fintype.card_prod, Fintype.card_fin]
    ring
  obtain ⟨v, hv, hkernel, hnorm⟩ := exists_ne_zero_integer_solution_norm_le
    (cwIntegralBasis b) (tripleSeedIntegerMatrix b w P b₁ b₂ N Dw hN hDw)
    (by rw [hrowcard, hcolcard]; exact hsize)
    (by rw [hrowcard]; exact hrows)
  let c : TripleCoefficients P := fun t i j l => v (t, i, j, l)
  refine ⟨c, ?_, ?_, ?_, tripleSeed_kernel_gives_jets b w hw P b₁ b₂ N Dw hN hDw1 hDw v hkernel⟩
  · intro t i j l hbad
    have hi := i.isLt
    have hj := j.isLt
    have hl := l.isLt
    simp only [pow_zero, mul_one] at hbad
    omega
  · change ∃ t i j l, c t i j l ≠ 0
    by_contra! hzero
    apply hv
    funext col
    exact hzero col.1 col.2.1 col.2.2.1 col.2.2.2
  · intro t i j l
    have hcomp := norm_le_pi_norm v (t, i, j, l)
    have hb : ‖v‖ ≤ tripleSeedSiegelBound b w P b₁ b₂ N Dw hN hDw := by
      simpa only [hrowcard, hcolcard, tripleSeedSiegelBound,
        tripleSeedCoordinateMatrix] using hnorm
    have heq : |(c t i j l : ℝ)| = ‖v (t, i, j, l)‖ := by
      simp only [c, Int.norm_eq_abs]
    rw [heq]
    exact hcomp.trans hb

end GelfondSarnak.Baker
