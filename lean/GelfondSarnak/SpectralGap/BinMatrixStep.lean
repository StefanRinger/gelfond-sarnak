import GelfondSarnak.Spectral.BinaryTriangularProducts

/-!
# From scalar determinant products to matrix products

Paper: e:binary-matrix-products, deterministic part. Along one orbit, lower bounds for the first
coordinate of the invariant section and upper bounds for the determinant products give an upper
bound for the matrix product.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

theorem bin_frobeniusNorm_le_entries (M : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusNorm M ≤ ‖M 0 0‖ + ‖M 0 1‖ + (‖M 1 0‖ + ‖M 1 1‖) := by
  unfold frobeniusNorm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_two]
  have h1 := norm_nonneg (M 0 0)
  have h2 := norm_nonneg (M 0 1)
  have h3 := norm_nonneg (M 1 0)
  have h4 := norm_nonneg (M 1 1)
  nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3,
    mul_nonneg h2 h4, mul_nonneg h3 h4]

theorem bin_entry_le_frobeniusNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ‖M i j‖ ≤ frobeniusNorm M := by
  unfold frobeniusNorm
  apply Real.le_sqrt_of_sq_le
  calc ‖M i j‖ ^ 2 ≤ ∑ l, ‖M i l‖ ^ 2 :=
        Finset.single_le_sum (f := fun l => ‖M i l‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ l, ‖M k l‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)

/-- The first and second section coordinates. -/
def binSection (z : Fin 2 → FrequencyCircle) (a : Fin 2) : ℂ := 1 - fourier 1 (z a)

theorem binSection_norm_le (z : Fin 2 → FrequencyCircle) (a : Fin 2) : ‖binSection z a‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have : ‖(fourier 1 (z a) : ℂ)‖ = 1 := Circle.norm_coe _
  rw [this, norm_one]; norm_num

/-- Paper: e:binary-matrix-products, deterministic part. -/
theorem bin_matrix_product_bound (σ : Substitution (Fin 2)) (A : ℝ) (hA : 1 ≤ A)
    (hbound : ∀ z, frobeniusNorm (additiveFourierProduct σ 1 z) ≤ A)
    (z : Fin 2 → FrequencyCircle) (m : ℕ) (δ P ω : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hP : 1 ≤ P)
    (hω : 0 ≤ ω)
    (h1 : ∀ j ≤ m, δ ≤ ‖binSection ((incidenceTorusAction σ)^[j] z) 0‖)
    (h2 : ∀ j ≤ m, ∏ l ∈ Finset.range j,
      ‖(additiveFourierProduct σ 1 ((incidenceTorusAction σ)^[l] z)).det‖ ≤
        P * Real.exp (ω * j)) :
    frobeniusNorm (additiveFourierProduct σ m z) ≤
      60 * A * (m + 1) * P * (1 / δ) ^ 3 * Real.exp (ω * m) := by
  let w : ℕ → Fin 2 → FrequencyCircle := fun j => (incidenceTorusAction σ)^[j] z
  -- outside the range the orbit data are replaced by harmless frames
  let u : ℕ → ℂ := fun j => if j ≤ m then binSection (w j) 0 else 1
  let v : ℕ → ℂ := fun j => binSection (w j) 1
  let Bm : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j => additiveFourierProduct σ 1 (w j)
  have hu0 : ∀ j, u j ≠ 0 := by
    intro j
    by_cases hj : j ≤ m
    · simp only [u, ite_eq_left hj]
      exact norm_pos_iff.mp (hδ.trans_le (h1 j hj))
    · simp [u, hj]
  have hul : ∀ j ≤ m, δ ≤ ‖u j‖ := by
    intro j hj; simp only [u, ite_eq_left hj]; exact h1 j hj
  have huu : ∀ j ≤ m, ‖u j‖ ≤ 2 := by
    intro j hj; simp only [u, ite_eq_left hj]; exact binSection_norm_le _ _
  have hvu : ∀ j, ‖v j‖ ≤ 2 := fun j => binSection_norm_le _ _
  let R : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j => binarySectionFrame (u j) (v j)
  let S : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j => binarySectionFrameInverse (u j) (v j)
  have hRS : ∀ j, R j * S j = 1 := fun j => (binary_section_frame_inverse _ _ (hu0 j)).1
  have hSR : ∀ j, S j * R j = 1 := fun j => (binary_section_frame_inverse _ _ (hu0 j)).2
  have hδi : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1
  have hstep : ∀ j < m, S (j + 1) * Bm j * R j =
      binaryTriangularMatrix ((Bm j) 0 1 / u (j + 1)) ((Bm j).det * u j / u (j + 1)) := by
    intro j hj
    apply binary_section_triangularization _ _ _ _ _ (hu0 _)
    have hs := additiveFourierProduct_invariantSection σ 1 (w j)
    have hwj : (incidenceTorusAction σ)^[1] (w j) = w (j + 1) :=
      (Function.iterate_succ_apply' _ _ _).symm
    rw [hwj] at hs
    have e1 : ![u j, v j] = fun i => 1 - fourier 1 (w j i) := by
      ext i; fin_cases i <;> simp [u, v, binSection, hj.le]
    have e2 : ![u (j + 1), v (j + 1)] = fun i => 1 - fourier 1 (w (j + 1) i) := by
      ext i; fin_cases i <;> simp [u, v, binSection, Nat.succ_le_of_lt hj]
    rw [e1, e2]; exact hs
  let c : ℕ → ℂ := fun j => (Bm j) 0 1 / u (j + 1)
  let d : ℕ → ℂ := fun j => (Bm j).det * u j / u (j + 1)
  have hcongr : ∀ k ≤ m, descendingBinaryProduct (fun j => S (j + 1) * Bm j * R j) k =
      descendingBinaryProduct (fun j => binaryTriangularMatrix (c j) (d j)) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [descendingBinaryProduct, descendingBinaryProduct, ih (by omega),
        hstep k (by omega)]
  have hprod : additiveFourierProduct σ m z =
      R m * descendingBinaryProduct (fun j => binaryTriangularMatrix (c j) (d j)) m * S 0 := by
    rw [← hcongr m le_rfl, descending_binary_frame_identity Bm R S hRS hSR,
      additiveFourierProduct_eq_descending]
    calc descendingBinaryProduct Bm m = 1 * descendingBinaryProduct Bm m * 1 := by simp
      _ = (R m * S m) * descendingBinaryProduct Bm m * (R 0 * S 0) := by rw [hRS m, hRS 0]
      _ = _ := by simp only [mul_assoc]
  have hdprod : ∀ j ≤ m, ∏ l ∈ Finset.range j, ‖d l‖ =
      (∏ l ∈ Finset.range j, ‖(Bm l).det‖) * (‖u 0‖ / ‖u j‖) := by
    intro j hj
    induction j with
    | zero => simp [hu0]
    | succ j ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, ih (by omega)]
        have := norm_ne_zero_iff.mpr (hu0 j)
        have := norm_ne_zero_iff.mpr (hu0 (j + 1))
        simp only [d, norm_mul, norm_div]
        field_simp
  have hdle : ∀ j ≤ m, ∏ l ∈ Finset.range j, ‖d l‖ ≤ 2 * (1 / δ) * P * Real.exp (ω * m) := by
    intro j hj
    rw [hdprod j hj]
    have hr : ‖u 0‖ / ‖u j‖ ≤ 2 * (1 / δ) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (huu 0 (Nat.zero_le _)) (one_div_le_one_div_of_le hδ (hul j hj))
        (by positivity) (by norm_num)
    have he : Real.exp (ω * j) ≤ Real.exp (ω * m) := by
      apply Real.exp_le_exp.mpr
      have : (j : ℝ) ≤ m := by exact_mod_cast hj
      gcongr
    calc _ ≤ (P * Real.exp (ω * m)) * (2 * (1 / δ)) := by
          apply mul_le_mul ((h2 j hj).trans _) hr (by positivity) (by positivity)
          gcongr
      _ = _ := by ring
  have hcle : ∀ j < m, ‖c j‖ ≤ A * (1 / δ) := by
    intro j hj
    simp only [c, norm_div]
    rw [div_eq_mul_one_div]
    exact mul_le_mul ((bin_entry_le_frobeniusNorm _ _ _).trans (hbound _))
      (one_div_le_one_div_of_le hδ (hul _ hj)) (by positivity) (by linarith)
  set Y := P * Real.exp (ω * m) with hY
  have hY1 : 1 ≤ Y := by
    have : 1 ≤ Real.exp (ω * m) := Real.one_le_exp (by positivity)
    nlinarith
  set D := 1 / δ with hD
  have hT := descending_binary_triangular_norm_bound c d m
  have hsum : ∑ j ∈ Finset.range m, ‖c j‖ * ∏ l ∈ Finset.range j, ‖d l‖ ≤
      m * (2 * A * D ^ 2 * Y) := by
    calc _ ≤ ∑ _j ∈ Finset.range m, (A * D) * (2 * D * P * Real.exp (ω * m)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_range.mp hj
          exact mul_le_mul (hcle j hj') (hdle j hj'.le)
            (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hY]; ring
  have hTle : frobeniusNorm (descendingBinaryProduct
      (fun j => binaryTriangularMatrix (c j) (d j)) m) ≤ 3 * A * (m + 1) * D ^ 2 * Y := by
    refine hT.trans ?_
    have h3 := hdle m le_rfl
    have hD2 : D ≤ D ^ 2 := by nlinarith
    have hAD : D ^ 2 * Y ≤ A * (D ^ 2 * Y) := le_mul_of_one_le_left (by positivity) hA
    have h4 : D * Y ≤ D ^ 2 * Y := by gcongr
    have h5 : 1 ≤ D ^ 2 * Y := by nlinarith
    have h6 : 2 * D * P * Real.exp (ω * m) = 2 * (D * Y) := by rw [hY]; ring
    rw [h6] at h3
    have h7 : 0 ≤ (m : ℝ) * (A * (D ^ 2 * Y)) := by positivity
    nlinarith
  have hR : frobeniusNorm (R m) ≤ 5 := by
    refine (bin_frobeniusNorm_le_entries _).trans ?_
    have := huu m le_rfl
    have := hvu m
    simp [R, binarySectionFrame]; linarith
  have hS : frobeniusNorm (S 0) ≤ 4 * D := by
    refine (bin_frobeniusNorm_le_entries _).trans ?_
    have h5 : ‖(u 0)⁻¹‖ ≤ D := by
      rw [norm_inv, inv_eq_one_div]
      exact one_div_le_one_div_of_le hδ (hul 0 (Nat.zero_le _))
    have h6 : ‖v 0 / u 0‖ ≤ 2 * D := by
      rw [div_eq_mul_inv, norm_mul]
      exact mul_le_mul (hvu 0) h5 (norm_nonneg _) (by norm_num)
    have e : ‖(S 0) 0 0‖ + ‖(S 0) 0 1‖ + (‖(S 0) 1 0‖ + ‖(S 0) 1 1‖) =
        ‖(u 0)⁻¹‖ + (‖v 0 / u 0‖ + 1) := by
      simp [S, binarySectionFrameInverse, -norm_inv, -norm_div]
    rw [e]; linarith
  rw [hprod]
  refine (frobeniusNorm_triple_mul_le _ _ _).trans ?_
  calc _ ≤ 5 * (3 * A * (m + 1) * D ^ 2 * Y) * (4 * D) := by
        apply mul_le_mul (mul_le_mul hR hTle (frobeniusNorm_nonneg _) (by norm_num)) hS
          (frobeniusNorm_nonneg _) (by positivity)
    _ = _ := by rw [hY]; ring

end GelfondSarnak.Spectral
