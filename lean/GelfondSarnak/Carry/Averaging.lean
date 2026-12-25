module

public import GelfondSarnak.Carry.Marginals
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Averaging the carry contraction over original offsets

The good-block count is bounded by the sum of individual failure
counts. Convexity of the exponential then reduces the joint law to
the original one-coordinate marginals.
-/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory
open scoped BigOperators

theorem length_filter_ofFn_eq_sum {α : Type*} (p : α → Prop) {m : ℕ}
    (f : Fin m → α) :
    ((List.ofFn f).filter fun x => p x).length = ∑ h : Fin m, if p (f h) then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    by_cases h : p (f 0) <;> simp [h, ih, Nat.add_comm]

theorem goodCarryBlockCount_ofFn {a s q Z H m : ℕ} (j₀ : Fin s)
    (d : Fin m → Fin s → Fin (Z * H)) :
    goodCarryBlockCount (a := a) (q := q) j₀ (List.ofFn d) =
      ∑ h : Fin m, if GoodCarryBlock (a := a) (q := q) j₀ (d h) then 1 else 0 :=
  length_filter_ofFn_eq_sum (GoodCarryBlock (a := a) (q := q) j₀) d

/-- Paper: `b:lem-randomoffsets`, the distinguished zero offset contributes no failures. -/
def foreignFailureCount {a s q Z H m : ℕ} (j₀ : Fin s)
    (d : Fin m → Fin s → Fin (Z * H)) (j : Fin s) : ℕ :=
  if j = j₀ then 0 else blockFailureCount (badOffsetSet a q Z H) (fun h => d h j)

theorem foreignFailureCount_eq_sum {a s q Z H m : ℕ} (j₀ : Fin s)
    (d : Fin m → Fin s → Fin (Z * H)) (j : Fin s) :
    foreignFailureCount (a := a) (q := q) j₀ d j =
      ∑ h : Fin m, if j = j₀ then 0 else if d h j ∈ badOffsetSet a q Z H then 1 else 0 := by
  by_cases hj : j = j₀ <;> simp [foreignFailureCount, hj, blockFailureCount]

/-- Paper: `b:lem-randomoffsets`, every bad block is charged to an original foreign offset. -/
theorem length_le_goodCarryBlockCount_add_failures {a s q Z H m : ℕ} (j₀ : Fin s)
    (d : Fin m → Fin s → Fin (Z * H)) :
    m ≤ goodCarryBlockCount (a := a) (q := q) j₀ (List.ofFn d) +
      ∑ j : Fin s, foreignFailureCount (a := a) (q := q) j₀ d j := by
  have hpoint (h : Fin m) :
      1 ≤ (if GoodCarryBlock (a := a) (q := q) j₀ (d h) then 1 else 0) +
        ∑ j : Fin s, if j = j₀ then 0 else if d h j ∈ badOffsetSet a q Z H then 1 else 0 := by
    by_cases hg : GoodCarryBlock (a := a) (q := q) j₀ (d h)
    · simp [hg]
    · have hnot : ∃ j : Fin s, j ≠ j₀ ∧ ¬GoodOffset a q Z H (d h j).val := by
        simp only [GoodCarryBlock] at hg
        push_neg at hg
        exact hg
      obtain ⟨j, hj, hbad⟩ := hnot
      have hmem : d h j ∈ badOffsetSet a q Z H := by simp [badOffsetSet, hbad]
      have hsum := Finset.single_le_sum (f := fun j : Fin s =>
        if j = j₀ then (0 : ℕ) else if d h j ∈ badOffsetSet a q Z H then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa [hg, hj, hmem] using hsum
  calc
    m = ∑ _h : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ h : Fin m,
        ((if GoodCarryBlock (a := a) (q := q) j₀ (d h) then 1 else 0) +
          ∑ j : Fin s, if j = j₀ then 0 else if d h j ∈ badOffsetSet a q Z H then 1 else 0) :=
      Finset.sum_le_sum fun h _ => hpoint h
    _ = _ := by
      rw [Finset.sum_add_distrib, goodCarryBlockCount_ofFn, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => (foreignFailureCount_eq_sum j₀ d j).symm

/-- Paper: `b:lem-randomoffsets`, the arithmetic-geometric mean step for arbitrary joint offsets. -/
theorem exp_sum_le_average_exp {s : ℕ} (hs : 0 < s) (t : ℝ) (V : Fin s → ℝ) :
    Real.exp (t * ∑ j : Fin s, V j) ≤
      (∑ j : Fin s, Real.exp ((s : ℝ) * t * V j)) / (s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hsne : (s : ℝ) ≠ 0 := hsR.ne'
  have h := convexOn_exp.map_sum_le
    (t := Finset.univ) (w := fun _ : Fin s => (s : ℝ)⁻¹)
    (p := fun j : Fin s => (s : ℝ) * t * V j)
    (fun _ _ => inv_nonneg.2 hsR.le)
    (by simp [hsne]) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have hl : (∑ j : Fin s, (s : ℝ)⁻¹ * ((s : ℝ) * t * V j)) =
      t * ∑ j : Fin s, V j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [hl, ← Finset.mul_sum] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

/-- Paper: `b:lem-randomoffsets`, the square root of the actual carry mean is controlled by
one-offset moments. -/
theorem sqrt_norm_carryIterate_le_average {a s q b H m : ℕ} (ha : 0 < a) (hq : 2 ≤ q)
    (hZ : (a + 2) ^ 2 ≤ q ^ b) (hH : q < H)
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (d : Fin m → Fin s → Fin (q ^ b * H)) (hd₀ : ∀ h, (d h j₀).val = 0)
    (f : CarryState a s → ℂ) (hf : ∀ r, ‖f r‖ ≤ 1) (r : CarryState a s) :
    let g := carryDefect q (w j₀) / (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ)
    Real.sqrt ‖carryIterate (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) q w (List.ofFn d) f r‖ ≤
      Real.exp (-g * (m : ℝ) / 2) *
        ((∑ j : Fin s, Real.exp ((s : ℝ) * g / 2 *
          foreignFailureCount (a := a) (q := q) j₀ d j)) / (s : ℝ)) := by
  dsimp only
  let g := carryDefect q (w j₀) / (((q ^ b * H) ^ (a + 1) : ℕ) : ℝ)
  have hg : 0 ≤ g := div_nonneg (carryDefect_nonneg q (w j₀)) (by positivity)
  have hdlist : ∀ ds ∈ List.ofFn d, (ds j₀).val = 0 := by
    intro ds hds
    obtain ⟨h, rfl⟩ := List.mem_ofFn.1 hds
    exact hd₀ h
  have hiter := norm_carryIterate_le_exp ha hq hZ hH w hw j₀ (List.ofFn d) hdlist f hf r
  have hcount : (m : ℝ) ≤
      (goodCarryBlockCount (a := a) (q := q) j₀ (List.ofFn d) : ℝ) +
      ∑ j : Fin s, (foreignFailureCount (a := a) (q := q) j₀ d j : ℝ) := by
    exact_mod_cast length_le_goodCarryBlockCount_add_failures j₀ d
  have hs : 0 < s := Nat.zero_lt_of_lt j₀.isLt
  have hexp := exp_sum_le_average_exp hs (g / 2)
    (fun j => (foreignFailureCount (a := a) (q := q) j₀ d j : ℝ))
  have hsqrt : Real.sqrt ‖carryIterate (Nat.mul_pos (isolation_cut_pos hZ) (by omega)) q w
      (List.ofFn d) f r‖ ≤
      Real.exp (-g * (m : ℝ) / 2 + g / 2 *
        ∑ j : Fin s, (foreignFailureCount (a := a) (q := q) j₀ d j : ℝ)) := by
    apply Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    calc
      _ ≤ Real.exp (-g * goodCarryBlockCount (a := a) (q := q) j₀ (List.ofFn d)) := hiter
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        nlinarith [mul_nonneg hg (sub_nonneg.2 hcount)]
  rw [Real.exp_add] at hsqrt
  have hexp' : Real.exp (g / 2 * ∑ j : Fin s,
      (foreignFailureCount (a := a) (q := q) j₀ d j : ℝ)) ≤
      (∑ j : Fin s, Real.exp ((s : ℝ) * g / 2 *
        foreignFailureCount (a := a) (q := q) j₀ d j)) / (s : ℝ) := by
    simpa only [mul_div_assoc] using hexp
  exact hsqrt.trans (mul_le_mul_of_nonneg_left hexp' (Real.exp_pos _).le)

/-- Paper: `b:lem-randomoffsets`, the explicit average of original one-offset moments. -/
def offsetMomentMajorant {a s q Z H Q m : ℕ} (hR : 0 < Z * H)
    (j₀ : Fin s) (D : Fin s → Fin Q) (g : ℝ) : ℝ :=
  Real.exp (-g * (m : ℝ) / 2) *
    ((∑ j : Fin s, Real.exp ((s : ℝ) * g / 2 *
      foreignFailureCount (a := a) (q := q) j₀
        (fun h j => radixPrefix hR m (D j) h) j)) / (s : ℝ))

theorem integrable_offsetMomentMajorant {Ω : Type*} [MeasurableSpace Ω]
    {a s q Z H Q m : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (hR : 0 < Z * H) (j₀ : Fin s) (D : Ω → Fin s → Fin Q)
    (hD : ∀ j, j ≠ j₀ → Measurable (fun x => D x j)) (g : ℝ) :
    Integrable (fun x => offsetMomentMajorant (a := a) (q := q) (m := m) hR j₀ (D x) g) μ := by
  apply Integrable.const_mul
  apply Integrable.div_const
  apply integrable_finsetSum
  intro j _
  by_cases hj : j = j₀
  · simp only [foreignFailureCount, hj, ite_true, Nat.cast_zero, mul_zero, Real.exp_zero]
    exact integrable_const 1
  · simpa only [foreignFailureCount, hj, ite_false] using
      integrable_finite_marginal μ (fun x => D x j) (hD j hj)
        (fun d => Real.exp ((s : ℝ) * g / 2 *
          blockFailureCount (badOffsetSet a q Z H) (radixPrefix hR m d)))

/-- Paper: `randombound`, the original offset marginals imply the exponential block decay. -/
theorem integral_offsetMomentMajorant_le {Ω : Type*} [MeasurableSpace Ω]
    {a s q Z H Q m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hR : 0 < Z * H) (hQ : 0 < Q) (hdiv : (Z * H) ^ m ∣ Q)
    (j₀ : Fin s) (D : Ω → Fin s → Fin Q)
    (hD : ∀ j, j ≠ j₀ → Measurable (fun x => D x j))
    (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E (fun x => D x j) C)
    (g : ℝ) (hg : 0 ≤ g) (hsg : (s : ℝ) * g ≤ 1)
    (hbad : ((badOffsetSet a q Z H).card : ℝ) / ((Z * H : ℕ) : ℝ) ≤
      1 / (8 * (s : ℝ))) :
    (∫ x in E, offsetMomentMajorant (a := a) (q := q) (m := m) hR j₀ (D x) g ∂μ) ≤
      C * Real.exp (-3 * g * (m : ℝ) / 8) := by
  have hs : 0 < s := Nat.zero_lt_of_lt j₀.isLt
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  let F (j : Fin s) (x : Ω) : ℝ := Real.exp ((s : ℝ) * g / 2 *
    foreignFailureCount (a := a) (q := q) j₀
      (fun h j => radixPrefix hR m (D x j) h) j)
  have hFi (j : Fin s) : Integrable (F j) (μ.restrict E) := by
    by_cases hj : j = j₀
    · simp only [F, foreignFailureCount, hj, ite_true, Nat.cast_zero, mul_zero, Real.exp_zero]
      exact integrable_const 1
    · simpa only [F, foreignFailureCount, hj, ite_false] using
        integrable_finite_marginal (μ.restrict E) (fun x => D x j) (hD j hj)
          (fun d => Real.exp ((s : ℝ) * g / 2 *
            blockFailureCount (badOffsetSet a q Z H) (radixPrefix hR m d)))
  have hmoment (j : Fin s) : (∫ x in E, F j x ∂μ) ≤ C * Real.exp (g * (m : ℝ) / 8) := by
    by_cases hj : j = j₀
    · have hmeasure : μ.real E ≤ 1 := measureReal_le_one
      have hexp : 1 ≤ Real.exp (g * (m : ℝ) / 8) := Real.one_le_exp_iff.2 (by positivity)
      have hprod : 1 ≤ C * Real.exp (g * (m : ℝ) / 8) := by nlinarith
      simpa only [F, foreignFailureCount, hj, ite_true, Nat.cast_zero, mul_zero, Real.exp_zero,
        setIntegral_const, smul_eq_mul, mul_one] using hmeasure.trans hprod
    · simpa only [F, foreignFailureCount, hj, ite_false] using
        original_marginal_blockFailure_moment_le μ E (fun x => D x j) (hD j hj)
          C (by linarith) (hbound j hj) hR hQ hdiv hs (badOffsetSet a q Z H) g hg hsg hbad
  calc
    (∫ x in E, offsetMomentMajorant (a := a) (q := q) (m := m) hR j₀ (D x) g ∂μ) =
        Real.exp (-g * (m : ℝ) / 2) *
          ((∑ j : Fin s, ∫ x in E, F j x ∂μ) / (s : ℝ)) := by
      simp only [offsetMomentMajorant]
      rw [integral_const_mul, integral_div, integral_finsetSum _ (fun j _ => hFi j)]
    _ ≤ Real.exp (-g * (m : ℝ) / 2) *
        ((∑ _j : Fin s, C * Real.exp (g * (m : ℝ) / 8)) / (s : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply div_le_div_of_nonneg_right _ hsR.le
      exact Finset.sum_le_sum fun j _ => hmoment j
    _ = C * Real.exp (-3 * g * (m : ℝ) / 8) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ hsR.ne']
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

end GelfondSarnak
