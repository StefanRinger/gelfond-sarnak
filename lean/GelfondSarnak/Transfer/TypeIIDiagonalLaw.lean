module

public import GelfondSarnak.Transfer.TypeIIDiagonal

@[expose] public section

/-! # The original diagonal under the unchanged multiplier laws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open TestGeometry

/-- Paper: b:sp-II. The actual original interval reader lands in the unchanged dyadic multiplier
interval. -/
theorem typeIIMultiplier_readout_mem {M : ℕ} (i : Fin M) :
    M + i.val ∈ Finset.Ico M (2 * M) := by
  simp only [Finset.mem_Ico]
  have := i.isLt
  omega

/-- Paper: b:sp-II. The original diagonal is precisely the equality event of the two unchanged
interval coordinates. -/
theorem typeIIDiagonal_readout_iff {M : ℕ} (first second : Fin M) :
    (M + first.val, M + second.val) ∈ typeIIDiagonal M ↔ first = second := by
  rw [mem_typeIIDiagonal]
  simp only [typeIIMultiplier_readout_mem, true_and, Nat.add_left_cancel_iff, Fin.ext_iff]

/-- Paper: b:sp-II, b:sp-scalar. Under any original first-multiplier law and the unchanged uniform
second multiplier, the diagonal has exactly probability 1/M. It is not necessary to normalize either
law on successful tests. -/
theorem original_diagonal_probability {M : ℕ} (hM : 0 < M) (outer : FiniteLaw (Fin M)) :
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    (outer.prod (FiniteLaw.uniform (Fin M))).real
      (fun p => if M + p.1.val = M + p.2.val then 1 else 0) = 1 / (M : ℝ) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  rw [FiniteLaw.prod_real]
  have hinner (i : Fin M) :
      (FiniteLaw.uniform (Fin M)).real (fun j => if M + i.val = M + j.val then 1 else 0) =
        1 / (M : ℝ) := by
    rw [FiniteLaw.uniform_real]
    simp only [Nat.add_left_cancel_iff, ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Fintype.card_fin, mul_one, one_div]
  simp_rw [hinner]
  exact outer.real_const _

/-- Paper: b:sp-II, b:mb-scalechecks. The actual diagonal event has the claimed power density under
the same original multiplier laws as all other lower-test failures. -/
theorem original_diagonal_probability_le_power {M : ℕ} (hM : 0 < M)
    (outer : FiniteLaw (Fin M)) {N exponent : ℝ} (hN : 0 < N)
    (hscale : N ^ exponent ≤ (M : ℝ)) :
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    (outer.prod (FiniteLaw.uniform (Fin M))).real
      (fun p => if M + p.1.val = M + p.2.val then 1 else 0) ≤ N ^ (-exponent) := by
  rw [original_diagonal_probability hM outer]
  have hh := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN _) hscale
  simpa only [one_div, Real.rpow_neg hN.le] using hh

/-- Paper: b:sp-II. Adjoining the diagonal to an original lower-test failure event preserves the
same product law and adds only its exact original probability. -/
theorem original_diagonal_event_union {M : ℕ} (hM : 0 < M) (outer : FiniteLaw (Fin M))
    (bad : Fin M × Fin M → Prop) {error : ℝ}
    (hbad : letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
      (outer.prod (FiniteLaw.uniform (Fin M))).real (fun p => if bad p then 1 else 0) ≤ error) :
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    (outer.prod (FiniteLaw.uniform (Fin M))).real
      (fun p => if M + p.1.val = M + p.2.val ∨ bad p then 1 else 0) ≤ 1 / (M : ℝ) + error := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let law := outer.prod (FiniteLaw.uniform (Fin M))
  have hpoint (p : Fin M × Fin M) :
      (if M + p.1.val = M + p.2.val ∨ bad p then (1 : ℝ) else 0) ≤
        (if M + p.1.val = M + p.2.val then (1 : ℝ) else 0) + (if bad p then 1 else 0) := by
    split_ifs <;> simp_all <;> norm_num
  apply (law.real_mono hpoint).trans
  rw [FiniteLaw.real_add, original_diagonal_probability hM outer]
  exact add_le_add le_rfl hbad

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. For the actual original off-diagonal pairs,
equality of real polynomial multipliers is exactly equality of the two group indices. -/
theorem twoGroupMultiplier_off_diagonal_eq_iff {M first second : ℕ}
    (hfirst : first ∈ Finset.Ico M (2 * M))
    (hnot : (first, second) ∉ typeIIDiagonal M) (i j : Fin 2) :
    (twoGroupMultiplier first second i : ℝ) = (twoGroupMultiplier first second j : ℝ) ↔ i = j :=
  twoGroupMultiplier_real_eq_iff ((not_mem_typeIIDiagonal_iff hfirst).mp hnot) i j

/-- Paper: b:sp-scalar, b:mb-scalechecks. The literal original length condition absorbs the
diagonal into the same power used by the actual lower-test scalar family. -/
theorem original_diagonal_probability_le_scalar_power {M degree : ℕ} (hM : 0 < M)
    (outer : FiniteLaw (Fin M)) (hdegree : 2 ≤ degree) (baseCount : ℕ)
    {N lambda separation : ℝ} (hN : 1 ≤ N) (hlambda : 0 < lambda)
    (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hscale : N ^ (5000 * modulusConstant baseCount degree) ≤ (M : ℝ)) :
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    (outer.prod (FiniteLaw.uniform (Fin M))).real
      (fun p => if M + p.1.val = M + p.2.val then 1 else 0) ≤
        N ^ (-(30 * testOmega degree lambda separation)) := by
  have h := original_diagonal_probability_le_power hM outer (zero_lt_one.trans_le hN) hscale
  apply h.trans
  apply Real.rpow_le_rpow_of_exponent_le hN
  have homega := (testOmega_bounds hdegree hlambda hlambda1 hsep).2.2.2.2
  have hC := modulusConstant_lower baseCount hdegree
  have hC1 := degreeConstant_ge_one hdegree
  linarith

/-- Paper: b:sp-II, b:sp-scalar. The original diagonal and the original scalar bad event combine
under the very same multiplier law with only one added power-density constant. -/
theorem original_diagonal_scalar_union {M degree : ℕ} (hM : 0 < M)
    (outer : FiniteLaw (Fin M)) (hdegree : 2 ≤ degree) (baseCount : ℕ)
    {N lambda separation constant : ℝ} (hN : 1 ≤ N) (hlambda : 0 < lambda)
    (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hscale : N ^ (5000 * modulusConstant baseCount degree) ≤ (M : ℝ))
    (bad : Fin M × Fin M → Prop)
    (hbad : letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
      (outer.prod (FiniteLaw.uniform (Fin M))).real (fun p => if bad p then 1 else 0) ≤
        constant * N ^ (-(30 * testOmega degree lambda separation))) :
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    (outer.prod (FiniteLaw.uniform (Fin M))).real
      (fun p => if M + p.1.val = M + p.2.val ∨ bad p then 1 else 0) ≤
        (constant + 1) * N ^ (-(30 * testOmega degree lambda separation)) := by
  have h := original_diagonal_event_union hM outer bad hbad
  have hdiag := original_diagonal_probability_le_scalar_power hM outer hdegree baseCount
    hN hlambda hlambda1 hsep hscale
  rw [original_diagonal_probability hM outer] at hdiag
  nlinarith

end GelfondSarnak.Transfer
