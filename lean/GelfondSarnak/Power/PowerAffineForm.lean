import GelfondSarnak.Targets.Local
import GelfondSarnak.Power.OriginalRowCoordinates
import GelfondSarnak.Power.PolynomialModels
import GelfondSarnak.Geometry.GridScales
import GelfondSarnak.Parameters.ActualGridBands

/-! # Local affine congruence form and small Taylor residuals for powers

Paper (`b:sp-lowform`): both Type I (`powerTypeIPolynomial`) and Type II
(`powerTypeIIPolynomial`) models satisfy `Targets.LocalAffineForm` on
`|z| ≤ 2 * N^2`, `|t| ≤ 3 * localInnerLength`, with residual polynomial of degree
at most `shape.degree` and supremum at most `(localRadix fixed epsilon N ^ 10)⁻¹`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

open Targets Polynomial Filter Set Classical Parameters TestGeometry
open scoped BigOperators

private theorem eval_sum_polynomial {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem add_pow_sub_base (a b : ℝ) (j : ℕ) :
    (a + b) ^ j - a ^ j =
      ∑ k ∈ Finset.Icc 1 j, (Nat.choose j k : ℝ) * a ^ (j - k) * b ^ k := by
  rw [add_comm a b, add_pow]
  have hrange : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem mul_pow_add_pow_mul_nat_choose_sum_le (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (j : ℕ) :
    ∑ k ∈ Finset.Icc 1 j, (Nat.choose j k : ℝ) * A ^ (j - k) * B ^ k ≤ (A + B) ^ j := by
  have hSub : Finset.Icc 1 j ⊆ Finset.range (j + 1) := by
    intro k hk
    have := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  calc ∑ k ∈ Finset.Icc 1 j, (Nat.choose j k : ℝ) * A ^ (j - k) * B ^ k
      ≤ ∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℝ) * A ^ (j - k) * B ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun k _ _ => by positivity)
    _ = ∑ k ∈ Finset.range (j + 1), B ^ k * A ^ (j - k) * (Nat.choose j k : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = (A + B) ^ j := by rw [add_comm A B, add_pow]

private theorem shifted_div_mul_pow_eq_int {position multiplier s a : ℕ}
    (zInt : ℤ) (hm : 1 ≤ multiplier) (ha : a ≤ s) :
    ((zInt : ℝ) + (position : ℝ) / (multiplier : ℝ)) ^ a * ((multiplier ^ s : ℕ) : ℝ) =
      ((((multiplier : ℤ) * zInt + (position : ℤ)) ^ a * (multiplier : ℤ) ^ (s - a) : ℤ) : ℝ) := by
  have hm0 : (multiplier : ℝ) ≠ 0 := by exact_mod_cast (by omega : multiplier ≠ 0)
  have hpow : ((multiplier ^ s : ℕ) : ℝ) = (multiplier : ℝ) ^ a * (multiplier : ℝ) ^ (s - a) := by
    rw [Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' ha]
  rw [hpow, ← mul_assoc, ← mul_pow]
  have hlin : ((zInt : ℝ) + (position : ℝ) / (multiplier : ℝ)) * (multiplier : ℝ) =
      (multiplier : ℝ) * (zInt : ℝ) + (position : ℝ) := by
    field_simp [hm0]
  rw [hlin]
  push_cast
  ring

private theorem typeI_coeff_eq_rowCoeff (c scale center multiplier : ℝ) (s j : ℕ)
    (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    scale * multiplier ^ c * powerBinomial c j * center ^ (c - (j : ℝ)) =
      originalPowerRowCoefficient (fun _ : Fin 1 => s) c scale (fun _ => multiplier) center
        ((0 : Fin 1), ⟨⟨0, Nat.zero_lt_one⟩, ⟨j - 1, show j - 1 < s by omega⟩⟩) := by
  simp only [originalPowerRowCoefficient, originalPowerTaylorRow,
    originalPowerRowH, originalPowerRowJ, Nat.cast_zero, sub_zero,
    powerBinomial, fallingCoefficient, Polynomial.eval_zero, descPochhammer_zero,
    Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    div_eq_mul_inv, inv_one]
  have hjEq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  rw [hjEq]
  ring

private theorem typeII_coeff_eq_rowCoeff {Group : Type*} (c scale center : ℝ)
    (cutoff : ℕ) (order : ℕ → ℕ) (multiplier : Group → ℝ) (group : Group)
    (h : Fin (cutoff + 1)) (j : ℕ) (hj1 : 1 ≤ j) (hjs : j ≤ order h.val) :
    scale * powerBinomial c h.val * (multiplier group) ^ (c - (h.val : ℝ)) *
        powerBinomial (c - (h.val : ℝ)) j * center ^ ((c - (h.val : ℝ)) - (j : ℝ)) =
      originalPowerRowCoefficient (fun h' : Fin (cutoff + 1) => order h'.val) c scale multiplier
        center (group, ⟨h, ⟨j - 1, show j - 1 < order h.val by omega⟩⟩) := by
  simp only [originalPowerRowCoefficient, originalPowerTaylorRow, originalPowerRowGroup,
    originalPowerRowH, originalPowerRowJ, div_one]
  have hjEq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  rw [hjEq]
  ring

/-- Paper: `b:sp-lowform`. Pointwise Type-I affine congruence and small Taylor residual
for `powerTypeIPolynomial` from the support of `originalPowerRowWeight` at modulus
`(multiplier ^ s) * commonModulus`. -/
theorem powerTypeI_local_affine_single {c scale N center omega : ℝ}
    {s commonModulus multiplier step position : ℕ}
    (hs : 1 ≤ s) (hN : 0 < N) (hM : 1 ≤ commonModulus) (hm : 1 ≤ multiplier)
    (hSupport : originalPowerRowWeight (Group := Fin 1) (fun _ : Fin 1 => s) c scale N
      (((multiplier ^ s * commonModulus : ℕ) : ℝ)) (fun _ => (multiplier : ℝ))
      center (fun _ => omega) (step : ℤ) ≠ 0)
    (z : ℤ) :
    ∃ remainder : ℝ[X],
      remainder.natDegree ≤ s ∧
      (∀ t : ℤ, ∃ multiple : ℤ,
        (powerTypeIPolynomial c scale s center (multiplier : ℝ) (position : ℝ)).eval
            ((z : ℝ) + (step : ℝ) * (t : ℝ)) =
          (powerTypeIPolynomial c scale s center (multiplier : ℝ) (position : ℝ)).eval (z : ℝ) +
            omega * (t : ℝ) + remainder.eval (t : ℝ) +
            (multiple : ℝ) * (commonModulus : ℝ)) ∧
      (∀ u : ℝ,
        |remainder.eval u| ≤ ∑ j ∈ Finset.Icc 1 s,
          N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + (position : ℝ) + |u|) ^ j) := by
  let orderFin : Fin 1 → ℕ := fun _ => s
  let modReal : ℝ := ((multiplier ^ s * commonModulus : ℕ) : ℝ)
  have hmodPos : 0 < modReal := by
    dsimp only [modReal]
    have h1 : 0 < multiplier ^ s * commonModulus :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    exact Nat.cast_pos.mpr h1
  have hPair : ∀ (j : ℕ) (hj : j ∈ Finset.Icc 1 s) (k : ℕ) (hk : k ∈ Finset.Icc 1 j),
      ∃ qInt : ℤ,
        |originalPowerRowCoefficient orderFin c scale (fun _ => (multiplier : ℝ)) center
              ((0 : Fin 1), ⟨⟨0, Nat.zero_lt_one⟩, ⟨j - 1, by
                dsimp only [orderFin]
                have := Finset.mem_Icc.mp hj
                omega⟩⟩) *
            ((step : ℤ) : ℝ) ^ k -
          (if j = 1 ∧ k = 1 then omega else 0) - modReal * (qInt : ℝ)| ≤
          N ^ (-((10 * j : ℕ) : ℝ)) := by
    intro j hj k hk
    have hjB := Finset.mem_Icc.mp hj
    have hkB := Finset.mem_Icc.mp hk
    let row : OriginalPowerRowLabel (Fin 1) orderFin :=
      ((0 : Fin 1), ⟨⟨0, Nat.zero_lt_one⟩, ⟨j - 1, by dsimp only [orderFin]; omega⟩⟩)
    let coord : OriginalPowerRowCoordinate (Fin 1) orderFin :=
      ⟨row, ⟨k - 1, by
        change k - 1 < (j - 1) + 1
        omega⟩⟩
    have hSupp := originalPowerRowWeight_support orderFin c scale hN hmodPos
      (fun _ => (multiplier : ℝ)) center (fun _ => omega) (step : ℤ) hSupport coord
    have hH : originalPowerRowH coord.1 = 0 := rfl
    have hJ : originalPowerRowJ coord.1 = j := by
      change (j - 1) + 1 = j
      omega
    have hK : originalPowerCoordinateK coord = k := by
      change (k - 1) + 1 = k
      omega
    have hIte : (if originalPowerRowH coord.1 = 0 ∧ originalPowerRowJ coord.1 = 1 ∧
        originalPowerCoordinateK coord = 1 then
        (fun _ : Fin 1 => omega) (originalPowerRowGroup coord.1) else 0) =
        (if j = 1 ∧ k = 1 then omega else 0) := by
      simp [hH, hJ, hK]
    rw [hIte, hJ, hK] at hSupp
    exact hSupp
  choose qFun hqFun using hPair
  let errFun (j : ℕ) (hj : j ∈ Finset.Icc 1 s) (k : ℕ) (hk : k ∈ Finset.Icc 1 j) : ℝ :=
    originalPowerRowCoefficient orderFin c scale (fun _ => (multiplier : ℝ)) center
      ((0 : Fin 1), ⟨⟨0, Nat.zero_lt_one⟩, ⟨j - 1, by
        dsimp only [orderFin]
        have := Finset.mem_Icc.mp hj
        omega⟩⟩) *
      ((step : ℤ) : ℝ) ^ k -
    (if j = 1 ∧ k = 1 then omega else 0) - modReal * (qFun j hj k hk : ℝ)
  let basePt : ℝ := (z : ℝ) + (position : ℝ) / (multiplier : ℝ)
  let remainder : ℝ[X] :=
    ∑ j ∈ (Finset.Icc 1 s).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
      Polynomial.C ((Nat.choose j.1 k.1 : ℝ) * basePt ^ (j.1 - k.1) *
        errFun j.1 j.2 k.1 k.2) * Polynomial.X ^ k.1
  refine ⟨remainder, ?_, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    have hkLe : k.1 ≤ s := by
      have hjB := Finset.mem_Icc.mp j.2
      have hkB := Finset.mem_Icc.mp k.2
      omega
    exact (Polynomial.natDegree_C_mul_X_pow_le _ k.1).trans hkLe
  · intro t
    let multiple : ℤ :=
      ∑ j ∈ (Finset.Icc 1 s).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
        ((Nat.choose j.1 k.1 : ℕ) : ℤ) *
          ((((multiplier : ℤ) * z + (position : ℤ)) ^ (j.1 - k.1) *
            (multiplier : ℤ) ^ (s - (j.1 - k.1))) * qFun j.1 j.2 k.1 k.2 * t ^ k.1)
    refine ⟨multiple, ?_⟩
    have hDiff :
        (powerTypeIPolynomial c scale s center (multiplier : ℝ) (position : ℝ)).eval
            ((z : ℝ) + (step : ℝ) * (t : ℝ)) -
          (powerTypeIPolynomial c scale s center (multiplier : ℝ) (position : ℝ)).eval (z : ℝ) =
          ∑ j ∈ (Finset.Icc 1 s).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
            (Nat.choose j.1 k.1 : ℝ) * basePt ^ (j.1 - k.1) *
              (originalPowerRowCoefficient orderFin c scale (fun _ => (multiplier : ℝ)) center
                ((0 : Fin 1), ⟨⟨0, Nat.zero_lt_one⟩, ⟨j.1 - 1, by
                  dsimp only [orderFin]
                  have := Finset.mem_Icc.mp j.2
                  omega⟩⟩) * ((step : ℤ) : ℝ) ^ k.1) * (t : ℝ) ^ k.1 := by
      rw [powerTypeIPolynomial_eval, powerTypeIPolynomial_eval]
      unfold powerTaylor
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hrange : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp only [pow_zero, mul_one, sub_self, zero_add]
      rw [← Finset.sum_attach (Finset.Icc 1 s)]
      apply Finset.sum_congr rfl
      intro j _
      have hjB := Finset.mem_Icc.mp j.2
      have hBaseAdd : ((z : ℝ) + (step : ℝ) * (t : ℝ)) + (position : ℝ) / (multiplier : ℝ) =
          basePt + (step : ℝ) * (t : ℝ) := by
        dsimp only [basePt]; ring
      rw [hBaseAdd]
      have hsub := add_pow_sub_base basePt ((step : ℝ) * (t : ℝ)) j.1
      calc scale * (multiplier : ℝ) ^ c * (powerBinomial c j.1 * center ^ (c - (j.1 : ℝ)) *
              (basePt + (step : ℝ) * (t : ℝ)) ^ j.1) -
            scale * (multiplier : ℝ) ^ c * (powerBinomial c j.1 * center ^ (c - (j.1 : ℝ)) * basePt ^ j.1)
          = (scale * (multiplier : ℝ) ^ c * powerBinomial c j.1 * center ^ (c - (j.1 : ℝ))) *
              ((basePt + (step : ℝ) * (t : ℝ)) ^ j.1 - basePt ^ j.1) := by ring
        _ = originalPowerRowCoefficient orderFin c scale (fun _ => (multiplier : ℝ)) center
              ((0 : Fin 1), ⟨⟨0, Nat.zero_lt_one⟩, ⟨j.1 - 1, by dsimp only [orderFin]; omega⟩⟩) *
              ∑ k ∈ Finset.Icc 1 j.1, (Nat.choose j.1 k : ℝ) * basePt ^ (j.1 - k) *
                ((step : ℝ) * (t : ℝ)) ^ k := by
            rw [typeI_coeff_eq_rowCoeff c scale center (multiplier : ℝ) s j.1 hjB.1 hjB.2, hsub]
        _ = ∑ k ∈ (Finset.Icc 1 j.1).attach,
              (Nat.choose j.1 k.1 : ℝ) * basePt ^ (j.1 - k.1) *
                (originalPowerRowCoefficient orderFin c scale (fun _ => (multiplier : ℝ)) center
                  ((0 : Fin 1), ⟨⟨0, Nat.zero_lt_one⟩, ⟨j.1 - 1, by dsimp only [orderFin]; omega⟩⟩) * ((step : ℤ) : ℝ) ^ k.1) *
                (t : ℝ) ^ k.1 := by
            rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 j.1)]
            apply Finset.sum_congr rfl
            intro k _
            rw [mul_pow]
            simp only [Int.cast_natCast]
            ring
    have hOmegaTerm :
        ∑ j ∈ (Finset.Icc 1 s).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
          (Nat.choose j.1 k.1 : ℝ) * basePt ^ (j.1 - k.1) *
            (if j.1 = 1 ∧ k.1 = 1 then omega else 0) * (t : ℝ) ^ k.1 =
          omega * (t : ℝ) := by
      have h1mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, hs⟩
      rw [Finset.sum_eq_single ⟨1, h1mem⟩]
      · have hkmem : 1 ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
        rw [Finset.sum_eq_single ⟨1, hkmem⟩]
        · simp
        · intro k _ hkne
          have hk1 : k.1 ≠ 1 := fun h => hkne (Subtype.ext h)
          simp [hk1]
        · intro h
          exact False.elim (h (Finset.mem_attach _ ⟨1, hkmem⟩))
      · intro j _ hjne
        have hj1 : j.1 ≠ 1 := fun h => hjne (Subtype.ext h)
        simp [hj1]
      · intro h
        exact False.elim (h (Finset.mem_attach _ ⟨1, h1mem⟩))
    have hRemEval :
        remainder.eval (t : ℝ) =
          ∑ j ∈ (Finset.Icc 1 s).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
            (Nat.choose j.1 k.1 : ℝ) * basePt ^ (j.1 - k.1) * errFun j.1 j.2 k.1 k.2 * (t : ℝ) ^ k.1 := by
      dsimp only [remainder]
      rw [eval_sum_polynomial]
      apply Finset.sum_congr rfl
      intro j _
      rw [eval_sum_polynomial]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hMultEq :
        (multiple : ℝ) * (commonModulus : ℝ) =
          ∑ j ∈ (Finset.Icc 1 s).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
            (Nat.choose j.1 k.1 : ℝ) * basePt ^ (j.1 - k.1) *
              (modReal * (qFun j.1 j.2 k.1 k.2 : ℝ)) * (t : ℝ) ^ k.1 := by
      dsimp only [multiple]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      have hjB := Finset.mem_Icc.mp j.2
      have hkB := Finset.mem_Icc.mp k.2
      have hDiv := shifted_div_mul_pow_eq_int (position := position) (multiplier := multiplier)
        (s := s) (a := j.1 - k.1) z hm (by omega)
      have hBaseCast :
          ((multiplier : ℝ) * (z : ℝ) + (position : ℝ)) ^ (j.1 - k.1) *
            (multiplier : ℝ) ^ (s - (j.1 - k.1)) =
            basePt ^ (j.1 - k.1) * (multiplier : ℝ) ^ s := by
        have hDiv' := hDiv.symm
        push_cast at hDiv'
        exact hDiv'
      calc (Nat.choose j.1 k.1 : ℝ) *
              (((multiplier : ℝ) * (z : ℝ) + (position : ℝ)) ^ (j.1 - k.1) *
                (multiplier : ℝ) ^ (s - (j.1 - k.1)) *
                (qFun j.1 j.2 k.1 k.2 : ℝ) * (t : ℝ) ^ k.1) * (commonModulus : ℝ)
          = (Nat.choose j.1 k.1 : ℝ) *
              (((multiplier : ℝ) * (z : ℝ) + (position : ℝ)) ^ (j.1 - k.1) *
                (multiplier : ℝ) ^ (s - (j.1 - k.1))) *
              (qFun j.1 j.2 k.1 k.2 : ℝ) * (t : ℝ) ^ k.1 * (commonModulus : ℝ) := by ring
        _ = (Nat.choose j.1 k.1 : ℝ) * (basePt ^ (j.1 - k.1) * (multiplier : ℝ) ^ s) *
              (qFun j.1 j.2 k.1 k.2 : ℝ) * (t : ℝ) ^ k.1 * (commonModulus : ℝ) := by
            rw [hBaseCast]
        _ = _ := by dsimp only [modReal]; push_cast; ring
    have hAll :
        (powerTypeIPolynomial c scale s center (multiplier : ℝ) (position : ℝ)).eval
            ((z : ℝ) + (step : ℝ) * (t : ℝ)) -
          (powerTypeIPolynomial c scale s center (multiplier : ℝ) (position : ℝ)).eval (z : ℝ) =
          omega * (t : ℝ) + remainder.eval (t : ℝ) + (multiple : ℝ) * (commonModulus : ℝ) := by
      rw [hDiff, ← hOmegaTerm, hRemEval, hMultEq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [errFun]
      ring
    linarith
  · intro u
    let term (j : {x // x ∈ Finset.Icc 1 s}) (k : {y // y ∈ Finset.Icc 1 j.1}) : ℝ :=
      (Nat.choose j.1 k.1 : ℝ) * basePt ^ (j.1 - k.1) * errFun j.1 j.2 k.1 k.2 * u ^ k.1
    have hRemEvalU :
        remainder.eval u =
          ∑ j ∈ (Finset.Icc 1 s).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach, term j k := by
      dsimp only [remainder]
      rw [eval_sum_polynomial]
      apply Finset.sum_congr rfl
      intro j _
      rw [eval_sum_polynomial]
      apply Finset.sum_congr rfl
      intro k _
      simp only [term, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hBaseAbs : |basePt| ≤ |(z : ℝ)| + (position : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (multiplier : ℝ) := by exact_mod_cast hm
      have hDivPos : 0 ≤ (position : ℝ) / (multiplier : ℝ) := by positivity
      have hDivLe : (position : ℝ) / (multiplier : ℝ) ≤ (position : ℝ) :=
        div_le_self (Nat.cast_nonneg _) hm1
      calc |basePt| ≤ |(z : ℝ)| + |(position : ℝ) / (multiplier : ℝ)| := abs_add_le _ _
        _ = |(z : ℝ)| + (position : ℝ) / (multiplier : ℝ) := by rw [abs_of_nonneg hDivPos]
        _ ≤ |(z : ℝ)| + (position : ℝ) := by linarith
    rw [hRemEvalU]
    have hStep1 :
        |∑ j ∈ (Finset.Icc 1 s).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach, term j k| ≤
          ∑ j ∈ (Finset.Icc 1 s).attach, |∑ k ∈ (Finset.Icc 1 j.1).attach, term j k| :=
      Finset.abs_sum_le_sum_abs _ _
    have hStep2 :
        ∑ j ∈ (Finset.Icc 1 s).attach, |∑ k ∈ (Finset.Icc 1 j.1).attach, term j k| ≤
          ∑ j ∈ (Finset.Icc 1 s).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach, |term j k| :=
      Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    refine (hStep1.trans hStep2).trans ?_
    rw [← Finset.sum_attach (Finset.Icc 1 s)
      (fun j => N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + (position : ℝ) + |u|) ^ j)]
    apply Finset.sum_le_sum
    intro j _
    calc ∑ k ∈ (Finset.Icc 1 j.1).attach, |term j k|
        = ∑ k ∈ (Finset.Icc 1 j.1).attach,
            (Nat.choose j.1 k.1 : ℝ) * |basePt| ^ (j.1 - k.1) * |errFun j.1 j.2 k.1 k.2| *
              |u| ^ k.1 := by
            apply Finset.sum_congr rfl
            intro k _
            have hc : (0 : ℝ) ≤ (Nat.choose j.1 k.1 : ℝ) := Nat.cast_nonneg _
            simp only [term, abs_mul, abs_pow, abs_of_nonneg hc]
      _ ≤ ∑ k ∈ (Finset.Icc 1 j.1).attach,
            N ^ (-((10 * j.1 : ℕ) : ℝ)) *
              ((Nat.choose j.1 k.1 : ℝ) * (|(z : ℝ)| + (position : ℝ)) ^ (j.1 - k.1) * |u| ^ k.1) := by
            apply Finset.sum_le_sum
            intro k _
            have herr : |errFun j.1 j.2 k.1 k.2| ≤ N ^ (-((10 * j.1 : ℕ) : ℝ)) :=
              hqFun j.1 j.2 k.1 k.2
            have hBasePow : |basePt| ^ (j.1 - k.1) ≤ (|(z : ℝ)| + (position : ℝ)) ^ (j.1 - k.1) :=
              pow_le_pow_left₀ (abs_nonneg _) hBaseAbs _
            calc (Nat.choose j.1 k.1 : ℝ) * |basePt| ^ (j.1 - k.1) * |errFun j.1 j.2 k.1 k.2| * |u| ^ k.1
                ≤ (Nat.choose j.1 k.1 : ℝ) * (|(z : ℝ)| + (position : ℝ)) ^ (j.1 - k.1) *
                    N ^ (-((10 * j.1 : ℕ) : ℝ)) * |u| ^ k.1 := by gcongr
              _ = _ := by ring
      _ = N ^ (-((10 * j.1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Icc 1 j.1,
              (Nat.choose j.1 k : ℝ) * (|(z : ℝ)| + (position : ℝ)) ^ (j.1 - k) * |u| ^ k := by
            rw [← Finset.mul_sum, Finset.sum_attach (Finset.Icc 1 j.1)
              (fun k => (Nat.choose j.1 k : ℝ) * (|(z : ℝ)| + (position : ℝ)) ^ (j.1 - k) * |u| ^ k)]
      _ ≤ N ^ (-((10 * j.1 : ℕ) : ℝ)) * (|(z : ℝ)| + (position : ℝ) + |u|) ^ j.1 := by
            exact mul_le_mul_of_nonneg_left
              (mul_pow_add_pow_mul_nat_choose_sum_le (|(z : ℝ)| + (position : ℝ)) |u|
                (by positivity) (abs_nonneg _) j.1)
              (Real.rpow_nonneg hN.le _)

/-- Paper: `b:sp-lowform`. Pointwise Type-II affine congruence and small Taylor residual
for `powerTypeIIPolynomial` from the support of `originalPowerRowWeight` at `grid.commonModulus`. -/
theorem powerTypeII_local_affine_single {Group : Type*} [Fintype Group]
    {c scale N : ℝ} {cutoff s commonModulus step position : ℕ}
    (order : ℕ → ℕ) (hs : 1 ≤ s) (horder0 : order 0 = s)
    (horderLe : ∀ h ≤ cutoff, order h ≤ s)
    (hN : 0 < N) (hM : 1 ≤ commonModulus)
    (multiplier : Group → ℝ) (center : ℝ) (omega : Group → ℝ)
    (hSupport : originalPowerRowWeight (Group := Group) (fun h : Fin (cutoff + 1) => order h.val) c scale N
      (commonModulus : ℝ) multiplier center omega (step : ℤ) ≠ 0)
    (group : Group) (z : ℤ) :
    ∃ remainder : ℝ[X],
      remainder.natDegree ≤ s ∧
      (∀ t : ℤ, ∃ multiple : ℤ,
        (powerTypeIIPolynomial c scale cutoff order center (multiplier group) (position : ℝ)).eval
            ((z : ℝ) + (step : ℝ) * (t : ℝ)) =
          (powerTypeIIPolynomial c scale cutoff order center (multiplier group) (position : ℝ)).eval
              (z : ℝ) +
            omega group * (t : ℝ) + remainder.eval (t : ℝ) +
            (multiple : ℝ) * (commonModulus : ℝ)) ∧
      (∀ u : ℝ,
        |remainder.eval u| ≤ ∑ h : Fin (cutoff + 1), (position : ℝ) ^ h.val *
          ∑ j ∈ Finset.Icc 1 (order h.val),
            N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j) := by
  let orderFin : Fin (cutoff + 1) → ℕ := fun h => order h.val
  let modReal : ℝ := (commonModulus : ℝ)
  have hmodPos : 0 < modReal := by
    dsimp only [modReal]
    exact Nat.cast_pos.mpr hM
  have hPair : ∀ (h : Fin (cutoff + 1)) (j : ℕ) (hj : j ∈ Finset.Icc 1 (orderFin h))
      (k : ℕ) (hk : k ∈ Finset.Icc 1 j),
      ∃ qInt : ℤ,
        |originalPowerRowCoefficient orderFin c scale multiplier center
              (group, ⟨h, ⟨j - 1, by
                have hjB := Finset.mem_Icc.mp hj
                omega⟩⟩) *
            ((step : ℤ) : ℝ) ^ k -
          (if h.val = 0 ∧ j = 1 ∧ k = 1 then omega group else 0) - modReal * (qInt : ℝ)| ≤
          N ^ (-((10 * j : ℕ) : ℝ)) := by
    intro h j hj k hk
    have hjB := Finset.mem_Icc.mp hj
    have hkB := Finset.mem_Icc.mp hk
    let row : OriginalPowerRowLabel Group orderFin := (group, ⟨h, ⟨j - 1, by omega⟩⟩)
    let coord : OriginalPowerRowCoordinate Group orderFin :=
      ⟨row, ⟨k - 1, by
        change k - 1 < (j - 1) + 1
        omega⟩⟩
    have hSupp := originalPowerRowWeight_support orderFin c scale hN hmodPos
      multiplier center omega (step : ℤ) hSupport coord
    have hGrp : originalPowerRowGroup coord.1 = group := rfl
    have hH : originalPowerRowH coord.1 = h.val := rfl
    have hJ : originalPowerRowJ coord.1 = j := by
      change (j - 1) + 1 = j
      omega
    have hK : originalPowerCoordinateK coord = k := by
      change (k - 1) + 1 = k
      omega
    have hIte : (if originalPowerRowH coord.1 = 0 ∧ originalPowerRowJ coord.1 = 1 ∧
        originalPowerCoordinateK coord = 1 then
        omega (originalPowerRowGroup coord.1) else 0) =
        (if h.val = 0 ∧ j = 1 ∧ k = 1 then omega group else 0) := by
      simp [hGrp, hH, hJ, hK]
    rw [hIte, hJ, hK] at hSupp
    exact hSupp
  choose qFun hqFun using hPair
  let errFun (h : Fin (cutoff + 1)) (j : ℕ) (hj : j ∈ Finset.Icc 1 (orderFin h))
      (k : ℕ) (hk : k ∈ Finset.Icc 1 j) : ℝ :=
    originalPowerRowCoefficient orderFin c scale multiplier center
      (group, ⟨h, ⟨j - 1, by
        have := Finset.mem_Icc.mp hj; omega⟩⟩) *
      ((step : ℤ) : ℝ) ^ k -
    (if h.val = 0 ∧ j = 1 ∧ k = 1 then omega group else 0) - modReal * (qFun h j hj k hk : ℝ)
  let remainder : ℝ[X] :=
    ∑ h : Fin (cutoff + 1), Polynomial.C ((position : ℝ) ^ h.val) *
      ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
        Polynomial.C ((Nat.choose j.1 k.1 : ℝ) * (z : ℝ) ^ (j.1 - k.1) *
          errFun h j.1 j.2 k.1 k.2) * Polynomial.X ^ k.1
  refine ⟨remainder, ?_, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro h _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    have hkLe : k.1 ≤ s := by
      have hjB := Finset.mem_Icc.mp j.2
      have hkB := Finset.mem_Icc.mp k.2
      have ho := horderLe h.val (Nat.lt_succ_iff.mp h.isLt)
      dsimp only [orderFin] at hjB
      omega
    exact (Polynomial.natDegree_C_mul_X_pow_le _ k.1).trans hkLe
  · intro t
    let multiple : ℤ :=
      ∑ h : Fin (cutoff + 1), (position : ℤ) ^ h.val *
        ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
          ((Nat.choose j.1 k.1 : ℕ) : ℤ) * z ^ (j.1 - k.1) * qFun h j.1 j.2 k.1 k.2 * t ^ k.1
    refine ⟨multiple, ?_⟩
    have hDiff :
        (powerTypeIIPolynomial c scale cutoff order center (multiplier group) (position : ℝ)).eval
            ((z : ℝ) + (step : ℝ) * (t : ℝ)) -
          (powerTypeIIPolynomial c scale cutoff order center (multiplier group) (position : ℝ)).eval
              (z : ℝ) =
          ∑ h : Fin (cutoff + 1), (position : ℝ) ^ h.val *
            ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
              (Nat.choose j.1 k.1 : ℝ) * (z : ℝ) ^ (j.1 - k.1) *
                (originalPowerRowCoefficient orderFin c scale multiplier center
                  (group, ⟨h, ⟨j.1 - 1, by
                    have := Finset.mem_Icc.mp j.2; omega⟩⟩) * ((step : ℤ) : ℝ) ^ k.1) *
                (t : ℝ) ^ k.1 := by
      rw [powerTypeIIPolynomial_eval, powerTypeIIPolynomial_eval, ← Finset.sum_sub_distrib,
        ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro h _
      unfold powerTaylor
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hrange : Finset.range (orderFin h + 1) = insert 0 (Finset.Icc 1 (orderFin h)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      change ∑ x ∈ Finset.range (orderFin h + 1), _ = _
      rw [hrange, Finset.sum_insert (by simp)]
      simp only [pow_zero, mul_one, sub_self, zero_add]
      rw [← Finset.sum_attach (Finset.Icc 1 (orderFin h))]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hjB := Finset.mem_Icc.mp j.2
      have hsub := add_pow_sub_base (z : ℝ) ((step : ℝ) * (t : ℝ)) j.1
      calc (position : ℝ) ^ h.val * scale * powerBinomial c h.val *
              (multiplier group) ^ (c - (h.val : ℝ)) *
              (powerBinomial (c - (h.val : ℝ)) j.1 * center ^ (c - (h.val : ℝ) - (j.1 : ℝ)) *
                ((z : ℝ) + (step : ℝ) * (t : ℝ)) ^ j.1) -
            (position : ℝ) ^ h.val * scale * powerBinomial c h.val *
              (multiplier group) ^ (c - (h.val : ℝ)) *
              (powerBinomial (c - (h.val : ℝ)) j.1 * center ^ (c - (h.val : ℝ) - (j.1 : ℝ)) *
                (z : ℝ) ^ j.1)
          = (position : ℝ) ^ h.val *
              ((scale * powerBinomial c h.val * (multiplier group) ^ (c - (h.val : ℝ)) *
                  powerBinomial (c - (h.val : ℝ)) j.1 *
                  center ^ ((c - (h.val : ℝ)) - (j.1 : ℝ))) *
                (((z : ℝ) + (step : ℝ) * (t : ℝ)) ^ j.1 - (z : ℝ) ^ j.1)) := by ring
        _ = (position : ℝ) ^ h.val *
              (originalPowerRowCoefficient orderFin c scale multiplier center
                  (group, ⟨h, ⟨j.1 - 1, by omega⟩⟩) *
                ∑ k ∈ Finset.Icc 1 j.1, (Nat.choose j.1 k : ℝ) * (z : ℝ) ^ (j.1 - k) *
                  ((step : ℝ) * (t : ℝ)) ^ k) := by
            rw [typeII_coeff_eq_rowCoeff c scale center cutoff order multiplier group h j.1 hjB.1 hjB.2, hsub]
        _ = (position : ℝ) ^ h.val *
              ∑ k ∈ (Finset.Icc 1 j.1).attach,
                (Nat.choose j.1 k.1 : ℝ) * (z : ℝ) ^ (j.1 - k.1) *
                  (originalPowerRowCoefficient orderFin c scale multiplier center
                    (group, ⟨h, ⟨j.1 - 1, by omega⟩⟩) * ((step : ℤ) : ℝ) ^ k.1) *
                  (t : ℝ) ^ k.1 := by
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 j.1)]
            apply Finset.sum_congr rfl
            intro k _
            rw [mul_pow]
            simp only [Int.cast_natCast]
            ring
    have hOmegaTerm :
        ∑ h : Fin (cutoff + 1), (position : ℝ) ^ h.val *
          ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
            (Nat.choose j.1 k.1 : ℝ) * (z : ℝ) ^ (j.1 - k.1) *
              (if h.val = 0 ∧ j.1 = 1 ∧ k.1 = 1 then omega group else 0) * (t : ℝ) ^ k.1 =
          omega group * (t : ℝ) := by
      let h0 : Fin (cutoff + 1) := ⟨0, Nat.zero_lt_succ cutoff⟩
      rw [Finset.sum_eq_single h0]
      · have hj1mem : 1 ∈ Finset.Icc 1 (orderFin h0) :=
          Finset.mem_Icc.mpr ⟨le_rfl, by dsimp only [orderFin, h0]; rw [horder0]; exact hs⟩
        rw [Finset.sum_eq_single ⟨1, hj1mem⟩]
        · have hk1mem : 1 ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
          rw [Finset.sum_eq_single ⟨1, hk1mem⟩]
          · simp [h0]
          · intro k _ hkne
            have hk1 : k.1 ≠ 1 := fun e => hkne (Subtype.ext e)
            simp [hk1]
          · intro hnot
            exact False.elim (hnot (Finset.mem_attach _ ⟨1, hk1mem⟩))
        · intro j _ hjne
          have hj1 : j.1 ≠ 1 := fun e => hjne (Subtype.ext e)
          simp [hj1]
        · intro hnot
          exact False.elim (hnot (Finset.mem_attach _ ⟨1, hj1mem⟩))
      · intro h _ hne
        have hval : h.val ≠ 0 := fun e => hne (Fin.ext e)
        simp [hval]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    have hRemEval :
        remainder.eval (t : ℝ) =
          ∑ h : Fin (cutoff + 1), (position : ℝ) ^ h.val *
            ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
              (Nat.choose j.1 k.1 : ℝ) * (z : ℝ) ^ (j.1 - k.1) *
                errFun h j.1 j.2 k.1 k.2 * (t : ℝ) ^ k.1 := by
      dsimp only [remainder]
      rw [eval_sum_polynomial]
      apply Finset.sum_congr rfl
      intro h _
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_sum_polynomial]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [eval_sum_polynomial]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hMultEq :
        (multiple : ℝ) * (commonModulus : ℝ) =
          ∑ h : Fin (cutoff + 1), (position : ℝ) ^ h.val *
            ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach,
              (Nat.choose j.1 k.1 : ℝ) * (z : ℝ) ^ (j.1 - k.1) *
                (modReal * (qFun h j.1 j.2 k.1 k.2 : ℝ)) * (t : ℝ) ^ k.1 := by
      dsimp only [multiple, modReal]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hAll :
        (powerTypeIIPolynomial c scale cutoff order center (multiplier group) (position : ℝ)).eval
            ((z : ℝ) + (step : ℝ) * (t : ℝ)) -
          (powerTypeIIPolynomial c scale cutoff order center (multiplier group) (position : ℝ)).eval
              (z : ℝ) =
          omega group * (t : ℝ) + remainder.eval (t : ℝ) + (multiple : ℝ) * (commonModulus : ℝ) := by
      rw [hDiff, ← hOmegaTerm, hRemEval, hMultEq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [errFun]
      ring
    linarith
  · intro u
    let term (h : Fin (cutoff + 1)) (j : {x // x ∈ Finset.Icc 1 (orderFin h)})
        (k : {y // y ∈ Finset.Icc 1 j.1}) : ℝ :=
      (Nat.choose j.1 k.1 : ℝ) * (z : ℝ) ^ (j.1 - k.1) * errFun h j.1 j.2 k.1 k.2 * u ^ k.1
    have hRemEvalU :
        remainder.eval u =
          ∑ h : Fin (cutoff + 1), (position : ℝ) ^ h.val *
            ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach, term h j k := by
      dsimp only [remainder]
      rw [eval_sum_polynomial]
      apply Finset.sum_congr rfl
      intro h _
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_sum_polynomial]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [eval_sum_polynomial]
      apply Finset.sum_congr rfl
      intro k _
      simp only [term, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hRemEvalU]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro h _
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
    have hStep1 :
        |∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach, term h j k| ≤
          ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, |∑ k ∈ (Finset.Icc 1 j.1).attach, term h j k| :=
      Finset.abs_sum_le_sum_abs _ _
    have hStep2 :
        ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, |∑ k ∈ (Finset.Icc 1 j.1).attach, term h j k| ≤
          ∑ j ∈ (Finset.Icc 1 (orderFin h)).attach, ∑ k ∈ (Finset.Icc 1 j.1).attach, |term h j k| :=
      Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    refine (hStep1.trans hStep2).trans ?_
    rw [← Finset.sum_attach (Finset.Icc 1 (order h.val))
      (fun j => N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j)]
    apply Finset.sum_le_sum
    intro j _
    calc ∑ k ∈ (Finset.Icc 1 j.1).attach, |term h j k|
        = ∑ k ∈ (Finset.Icc 1 j.1).attach,
            (Nat.choose j.1 k.1 : ℝ) * |(z : ℝ)| ^ (j.1 - k.1) *
              |errFun h j.1 j.2 k.1 k.2| * |u| ^ k.1 := by
            apply Finset.sum_congr rfl
            intro k _
            have hc : (0 : ℝ) ≤ (Nat.choose j.1 k.1 : ℝ) := Nat.cast_nonneg _
            simp only [term, abs_mul, abs_pow, abs_of_nonneg hc]
      _ ≤ ∑ k ∈ (Finset.Icc 1 j.1).attach,
            N ^ (-((10 * j.1 : ℕ) : ℝ)) *
              ((Nat.choose j.1 k.1 : ℝ) * |(z : ℝ)| ^ (j.1 - k.1) * |u| ^ k.1) := by
            apply Finset.sum_le_sum
            intro k _
            have herr := hqFun h j.1 j.2 k.1 k.2
            calc (Nat.choose j.1 k.1 : ℝ) * |(z : ℝ)| ^ (j.1 - k.1) *
                  |errFun h j.1 j.2 k.1 k.2| * |u| ^ k.1
                ≤ (Nat.choose j.1 k.1 : ℝ) * |(z : ℝ)| ^ (j.1 - k.1) *
                    N ^ (-((10 * j.1 : ℕ) : ℝ)) * |u| ^ k.1 := by gcongr
              _ = _ := by ring
      _ = N ^ (-((10 * j.1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Icc 1 j.1,
              (Nat.choose j.1 k : ℝ) * |(z : ℝ)| ^ (j.1 - k) * |u| ^ k := by
            rw [← Finset.mul_sum, Finset.sum_attach (Finset.Icc 1 j.1)
              (fun k => (Nat.choose j.1 k : ℝ) * |(z : ℝ)| ^ (j.1 - k) * |u| ^ k)]
      _ ≤ N ^ (-((10 * j.1 : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j.1 := by
            exact mul_le_mul_of_nonneg_left
              (mul_pow_add_pow_mul_nat_choose_sum_le |(z : ℝ)| |u|
                (abs_nonneg _) (abs_nonneg _) j.1)
              (Real.rpow_nonneg hN.le _)

private theorem eventually_localAffine_tail_envelope {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon : ℝ} (heps : 0 < epsilon) (hepsCap : epsilon ≤ 1 / 1000000)
    (posFactor : ℝ) (hposFactor : 0 ≤ posFactor) :
    ∀ᶠ N : ℝ in atTop,
      1 ≤ N ∧
      (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon ∧
      0 < (localRadix fixed epsilon N : ℝ) ∧
      (∀ (label : LocalLabel shape), (label.2.2.val : ℝ) ≤ N ^ 2) ∧
      3 * (localInnerLength fixed epsilon N : ℝ) ≤ N ^ 2 ∧
      posFactor * ∑ j ∈ Finset.Icc 1 shape.degree,
          N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j ≤
        ((localRadix fixed epsilon N : ℝ) ^ 10)⁻¹ := by
  let posSet : Finset ℕ := Finset.univ.image (fun label : LocalLabel shape => label.2.2.val)
  let maxPos : ℕ := posSet.max'
    ⟨fixed.reference.2.2.val, Finset.mem_image.mpr ⟨fixed.reference, Finset.mem_univ _, rfl⟩⟩
  have hmaxPos : ∀ label : LocalLabel shape, label.2.2.val ≤ maxPos := fun label =>
    Finset.le_max' posSet label.2.2.val
      (Finset.mem_image.mpr ⟨label, Finset.mem_univ _, rfl⟩)
  let cTail : ℝ := posFactor * (shape.degree : ℝ) * (4 : ℝ) ^ shape.degree
  have hEvPos : ∀ᶠ N : ℝ in atTop, (maxPos : ℝ) ≤ N ^ (2 : ℝ) := by
    filter_upwards [eventually_const_mul_rpow_le (maxPos : ℝ) (by norm_num : (0 : ℝ) < 2)] with N hN
    simpa only [Real.rpow_zero, mul_one] using hN
  have hEvInner : ∀ᶠ N : ℝ in atTop, (3 : ℝ) * N ^ (300 * epsilon) ≤ N ^ (2 : ℝ) := by
    apply eventually_const_mul_rpow_le
    linarith
  have hEvTail : ∀ᶠ N : ℝ in atTop, cTail * N ^ (-(8 : ℝ)) ≤ N ^ (-(10 * epsilon)) := by
    apply eventually_const_mul_rpow_le
    linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ), hEvPos, hEvInner, hEvTail] with
    N hN1 hPosB hInnerB hTailB
  have hN0 : 1 ≤ N := hN1.le
  have hNpos : 0 < N := zero_lt_one.trans hN1
  have hRefGe2 : 2 ≤ shape.base fixed.reference.2.fst := shape.base_ge_two _
  have hSel : N ^ epsilon / (shape.base fixed.reference.2.fst : ℝ) ≤ (localRadix fixed epsilon N : ℝ) ∧
      (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
    rw [localRadix_eq_selected]
    exact primeScale_bounds hRefGe2 hN0 heps.le
  have hQposNat : 0 < localRadix fixed epsilon N := by
    unfold localRadix
    exact pow_pos (by have := shape.base_ge_two fixed.reference.2.fst; omega) _
  have hQpos : (0 : ℝ) < (localRadix fixed epsilon N : ℝ) := by exact_mod_cast hQposNat
  have hQ10 : (localRadix fixed epsilon N : ℝ) ^ 10 ≤ N ^ (10 * epsilon) := by
    calc (localRadix fixed epsilon N : ℝ) ^ 10 ≤ (N ^ epsilon) ^ 10 :=
          pow_le_pow_left₀ hQpos.le hSel.2 10
      _ = N ^ (10 * epsilon) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  have hQinv : N ^ (-(10 * epsilon)) ≤ ((localRadix fixed epsilon N : ℝ) ^ 10)⁻¹ := by
    rw [Real.rpow_neg hNpos.le]
    exact inv_anti₀ (pow_pos hQpos 10) hQ10
  have hInner : 3 * (localInnerLength fixed epsilon N : ℝ) ≤ N ^ 2 := by
    have hQ300 : (localInnerLength fixed epsilon N : ℝ) ≤ N ^ (300 * epsilon) := by
      unfold localInnerLength
      push_cast
      calc (localRadix fixed epsilon N : ℝ) ^ 300 ≤ (N ^ epsilon) ^ 300 :=
            pow_le_pow_left₀ hQpos.le hSel.2 300
        _ = N ^ (300 * epsilon) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
    have hN2eq : N ^ (2 : ℝ) = N ^ (2 : ℕ) := by simpa using Real.rpow_natCast N 2
    calc 3 * (localInnerLength fixed epsilon N : ℝ) ≤ 3 * N ^ (300 * epsilon) := by linarith
      _ ≤ N ^ (2 : ℝ) := hInnerB
      _ = N ^ 2 := hN2eq
  have hSumLe : posFactor * ∑ j ∈ Finset.Icc 1 shape.degree,
        N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j ≤
      cTail * N ^ (-(8 : ℝ)) := by
    have hTerm : ∀ j ∈ Finset.Icc 1 shape.degree,
        N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j ≤ (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) := by
      intro j hj
      have hjB := Finset.mem_Icc.mp hj
      have h4 : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ shape.degree := pow_le_pow_right₀ (by norm_num) hjB.2
      have hNpow : N ^ (-((10 * j : ℕ) : ℝ)) * (N ^ 2) ^ j = N ^ (-((8 * j : ℕ) : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast N (2 * j), ← Real.rpow_add hNpos]
        congr 1
        push_cast
        ring
      have h8le : -((8 * j : ℕ) : ℝ) ≤ -(8 : ℝ) := by
        have : 8 ≤ 8 * j := by omega
        have : (8 : ℝ) ≤ ((8 * j : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      calc N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j
          = (4 : ℝ) ^ j * (N ^ (-((10 * j : ℕ) : ℝ)) * (N ^ 2) ^ j) := by rw [mul_pow]; ring
        _ = (4 : ℝ) ^ j * N ^ (-((8 * j : ℕ) : ℝ)) := by rw [hNpow]
        _ ≤ (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) := by
            exact mul_le_mul h4 (Real.rpow_le_rpow_of_exponent_le hN0 h8le)
              (Real.rpow_nonneg hNpos.le _) (by positivity)
    have hCard : ((Finset.Icc 1 shape.degree).card : ℝ) ≤ shape.degree := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : shape.degree + 1 - 1 ≤ shape.degree)
    calc posFactor * ∑ j ∈ Finset.Icc 1 shape.degree,
            N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j
        ≤ posFactor * ∑ _j ∈ Finset.Icc 1 shape.degree,
            (4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hTerm) hposFactor
      _ = posFactor * ((Finset.Icc 1 shape.degree).card : ℝ) *
            ((4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ posFactor * (shape.degree : ℝ) * ((4 : ℝ) ^ shape.degree * N ^ (-(8 : ℝ))) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard hposFactor)
            (by positivity)
      _ = cTail * N ^ (-(8 : ℝ)) := by dsimp only [cTail]; ring
  refine ⟨hN0, hSel.2, hQpos, ?_, hInner, hSumLe.trans (hTailB.trans hQinv)⟩
  intro label
  have h1 : (label.2.2.val : ℝ) ≤ (maxPos : ℝ) := by exact_mod_cast hmaxPos label
  have hN2 : N ^ (2 : ℝ) = N ^ (2 : ℕ) := by simpa using Real.rpow_natCast N 2
  rw [← hN2]
  exact h1.trans hPosB

/-- Paper: `b:sp-lowform`. Full `Targets.LocalAffineForm` for Type-I power data. -/
theorem eventually_powerTypeI_localAffineForm {shape : LocalShape} (fixed : LocalFixed shape)
    {c scale epsilon : ℝ} (heps : 0 < epsilon) (hepsCap : epsilon ≤ 1 / 1000000)
    (position : LocalLabel shape → ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N) {count : ℕ}
      (data : LocalData shape count) (omega : ℝ)
      (center : Fin count → ℝ) (multiplier : Fin count → ℕ),
      (∀ index : Fin count, 0 < data.mass index →
        1 ≤ multiplier index ∧
        originalPowerRowWeight (Group := Fin 1) (fun _ : Fin 1 => shape.degree) c scale N
          (((multiplier index ^ shape.degree * grid.commonModulus : ℕ) : ℝ))
          (fun _ => (multiplier index : ℝ)) (center index) (fun _ => omega)
          ((data.datum index).step : ℤ) ≠ 0 ∧
        ∀ label : LocalLabel shape,
          (data.datum index).polynomial label =
            powerTypeIPolynomial c scale shape.degree (center index)
              (multiplier index : ℝ) (position label : ℝ)) →
      LocalAffineForm grid data (fun _ _ _ => omega) := by
  let maxPos : ℕ :=
    (Finset.univ.image (fun label : LocalLabel shape => position label)).max'
      ⟨position fixed.reference, Finset.mem_image.mpr ⟨fixed.reference, Finset.mem_univ _, rfl⟩⟩
  have hmaxPos : ∀ label : LocalLabel shape, position label ≤ maxPos := fun label =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨label, Finset.mem_univ _, rfl⟩)
  have hEvPos : ∀ᶠ N : ℝ in atTop, (maxPos : ℝ) ≤ N ^ (2 : ℝ) := by
    filter_upwards [eventually_const_mul_rpow_le (maxPos : ℝ) (by norm_num : (0 : ℝ) < 2)] with N hN
    simpa only [Real.rpow_zero, mul_one] using hN
  filter_upwards [eventually_localAffine_tail_envelope fixed heps hepsCap 1 (by norm_num),
    hEvPos] with N ⟨hN1, _, _, _, hInner, hTail⟩ hPosB
  intro grid count data omega center multiplier hData index hmass x
  refine ⟨fun _ _ => rfl, ?_⟩
  intro z hz _ label
  obtain ⟨hmPos, hSupport, hPoly⟩ := hData index hmass
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  have hs : 1 ≤ shape.degree := shape.degree_pos
  have hSingle := powerTypeI_local_affine_single (c := c) (scale := scale) (N := N)
    (center := center index) (omega := omega) (s := shape.degree)
    (commonModulus := grid.commonModulus) (multiplier := multiplier index)
    (step := (data.datum index).step) (position := position label)
    hs hNpos grid.commonModulus_pos hmPos hSupport z
  obtain ⟨remainder, hdeg, hcongr, hremBound⟩ := hSingle
  refine ⟨remainder, hdeg, ?_, ?_⟩
  · intro t ht
    obtain ⟨multiple, hmult⟩ := hcongr t
    refine ⟨multiple, ?_⟩
    rw [hPoly label]
    exact hmult
  · intro u hu
    have hPosLe : (position label : ℝ) ≤ N ^ 2 := by
      have h1 : (position label : ℝ) ≤ (maxPos : ℝ) := by exact_mod_cast hmaxPos label
      have hN2 : N ^ (2 : ℝ) = N ^ (2 : ℕ) := by simpa using Real.rpow_natCast N 2
      rw [← hN2]
      exact h1.trans hPosB
    have hSumMax : |(z : ℝ)| + (position label : ℝ) + |u| ≤ 4 * N ^ 2 := by
      have : |u| ≤ N ^ 2 := hu.trans hInner
      linarith
    have hMon :
        ∑ j ∈ Finset.Icc 1 shape.degree,
          N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + (position label : ℝ) + |u|) ^ j ≤
          ∑ j ∈ Finset.Icc 1 shape.degree, N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j := by
      apply Finset.sum_le_sum
      intro j _
      have hnn : 0 ≤ |(z : ℝ)| + (position label : ℝ) + |u| := by positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hSumMax j)
        (Real.rpow_nonneg hNpos.le _)
    have hOne := hTail
    rw [one_mul] at hOne
    exact ((hremBound u).trans hMon).trans hOne

/-- Paper: `b:sp-lowform`. Full `Targets.LocalAffineForm` for Type-II power data. -/
theorem eventually_powerTypeII_localAffineForm {shape : LocalShape} (fixed : LocalFixed shape)
    {c scale epsilon : ℝ} (heps : 0 < epsilon) (hepsCap : epsilon ≤ 1 / 1000000)
    (cutoff : ℕ) (order : ℕ → ℕ) (horder0 : order 0 = shape.degree)
    (horderLe : ∀ h ≤ cutoff, order h ≤ shape.degree)
    (position : LocalLabel shape → ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N) {count : ℕ}
      (data : LocalData shape count) (omega : Fin shape.groups → ℝ)
      (center : Fin count → ℝ) (multiplier : Fin count → Fin shape.groups → ℝ),
      (∀ index : Fin count, 0 < data.mass index →
        originalPowerRowWeight (Group := Fin shape.groups)
          (fun h : Fin (cutoff + 1) => order h.val) c scale N
          (grid.commonModulus : ℝ) (multiplier index) (center index) omega
          ((data.datum index).step : ℤ) ≠ 0 ∧
        ∀ label : LocalLabel shape,
          (data.datum index).polynomial label =
            powerTypeIIPolynomial c scale cutoff order (center index)
              (multiplier index label.1) (position label : ℝ)) →
      LocalAffineForm grid data (fun _ _ label => omega label.1) := by
  let maxPos : ℕ :=
    (Finset.univ.image (fun label : LocalLabel shape => position label)).max'
      ⟨position fixed.reference, Finset.mem_image.mpr ⟨fixed.reference, Finset.mem_univ _, rfl⟩⟩
  have hmaxPos : ∀ label : LocalLabel shape, position label ≤ maxPos := fun label =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨label, Finset.mem_univ _, rfl⟩)
  let posFactor : ℝ := ((cutoff + 1 : ℕ) : ℝ) * ((maxPos : ℝ) + 1) ^ cutoff
  filter_upwards [eventually_localAffine_tail_envelope fixed heps hepsCap posFactor
    (by positivity)] with N ⟨hN1, _, _, _, hInner, hTail⟩
  intro grid count data omega center multiplier hData index hmass x
  refine ⟨fun label hlabel => by dsimp only; rw [(fixed.retained_group_base label hlabel).1], ?_⟩
  intro z hz _ label
  obtain ⟨hSupport, hPoly⟩ := hData index hmass
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  have hs : 1 ≤ shape.degree := shape.degree_pos
  have hSingle := powerTypeII_local_affine_single (c := c) (scale := scale) (N := N)
    (cutoff := cutoff) (s := shape.degree) (commonModulus := grid.commonModulus)
    (step := (data.datum index).step) (position := position label)
    order hs horder0 horderLe hNpos grid.commonModulus_pos
    (multiplier index) (center index) omega hSupport label.1 z
  obtain ⟨remainder, hdeg, hcongr, hremBound⟩ := hSingle
  refine ⟨remainder, hdeg, ?_, ?_⟩
  · intro t ht
    obtain ⟨multiple, hmult⟩ := hcongr t
    refine ⟨multiple, ?_⟩
    rw [hPoly label]
    exact hmult
  · intro u hu
    have hPosB : (position label : ℝ) ≤ (maxPos : ℝ) := by exact_mod_cast hmaxPos label
    have hSumMax : |(z : ℝ)| + |u| ≤ 4 * N ^ 2 := by
      have : |u| ≤ N ^ 2 := hu.trans hInner
      have : 0 ≤ N ^ 2 := by positivity
      linarith
    have hEachH : ∀ h : Fin (cutoff + 1),
        (position label : ℝ) ^ h.val *
          ∑ j ∈ Finset.Icc 1 (order h.val), N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j ≤
          ((maxPos : ℝ) + 1) ^ cutoff *
            ∑ j ∈ Finset.Icc 1 shape.degree, N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j := by
      intro h
      have hPowPos : (position label : ℝ) ^ h.val ≤ ((maxPos : ℝ) + 1) ^ cutoff := by
        have h1 : (position label : ℝ) ≤ (maxPos : ℝ) + 1 := by linarith
        have h2 : (position label : ℝ) ^ h.val ≤ ((maxPos : ℝ) + 1) ^ h.val :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
        have h3 : ((maxPos : ℝ) + 1) ^ h.val ≤ ((maxPos : ℝ) + 1) ^ cutoff :=
          pow_le_pow_right₀ (by have : (0 : ℝ) ≤ (maxPos : ℝ) := Nat.cast_nonneg _; linarith)
            (Nat.lt_succ_iff.mp h.isLt)
        exact h2.trans h3
      have hSub : Finset.Icc 1 (order h.val) ⊆ Finset.Icc 1 shape.degree := by
        intro j hj
        have hjB := Finset.mem_Icc.mp hj
        have ho := horderLe h.val (Nat.lt_succ_iff.mp h.isLt)
        exact Finset.mem_Icc.mpr ⟨hjB.1, hjB.2.trans ho⟩
      have hSumInner :
          ∑ j ∈ Finset.Icc 1 (order h.val), N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j ≤
            ∑ j ∈ Finset.Icc 1 shape.degree, N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j := by
        calc ∑ j ∈ Finset.Icc 1 (order h.val), N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j
            ≤ ∑ j ∈ Finset.Icc 1 shape.degree, N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j :=
              Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => by positivity)
          _ ≤ ∑ j ∈ Finset.Icc 1 shape.degree, N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSumMax j)
                (Real.rpow_nonneg hNpos.le _)
      exact mul_le_mul hPowPos hSumInner (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    have hAll :
        ∑ h : Fin (cutoff + 1), (position label : ℝ) ^ h.val *
            ∑ j ∈ Finset.Icc 1 (order h.val),
              N ^ (-((10 * j : ℕ) : ℝ)) * (|(z : ℝ)| + |u|) ^ j ≤
          posFactor * ∑ j ∈ Finset.Icc 1 shape.degree,
            N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j := by
      calc ∑ h : Fin (cutoff + 1), _
          ≤ ∑ _h : Fin (cutoff + 1), ((maxPos : ℝ) + 1) ^ cutoff *
              ∑ j ∈ Finset.Icc 1 shape.degree, N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j :=
            Finset.sum_le_sum (fun h _ => hEachH h)
        _ = posFactor * ∑ j ∈ Finset.Icc 1 shape.degree,
              N ^ (-((10 * j : ℕ) : ℝ)) * (4 * N ^ 2) ^ j := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              posFactor]
            ring
    exact ((hremBound u).trans hAll).trans hTail

end GelfondSarnak.PowerTransfer
