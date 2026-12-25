import GelfondSarnak.SpectralGap.WitParseval
import GelfondSarnak.Spectral.FrobeniusNormBounds
import GelfondSarnak.Spectral.PerronParseval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Spectral radii at good torsion points

Paper: e:radius, simplified. Instead of the equidistribution of single prime-power orbits, the
incidence action permutes the nonzero `ℓ`-torsion points; some point has orbit average of the
logarithmic block norm at most the average over all of them, which the discrete Parseval identity
controls. The spectral radius at a periodic point is bounded by the product of block norms.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

variable {d : ℕ}

/-- Every point of the spectrum of a complex matrix has an eigenvector. -/
theorem witEigenvector (B : Matrix (Fin d) (Fin d) ℂ) (ν : ℂ) (hν : ν ∈ spectrum ℂ B) :
    ∃ w : Fin d → ℂ, w ≠ 0 ∧ B *ᵥ w = ν • w := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hν
  obtain ⟨w, hw, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hν
  refine ⟨w, hw, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at h
  exact h.symm

/-- The Frobenius norm bounds every eigenvalue. -/
theorem witEigenvalue_le_frobenius (B : Matrix (Fin d) (Fin d) ℂ) (ν : ℂ)
    (hν : ν ∈ spectrum ℂ B) : ‖ν‖ ≤ frobeniusNorm B := by
  obtain ⟨w, hw, h⟩ := witEigenvector B ν hν
  set W := ∑ k, ‖w k‖ ^ 2 with hW
  have hWpos : 0 < W := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    have : 0 < ‖w k‖ ^ 2 := by have := norm_pos_iff.mpr hk; positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
  have hrow : ∀ i, ‖ν‖ ^ 2 * ‖w i‖ ^ 2 ≤ (∑ k, ‖B i k‖ ^ 2) * W := by
    intro i
    have h1 : ν * w i = ∑ k, B i k * w k := by
      have := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [← this]; rfl
    have h2 : ‖ν‖ * ‖w i‖ ≤ ∑ k, ‖B i k‖ * ‖w k‖ := by
      rw [← norm_mul, h1]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp_rw [norm_mul]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖B i k‖) (fun k => ‖w k‖)
    have h4 : 0 ≤ ‖ν‖ * ‖w i‖ := by positivity
    calc ‖ν‖ ^ 2 * ‖w i‖ ^ 2 = (‖ν‖ * ‖w i‖) ^ 2 := by ring
      _ ≤ (∑ k, ‖B i k‖ * ‖w k‖) ^ 2 := pow_le_pow_left₀ h4 h2 2
      _ ≤ _ := h3
  have hsum : ‖ν‖ ^ 2 * W ≤ frobeniusNorm B ^ 2 * W := by
    rw [frobeniusNorm_sq, hW, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hrow i
  have h5 : ‖ν‖ ^ 2 ≤ frobeniusNorm B ^ 2 := le_of_mul_le_mul_right hsum hWpos
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (frobeniusNorm_nonneg _) two_ne_zero).mp h5

/-- Submultiplicativity over a periodic orbit of blocks. -/
theorem witBlock_product (σ : Substitution (Fin d)) (j Q : ℕ) (z : Fin d → FrequencyCircle) :
    frobeniusNorm (additiveFourierProduct σ (j * (Q + 1)) z) ≤
      ∏ t ∈ Finset.range (Q + 1),
        frobeniusNorm (additiveFourierProduct σ j ((incidenceTorusAction σ)^[j * t] z)) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show j * (Q + 1 + 1) = j * (Q + 1) + j by ring, additiveFourierProduct_add,
      Finset.prod_range_succ]
    refine (frobeniusNorm_mul_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ih (frobeniusNorm_nonneg _)

/-! ### The incidence action on torsion points -/

/-- The incidence action on `ℓ`-torsion coordinate vectors. -/
def witAct (σ : Substitution (Fin d)) (ℓ : ℕ) (a : Fin d → ZMod ℓ) : Fin d → ZMod ℓ :=
  fun i => ∑ j : Fin d, incidenceMatrix σ i j • a j

theorem witAct_point (σ : Substitution (Fin d)) (ℓ : ℕ) [NeZero ℓ] (a : Fin d → ZMod ℓ) :
    incidenceTorusAction σ (witPoint a) = witPoint (witAct σ ℓ a) := by
  funext i
  simp only [incidenceTorusAction, witPoint, witAct, map_sum, map_nsmul]

theorem witAct_iterate_point (σ : Substitution (Fin d)) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (a : Fin d → ZMod ℓ) :
    (incidenceTorusAction σ)^[n] (witPoint a) = witPoint ((witAct σ ℓ)^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, witAct_point, ih]

theorem witAct_injective (σ : Substitution (Fin d)) (ℓ : ℕ) [Fact ℓ.Prime]
    (hdet : |(rationalIncidence σ).det| = 1) : Function.Injective (witAct σ ℓ) := by
  set Mz : Matrix (Fin d) (Fin d) ℤ := (incidenceMatrix σ).map (Nat.cast : ℕ → ℤ) with hMz
  set Mℓ : Matrix (Fin d) (Fin d) (ZMod ℓ) := Mz.map (Int.castRingHom (ZMod ℓ)) with hMℓ
  have hact : witAct σ ℓ = Mℓ.mulVec := by
    funext a i
    simp [witAct, hMℓ, hMz, Matrix.mulVec, dotProduct, nsmul_eq_mul]
  have hq : (rationalIncidence σ).det = (Mz.det : ℚ) := by
    have : rationalIncidence σ = Mz.map (Int.castRingHom ℚ) := by
      ext i j; simp [rationalIncidence, hMz]
    rw [this]
    exact (RingHom.map_det (Int.castRingHom ℚ) Mz).symm
  have hz : Mz.det = 1 ∨ Mz.det = -1 := by
    rw [hq] at hdet
    have : |Mz.det| = 1 := by exact_mod_cast hdet
    rcases abs_eq (zero_le_one) |>.mp this with h | h <;> simp [h]
  have hunit : IsUnit Mℓ := by
    rw [Matrix.isUnit_iff_isUnit_det, hMℓ,
      show (Mz.map (Int.castRingHom (ZMod ℓ))).det = Int.castRingHom (ZMod ℓ) Mz.det from
        (RingHom.map_det (Int.castRingHom (ZMod ℓ)) Mz).symm]
    rcases hz with h | h <;> rw [h] <;> simp
  rw [hact]
  exact Matrix.mulVec_injective_iff_isUnit.mpr hunit

/-! ### Choice of a periodic point with small orbit average -/

/-- Paper: e:radius, simplified. A permutation of a finite nonempty set has a common period, and
some point has orbit sum at most the period times the average. -/
theorem witOrbit_choice {V : Type*} [Fintype V] [DecidableEq V] (T : V → V)
    (hT : Function.Injective T) (Z : Finset V) (hZ : Z.Nonempty) (hTZ : ∀ a ∈ Z, T a ∈ Z)
    (f : V → ℝ) :
    ∃ Q : ℕ, 1 ≤ Q ∧ (∀ a, T^[Q] a = a) ∧ ∃ a ∈ Z,
      ∑ t ∈ Finset.range Q, f (T^[t] a) ≤ Q * ((∑ b ∈ Z, f b) / Z.card) := by
  classical
  set e : Equiv.Perm V := Equiv.ofBijective T ⟨hT, Finite.surjective_of_injective hT⟩ with he
  have hecoe : ∀ n : ℕ, T^[n] = ⇑(e ^ n) := fun n => by
    rw [← Equiv.Perm.iterate_eq_pow]; rfl
  set Q := orderOf e with hQ
  have hQpos : 0 < Q := orderOf_pos e
  have hper : ∀ a, T^[Q] a = a := fun a => by rw [hecoe, hQ, pow_orderOf_eq_one]; rfl
  refine ⟨Q, hQpos, hper, ?_⟩
  have hTn : ∀ n : ℕ, ∀ a ∈ Z, T^[n] a ∈ Z := by
    intro n
    induction n with
    | zero => exact fun a ha => ha
    | succ n ih => exact fun a ha => by rw [Function.iterate_succ_apply']; exact hTZ _ (ih a ha)
  have himage : ∀ n : ℕ, Z.image (T^[n]) = Z := by
    intro n
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hTn n a ha
    · rw [Finset.card_image_of_injective _ (hT.iterate n)]
  have hswap : ∑ a ∈ Z, ∑ t ∈ Finset.range Q, f (T^[t] a) = Q * ∑ b ∈ Z, f b := by
    rw [Finset.sum_comm]
    have : ∀ t ∈ Finset.range Q, ∑ a ∈ Z, f (T^[t] a) = ∑ b ∈ Z, f b := by
      intro t _
      conv_rhs => rw [← himage t]
      rw [Finset.sum_image (fun a _ b _ h => (hT.iterate t) h)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_contra hcon
  push Not at hcon
  have hlt := Finset.sum_lt_sum_of_nonempty hZ hcon
  rw [hswap, Finset.sum_const, nsmul_eq_mul] at hlt
  have hcard : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  have : (Z.card : ℝ) * (Q * ((∑ b ∈ Z, f b) / Z.card)) = Q * ∑ b ∈ Z, f b := by
    field_simp
  linarith

/-- Discrete Jensen inequality for `log (1 + y)`. -/
theorem witJensen {V : Type*} (Z : Finset V) (hZ : Z.Nonempty) (y : V → ℝ)
    (hy : ∀ a, 0 ≤ y a) :
    (∑ a ∈ Z, Real.log (1 + y a)) / Z.card ≤ Real.log (1 + (∑ a ∈ Z, y a) / Z.card) := by
  have hcard : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  set Y := (∑ a ∈ Z, y a) / Z.card with hY
  have hY0 : 0 ≤ Y := div_nonneg (Finset.sum_nonneg fun a _ => hy a) hcard.le
  have h1 : ∀ a, Real.log (1 + y a) ≤ Real.log (1 + Y) + ((1 + y a) / (1 + Y) - 1) := by
    intro a
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 + y a) / (1 + Y) by
      have := hy a; positivity)
    rw [Real.log_div (by linarith [hy a]) (by linarith)] at h2
    linarith
  have h3 : ∑ a ∈ Z, ((1 + y a) / (1 + Y) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have : (∑ a ∈ Z, y a) = Z.card * Y := by rw [hY]; field_simp
    rw [this, show (Z.card : ℝ) + Z.card * Y = Z.card * (1 + Y) by ring, mul_div_assoc,
      div_self (by linarith), mul_one, sub_self]
  rw [div_le_iff₀ hcard]
  calc ∑ a ∈ Z, Real.log (1 + y a) ≤ ∑ a ∈ Z, (Real.log (1 + Y) + ((1 + y a) / (1 + Y) - 1)) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = _ := by
      rw [Finset.sum_add_distrib, h3, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Paper: e:radius, simplified. A nonzero periodic torsion point whose spectral radius obeys
the Parseval bound on blocks of length `j`. -/
theorem witRadius (σ : Substitution (Fin d)) (hdet : |(rationalIncidence σ).det| = 1)
    (hd : 1 ≤ d) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (j : ℕ)
    (hℓ : ∀ i, (iterateSubstitution σ j i).length < ℓ) :
    ∃ a : Fin d → ZMod ℓ, a ≠ 0 ∧ ∃ Q : ℕ, 1 ≤ Q ∧
      (incidenceTorusAction σ)^[j * Q] (witPoint a) = witPoint a ∧
      ∀ ν ∈ spectrum ℂ (additiveFourierProduct σ (j * Q) (witPoint a)),
        ‖ν‖ ^ 2 ≤ (1 + 2 * ∑ i : Fin d, ((iterateSubstitution σ j i).length : ℝ)) ^ Q := by
  classical
  set S := ∑ i : Fin d, ((iterateSubstitution σ j i).length : ℝ) with hS
  set T := (witAct σ ℓ)^[j] with hT
  have hTinj : Function.Injective T := (witAct_injective σ ℓ hdet).iterate j
  have hact0 : witAct σ ℓ 0 = 0 := by funext i; simp [witAct]
  have hT0 : T 0 = 0 := Function.iterate_fixed hact0 j
  set Z : Finset (Fin d → ZMod ℓ) := Finset.univ.filter (· ≠ 0) with hZ
  have hZne : Z.Nonempty := by
    refine ⟨Pi.single ⟨0, hd⟩ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h
    have := congrFun h ⟨0, hd⟩
    simp at this
  have hTZ : ∀ a ∈ Z, T a ∈ Z := by
    intro a ha
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro h
    exact ha (hTinj (h.trans hT0.symm))
  set F : (Fin d → ZMod ℓ) → ℝ := fun a =>
    frobeniusNorm (additiveFourierProduct σ j (witPoint a)) ^ 2 with hF
  obtain ⟨Q, hQ, hper, a, haZ, hsum⟩ :=
    witOrbit_choice T hTinj Z hZne hTZ (fun a => Real.log (1 + F a))
  refine ⟨a, (Finset.mem_filter.mp haZ).2, Q, hQ, ?_, ?_⟩
  · rw [witAct_iterate_point, Function.iterate_mul, ← hT, hper]
  intro ν hν
  have hpts : ∀ t, (incidenceTorusAction σ)^[j * t] (witPoint a) = witPoint (T^[t] a) := by
    intro t
    rw [witAct_iterate_point, Function.iterate_mul]
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  have h1 := (witEigenvalue_le_frobenius _ ν hν).trans (witBlock_product σ j Q' (witPoint a))
  simp_rw [hpts] at h1
  have hF0 : ∀ b, 0 ≤ F b := fun b => sq_nonneg _
  have h2 : ‖ν‖ ^ 2 ≤ ∏ t ∈ Finset.range (Q' + 1), (1 + F (T^[t] a)) := by
    calc ‖ν‖ ^ 2 ≤ (∏ t ∈ Finset.range (Q' + 1),
          frobeniusNorm (additiveFourierProduct σ j (witPoint (T^[t] a)))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ∏ t ∈ Finset.range (Q' + 1), F (T^[t] a) := by rw [← Finset.prod_pow]
      _ ≤ _ := Finset.prod_le_prod₀ (fun t _ => hF0 _) (fun t _ => by linarith [hF0 (T^[t] a)])
  have h3 : ∏ t ∈ Finset.range (Q' + 1), (1 + F (T^[t] a)) =
      Real.exp (∑ t ∈ Finset.range (Q' + 1), Real.log (1 + F (T^[t] a))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Real.exp_log (by linarith [hF0 (T^[t] a)])]
  -- the average over nonzero torsion points
  have hcardV : (Fintype.card (Fin d → ZMod ℓ) : ℝ) ≤ 2 * Z.card := by
    have hZc : Z.card + 1 = Fintype.card (Fin d → ZMod ℓ) := by
      rw [hZ, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have : 0 < Fintype.card (Fin d → ZMod ℓ) := Fintype.card_pos
      omega
    have hZ1 : 1 ≤ Z.card := hZne.card_pos
    have : (Fintype.card (Fin d → ZMod ℓ) : ℝ) = Z.card + 1 := by exact_mod_cast hZc.symm
    rw [this]
    have : (1 : ℝ) ≤ Z.card := by exact_mod_cast hZ1
    linarith
  have hcardZ : (0 : ℝ) < Z.card := by exact_mod_cast hZne.card_pos
  have hparseval := witSum_frobenius_sq σ j ℓ hℓ
  have havg : (∑ b ∈ Z, F b) / Z.card ≤ 2 * S := by
    rw [div_le_iff₀ hcardZ]
    have h4 : ∑ b ∈ Z, F b ≤ ∑ b, F b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hF0 b)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    calc ∑ b ∈ Z, F b ≤ ∑ b, F b := h4
      _ = Fintype.card (Fin d → ZMod ℓ) * S := hparseval
      _ ≤ 2 * Z.card * S := mul_le_mul_of_nonneg_right hcardV hS0
      _ = _ := by ring
  have hjensen := witJensen Z hZne F hF0
  have h5 : ∑ t ∈ Finset.range (Q' + 1), Real.log (1 + F (T^[t] a)) ≤
      (Q' + 1 : ℕ) * Real.log (1 + 2 * S) := by
    have hpos : 0 < 1 + (∑ b ∈ Z, F b) / Z.card := by
      have := div_nonneg (Finset.sum_nonneg fun b (_ : b ∈ Z) => hF0 b) hcardZ.le
      linarith
    have h6 : Real.log (1 + (∑ b ∈ Z, F b) / Z.card) ≤ Real.log (1 + 2 * S) :=
      Real.log_le_log hpos (by linarith)
    have h7 : (∑ b ∈ Z, Real.log (1 + F b)) / Z.card ≤ Real.log (1 + 2 * S) := hjensen.trans h6
    have h8 : ((Q' + 1 : ℕ) : ℝ) * ((∑ b ∈ Z, Real.log (1 + F b)) / Z.card) ≤
        ((Q' + 1 : ℕ) : ℝ) * Real.log (1 + 2 * S) :=
      mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
    exact hsum.trans h8
  calc ‖ν‖ ^ 2 ≤ _ := h2
    _ = _ := h3
    _ ≤ Real.exp ((Q' + 1 : ℕ) * Real.log (1 + 2 * S)) := Real.exp_le_exp.mpr h5
    _ = (1 + 2 * S) ^ (Q' + 1) := by
      rw [← Real.log_pow, Real.exp_log]
      have : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      positivity

end GelfondSarnak.Spectral
