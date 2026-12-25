import GelfondSarnak.PisotNumeration.CTermPoly
import GelfondSarnak.PisotNumeration.CAlgPow
import GelfondSarnak.Pisot.RayTori

/-!
# The representation `A^{−R}ω/(cD₀) = (a + Uα)/M` and the common torus

Paper, Lemma `c:ray-tori`, first paragraph of the proof: for `c ∈ ℚ(β)`, `c > 0`, there is
`C_{β,c} ∈ ℕ` with `C_{β,c}c^{−1}ω_k ∈ ℤ[β]` (`ω` the trace-dual basis), and
`N_β^R A^{−R}` is integral; hence

  `p_R(1/(cD₀))_k = (a_k + ∑_p U_{kp}β^{p+1})/M`,  `M = C_{β,c}D₀N_β^R`,

with integer `a, U` of size `O(β^{2R})`. On a class `n ≡ u (mod s!M)` the point of
`P(n + j) + b_j` is the common-torus point `x_{j,u}(t)` modulo `ℤ^d` (eq. `c:common-torus`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Polynomial Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The trace-dual vectors divided by `c`, cleared by a common denominator. -/
theorem cterm_dual_div_den (xc : Fld β) :
    ∃ (Cβc : ℕ) (zz : Fin (dimP β) → Fin (dimP β) → ℤ), 0 < Cβc ∧
      ∀ k, (Cβc : Fld β) * (dualB β k / xc) = ofCoords β (zz k) := by
  obtain ⟨M, z, hM, hz⟩ := exists_common_den
    (fun p : Fin (dimP β) × Fin (dimP β) => (pbasis β).basis.repr (dualB β p.1 / xc) p.2)
  refine ⟨M, fun k j => z (k, j), hM, fun k => ?_⟩
  apply Subtype.val_injective
  change ((M : Fld β) * (dualB β k / xc) : ℝ) = ((ofCoords β _ : Fld β) : ℝ)
  rw [coe_ofCoords]
  have hr := coe_eq_sum_repr (dualB β k / xc)
  push_cast at hr ⊢
  rw [hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hz (k, j)]
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

/-- Paper: c:ray-tori (proof, first paragraph). The representation
`p_R(1/(cD₀)) = (a + Uα)/M`, `M = C_{β,c}D₀N_β^R`, with entries `O(β^{2R})`. -/
theorem cterm_rep (hP : IsPisot β) (c : ℝ) (hc : ∃ x : Fld β, (x : ℝ) = c) (hc0 : 0 < c) :
    ∃ (Cβc : ℕ) (Csize : ℝ), 0 < Cβc ∧
      ∀ D R : ℕ, 0 < D → ∃ (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
        (∀ k, physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) k =
          ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (Cβc * D * cTermNβ β ^ R : ℕ)) ∧
        (∀ k, |(a k : ℝ)| ≤ Csize * β ^ (2 * R)) ∧
        (∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R)) := by
  obtain ⟨xc, rfl⟩ := hc
  have hxc : xc ≠ 0 := fun h => by rw [h] at hc0; simp at hc0
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  obtain ⟨Cβc, zz, hC, hzz⟩ := cterm_dual_div_den xc
  set Z : ℝ := ∑ k, ‖zz k‖ with hZ
  have hZk : ∀ k, ‖zz k‖ ≤ Z := fun k =>
    Finset.single_le_sum (f := fun k => ‖zz k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  refine ⟨Cβc, calgPowConst β * Z, hC, fun D R hD => ?_⟩
  have hd : 0 < dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  set e : Fin (dimP β) → Fin (dimP β) → ℤ := fun k => -((calgAinvN β ^ R) *ᵥ zz k) with he
  refine ⟨fun k => e k ⟨0, hd⟩, fun k p => e k (succI p), fun k => ?_, ?_, ?_⟩
  · -- the representation
    have hN : (0 : ℝ) < cTermNβ β := by exact_mod_cast calgNβ_pos (β := β) hβ0
    have hofc : ((ofCoords β (e k) : Fld β) : ℝ) * β ^ R =
        -((Cβc : ℝ) * cTermNβ β ^ R * (Pisot.eta β k / xc)) := by
      have h1 := calgAinvN_pow_ofCoords_mulVec hβ0 R (zz k)
      have h2 : ofCoords β (e k) = -ofCoords β ((calgAinvN β ^ R) *ᵥ zz k) := by
        rw [he]; unfold ofCoords; simp [Finset.sum_neg_distrib, neg_mul]
      rw [h2, h1, ← hzz k]
      push_cast
      unfold Pisot.eta
      change -(((calgNβ β : ℝ) * β⁻¹) ^ R * ((Cβc : ℝ) * ((dualB β k : ℝ) / (xc : ℝ)))) *
        β ^ R = _
      unfold cTermNβ calgNβ
      have hβR : β ^ R ≠ 0 := pow_ne_zero _ hβ0
      rw [mul_pow, inv_pow]
      field_simp
    · have hcoe : ((ofCoords β (e k) : Fld β) : ℝ) =
          (e k ⟨0, hd⟩ : ℝ) + ∑ p : Fin (dimP β - 1), (e k (succI p) : ℝ) * β ^ ((p : ℕ) + 1) := by
        set f : ℕ → ℝ := fun j => if h : j < dimP β then (e k ⟨j, h⟩ : ℝ) * β ^ j else 0 with hf
        have h1 : ∑ j : Fin (dimP β), (e k j : ℝ) * β ^ (j : ℕ) =
            ∑ j : Fin (dimP β), f (j : ℕ) :=
          Finset.sum_congr rfl fun j _ => by rw [hf]; simp only [j.2, dite_true]
        rw [coe_ofCoords, h1, sum_fin_dimP_split f, hf]
        simp only [hd, dite_true, pow_zero, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        have hp : (p : ℕ) + 1 < dimP β := by have := p.2; omega
        simp only [hp, dite_true]
        rfl
      rw [← hcoe]
      have hMpos : (0 : ℝ) < ((Cβc * D * cTermNβ β ^ R : ℕ) : ℝ) := by
        have : 0 < Cβc * D * cTermNβ β ^ R :=
          Nat.mul_pos (Nat.mul_pos hC hD) (pow_pos (calgNβ_pos (β := β) hβ0) R)
        exact_mod_cast this
      rw [eq_div_iff hMpos.ne']
      unfold physPoint
      have hDR : (D : ℝ) * β ^ R ≠ 0 := mul_ne_zero (by exact_mod_cast hD.ne') (pow_ne_zero _ hβ0)
      have hxc' : (xc : ℝ) ≠ 0 := hc0.ne'
      push_cast
      have key : (ofCoords β (e k) : ℝ) = -((Cβc : ℝ) * cTermNβ β ^ R * (Pisot.eta β k / xc)) /
          β ^ R := by rw [← hofc]; field_simp
      rw [key]
      field_simp
  · intro k
    have h := calgAinvN_pow_mulVec_le hP R (zz k) ⟨0, hd⟩
    have hb : β ^ R ≤ β ^ (2 * R) := pow_le_pow_right₀ hβ1.le (by omega)
    have hpc := (calgPowConst_pos (β := β) hP).le
    simp only [he, Pi.neg_apply, Int.cast_neg, abs_neg]
    calc _ ≤ calgPowConst β * β ^ R * ‖zz k‖ := h
      _ ≤ calgPowConst β * β ^ (2 * R) * Z := by gcongr; exact hZk k
      _ = _ := by ring
  · intro k p
    have h := calgAinvN_pow_mulVec_le hP R (zz k) (succI p)
    have hb : β ^ R ≤ β ^ (2 * R) := pow_le_pow_right₀ hβ1.le (by omega)
    have hpc := (calgPowConst_pos (β := β) hP).le
    simp only [he, Pi.neg_apply, Int.cast_neg, abs_neg]
    calc _ ≤ calgPowConst β * β ^ R * ‖zz k‖ := h
      _ ≤ calgPowConst β * β ^ (2 * R) * Z := by gcongr; exact hZk k
      _ = _ := by ring

/-- `x_v = v · x_1`. -/
theorem cterm_pt_eq_mul (c : ℝ) (D R : ℕ) (v : ℝ) (k : Fin (dimP β)) :
    cTermPt β c D R v k = v * physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) k := by
  unfold cTermPt physPoint
  ring

/-- Paper: c:ray-tori, eq. `c:common-torus`. On the class `n ≡ u (mod s!M)`, the point of
`P(n + j) + b_j` is the common-torus point at `t_l = αn^l/(s!M) mod 1`, modulo `ℤ^d`. -/
theorem cterm_common_torus (c : ℝ) (D R M : ℕ) (hM : 0 < M)
    (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (hrep : ∀ k, physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) k =
        ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M)
    (P : Polynomial ℚ) (hP : IntegerValued P) (j : ℕ) :
    ∃ A : Fin P.natDegree → ℤ,
      (∀ n : ℕ, ((P.natDegree.factorial : ℕ) : ℚ) * (P.eval ((n + j : ℕ) : ℚ) - P.eval (j : ℚ)) =
          ∑ l : Fin P.natDegree, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) ∧
      ∀ (bj : ℤ) (u n : ℕ), n ≡ u [MOD P.natDegree.factorial * M] →
        ∃ z : Fin (dimP β) → ℤ, ∀ k,
          cTermPt β c D R ((intEval P (n + j) + bj : ℤ) : ℝ) k =
            cTermTorusPt a U M (intEval P (u + j) + bj) (intEval P j + bj) A
              (cTermParam β P.natDegree (P.natDegree.factorial * M) n) k + z k := by
  obtain ⟨Q, -, -, hQ⟩ := cterm_shift_coeffs P hP j
  set s := P.natDegree with hs
  refine ⟨fun l => Q.coeff ((l : ℕ) + 1), hQ, fun bj u n hnu => ?_⟩
  obtain ⟨q, hq⟩ := cterm_intEval_modEq P hP j M hnu
  -- the integral identity `s!(P(n+j) − P(j)) = ∑ A_l n^{l+1}` over `ℝ`
  have hdiff : ((s.factorial : ℝ)) * ((intEval P (n + j) : ℝ) - intEval P j) =
      ∑ l : Fin s, ((Q.coeff ((l : ℕ) + 1) : ℤ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1) := by
    have h := hQ n
    rw [← cterm_intEval_cast hP (n + j), ← cterm_intEval_cast hP j] at h
    have h' : (((s.factorial : ℤ) * (intEval P (n + j) - intEval P j) : ℤ) : ℚ) =
        ((∑ l : Fin s, Q.coeff ((l : ℕ) + 1) * (n : ℤ) ^ ((l : ℕ) + 1) : ℤ) : ℚ) := by
      push_cast; exact h
    have h'' := Int.cast_injective h'
    have h3 : (((s.factorial : ℤ) * (intEval P (n + j) - intEval P j) : ℤ) : ℝ) =
        ((∑ l : Fin s, Q.coeff ((l : ℕ) + 1) * (n : ℤ) ^ ((l : ℕ) + 1) : ℤ) : ℝ) := by rw [h'']
    push_cast at h3
    exact h3
  set T : ℕ := s.factorial * M with hT
  have hT0 : (0 : ℝ) < T := by
    rw [hT]; push_cast; exact mul_pos (by exact_mod_cast Nat.factorial_pos s) (by exact_mod_cast hM)
  refine ⟨fun k => a k * q + ∑ lp : Fin s × Fin (dimP β - 1),
      U k lp.2 * Q.coeff ((lp.1 : ℕ) + 1) *
        ⌊β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T⌋, fun k => ?_⟩
  rw [cterm_pt_eq_mul, hrep k]
  unfold cTermTorusPt cTermParam
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hqR : ((intEval P (n + j) : ℤ) : ℝ) = intEval P (u + j) + M * q := by
    have : intEval P (n + j) = intEval P (u + j) + M * q := by linarith
    rw [this]; push_cast; ring
  -- the main identity
  have hUα : (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * ((intEval P (n + j) : ℝ) - intEval P j) / M =
      ∑ lp : Fin s × Fin (dimP β - 1), (U k lp.2 : ℝ) * (Q.coeff ((lp.1 : ℕ) + 1) : ℝ) *
        (β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T) := by
    have hfac : ((intEval P (n + j) : ℝ) - intEval P j) =
        (∑ l : Fin s, ((Q.coeff ((l : ℕ) + 1) : ℤ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1)) /
          s.factorial := by
      rw [← hdiff]; field_simp
    rw [hfac, Fintype.sum_prod_type (f := fun lp : Fin s × Fin (dimP β - 1) =>
      (U k lp.2 : ℝ) * (Q.coeff ((lp.1 : ℕ) + 1) : ℝ) *
        (β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T))]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
    rw [hT]; push_cast
    have hs0 : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos s).ne'
    field_simp
  calc (((intEval P (n + j) + bj : ℤ) : ℝ)) *
        (((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M)
      = (a k : ℝ) * ((intEval P (u + j) : ℝ) + bj) / M +
          (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * ((intEval P j : ℝ) + bj) / M +
          ∑ lp : Fin s × Fin (dimP β - 1), (U k lp.2 : ℝ) * (Q.coeff ((lp.1 : ℕ) + 1) : ℝ) *
            (β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T) + (a k : ℝ) * q := by
        rw [← hUα]
        push_cast
        rw [hqR]
        field_simp
        ring
    _ = _ := by
        simp only [Int.fract]
        push_cast
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring

end GelfondSarnak.PisotNumeration
