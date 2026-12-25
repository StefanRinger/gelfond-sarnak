import GelfondSarnak.PisotNumeration.CSampLocalHyp

/-!
# The coordinate `q_b(1)` in terms of `w_b`

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests": "In the
difference at height `b'` the rational part of `ω_c = (A' + Bα)/L_0` vanishes modulo one,
since `N_β^{M_0}A^{−b'}` is integral."

For `b ≤ M₀`, with `π_b = q_b(1) = physPoint(−1/(c β^b))` and `E = L_0 N_β^{M₀}`:
`E π_b = V_b + w_b α`, where `V_b = N_β^{M₀−b} (N_βA^{−1})^b A'` is integral and
`w_b = calgW c M₀ b` (`csmp2_qb_decomp`). Also `q_b(x) = x π_b` (`csmp2_csampPt_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

/-- The integral part `V_b = N_β^{M₀−b} (N_βA^{−1})^b A'`. -/
def csmp2Vb (c : Fld β) (M₀ b : ℕ) : Fin (dimP β) → ℤ :=
  ((calgNβ β : ℤ) ^ (M₀ - b)) • ((calgAinvN β ^ b) *ᵥ calgAp c)

theorem csmp2_Ar_pow_mulVec (hβ0 : β ≠ 0) (b : ℕ) (t : ℝ) :
    ((Int.castRingHom ℝ).mapMatrix (calgA β)) ^ b *ᵥ physPoint β (t / β ^ b) =
      physPoint β t := by
  have hit : ∀ (n : ℕ) (x : Fin (dimP β) → ℝ),
      ((Int.castRingHom ℝ).mapMatrix (calgA β)) ^ n *ᵥ x = Amul^[n] x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']
      exact calgA_map_mulVec _
  rw [hit, Amul_iterate_physPoint]
  congr 1
  have : β ^ b ≠ 0 := pow_ne_zero _ hβ0
  field_simp

theorem csmp2_mapMatrix_smul_one (n : ℤ) :
    (Int.castRingHom ℝ).mapMatrix (n • (1 : Matrix (Fin (dimP β)) (Fin (dimP β)) ℤ)) =
      (n : ℝ) • (1 : Matrix (Fin (dimP β)) (Fin (dimP β)) ℝ) := by
  ext i k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

theorem csmp2_Nr_pow_physPoint (b : ℕ) (t : ℝ) (hβ0 : β ≠ 0) :
    ((Int.castRingHom ℝ).mapMatrix (calgAinvN β)) ^ b *ᵥ physPoint β t =
      ((calgNβ β : ℝ) ^ b) • physPoint β (t / β ^ b) := by
  rw [← csmp2_Ar_pow_mulVec hβ0 b t, Matrix.mulVec_mulVec, ← map_pow, ← map_pow, ← map_mul,
    (calgAinvN_pow_mul b).1, csmp2_mapMatrix_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  push_cast
  rfl

theorem csmp2_mapMatrix_pow_apply (M : Matrix (Fin (dimP β)) (Fin (dimP β)) ℤ) (b : ℕ)
    (i k : Fin (dimP β)) :
    (((Int.castRingHom ℝ).mapMatrix M) ^ b) i k = ((M ^ b) i k : ℝ) := by
  rw [← map_pow]; rfl

/-- Paper: c:arithmetic-sampling. `L_0 N_β^{M₀} q_b(1) = V_b + w_b α` for `b ≤ M₀`. -/
theorem csmp2_qb_decomp (c : Fld β) (hβ0 : β ≠ 0) {M₀ b : ℕ} (hb : b ≤ M₀)
    (i : Fin (dimP β)) :
    ((calgL0 c * calgNβ β ^ M₀ : ℕ) : ℝ) * physPoint β (-1 / ((c : ℝ) * β ^ b)) i =
      (csmp2Vb c M₀ b i : ℝ) + ∑ k, (calgW c M₀ b i k : ℝ) * β ^ ((k : ℕ) + 1) := by
  have hL : (calgL0 c : ℝ) ≠ 0 := by exact_mod_cast (calgL0_pos c).ne'
  have h1 := congrFun (csmp2_Nr_pow_physPoint b (-1 / (c : ℝ)) hβ0) i
  have harg : -1 / (c : ℝ) / β ^ b = -1 / ((c : ℝ) * β ^ b) := by
    rw [div_div]
  rw [harg] at h1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    csmp2_mapMatrix_pow_apply, calg_omega_decomp c] at h1
  have hsplit : ((calgL0 c * calgNβ β ^ M₀ : ℕ) : ℝ) =
      (calgL0 c : ℝ) * (calgNβ β : ℝ) ^ (M₀ - b) * (calgNβ β : ℝ) ^ b := by
    push_cast
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
  rw [hsplit, mul_assoc, mul_assoc, ← h1]
  unfold csmp2Vb calgW
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (x : Fin (dimP β - 1)) (y : Fin (dimP β)) => _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- `q_b(x) = x q_b(1)`. -/
theorem csmp2_csampPt_eq (c : ℝ) (b : ℕ) (x : ℝ) (i : Fin (dimP β)) :
    csampPt β c b x i = x * physPoint β (-1 / (c * β ^ b)) i := by
  unfold csampPt physPoint
  ring

end GelfondSarnak.PisotNumeration
