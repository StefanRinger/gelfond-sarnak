import GelfondSarnak.Pisot.Companion
import GelfondSarnak.Pisot.Trials
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Norm.Basic

/-!
# The integral multiplication matrix `A` (Paper, Section `c:geometry`)

"Multiplication by `β` is `A(x,y) = (βx, A_s y)` on `ℝ × E`. In the basis `1, β, …, β^{d−1}`,
the quotient `V = (ℝ × E)/𝓛` is `𝕋^d`, and `A` is an integral surjective endomorphism with
determinant of absolute value `N_β`."  (pisot.tex, `c:geometry`.)

* `calgA β`: the integer matrix of multiplication by `β` in the power basis `pbasis β`
  (column `k` = the integer coordinates `compCol k` of `β^{k+1}`), so `calgA β *ᵥ c = AmulZ c`;
* `ofCoords (A c) = β · ofCoords c` (`calgA_ofCoords_mulVec`); over `ℚ` it is the left
  multiplication matrix of `β` (`calgA_map_eq_leftMulMatrix`);
* `det A = (−1)^d f(0)`, `|det A| = N_β = |f(0)|` (`calgA_det`, `calgA_det_natAbs`);
* `charpoly A = f`, the minimal polynomial of `β` over `ℤ` (`calgA_charpoly`);
* the trace-dual frequency `ξ(k) = ∑ k_j β^∨_j ∈ ℚ(β)` (`calgXi`), determined by
  `Tr(ξ(k) β^i) = k_i`, satisfies `ξ(kA^j) = β^j ξ(k)` (`calgXi_vecMul_pow`, (c:trace-dual)),
  and the character `k` of `V` evaluated at `t·η` is `t ξ(k)` (`calg_dot_physPoint`);
* the integral matrix `N_β A^{−1} = sign(det A) · adj A` (`calgAinvN`) with
  `calgAinvN · A = A · calgAinvN = N_β · 1`; hence `N_β^b A^{−b}` is integral for `b ≥ 0`
  (`calgAinvN_pow_mul`), which is the integrality of `w_b = N_β^{M_0} A^{−b} B` for
  `0 ≤ b ≤ M_0` in the parameter block of Section `c:pisot-lower`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial Module Matrix

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

variable (β) in
/-- Paper: c:geometry. The integral matrix `A` of multiplication by `β` in the power basis
`1, β, …, β^{d−1}`: its `k`-th column is the integer coordinate vector of `β^{k+1}`. -/
def calgA : Matrix (Fin (dimP β)) (Fin (dimP β)) ℤ := Matrix.of fun i k => compCol k i

variable (β) in
/-- `N_β = |f(0)|` for the minimal polynomial `f` of `β` over `ℤ`. -/
def calgNβ : ℕ := ((minpoly ℤ β).coeff 0).natAbs

theorem calgA_apply (i k : Fin (dimP β)) : calgA β i k = compCol k i := rfl

theorem calgA_mulVec (c : Fin (dimP β) → ℤ) : calgA β *ᵥ c = AmulZ c := by
  funext i
  simp only [Matrix.mulVec, dotProduct, calgA_apply, AmulZ]

theorem calgA_map_mulVec (l : Fin (dimP β) → ℝ) :
    (calgA β).map (Int.cast : ℤ → ℝ) *ᵥ l = Amul l := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, calgA_apply, Amul]

/-- `ofCoords (A c) = β · ofCoords c`: `A` is multiplication by `β` on `ℤ[β] ≅ ℤ^d`. -/
theorem calgA_ofCoords_mulVec (c : Fin (dimP β) → ℤ) :
    ofCoords β (calgA β *ᵥ c) = gen β * ofCoords β c := by
  unfold ofCoords
  simp only [Matrix.mulVec, dotProduct, calgA_apply]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := ofCoords_compCol (β := β) k
  unfold ofCoords at h
  calc ∑ i, (compCol k i : Fld β) * (c k : Fld β) * gen β ^ (i : ℕ)
      = (c k : Fld β) * ∑ i, (compCol k i : Fld β) * gen β ^ (i : ℕ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ = gen β * ((c k : Fld β) * gen β ^ (k : ℕ)) := by rw [h, pow_succ]; ring

theorem calgA_pow_ofCoords_mulVec (j : ℕ) (c : Fin (dimP β) → ℤ) :
    ofCoords β ((calgA β ^ j) *ᵥ c) = gen β ^ j * ofCoords β c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, calgA_ofCoords_mulVec, ih, pow_succ']
    ring

/-! ### The matrix over `ℚ`: determinant and characteristic polynomial -/

theorem calg_pbasis_gen : (pbasis β).gen = gen β := rfl

theorem calg_repr_ofCoords (c : Fin (dimP β) → ℤ) (i : Fin (dimP β)) :
    (pbasis β).basis.repr (ofCoords β c) i = (c i : ℚ) := by
  have : ofCoords β c = ∑ k, ((c k : ℚ)) • (pbasis β).basis k := by
    unfold ofCoords
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pbasis_apply, Rat.smul_def]
    push_cast
    rfl
  rw [this, Basis.repr_sum_self]

/-- Over `ℚ`, `A` is the matrix of left multiplication by `β` in the power basis. -/
theorem calgA_map_eq_leftMulMatrix :
    (calgA β).map (Int.castRingHom ℚ) = Algebra.leftMulMatrix (pbasis β).basis (gen β) := by
  ext i k
  rw [Algebra.leftMulMatrix_eq_repr_mul, pbasis_apply, ← pow_succ', ← ofCoords_compCol,
    calg_repr_ofCoords]
  simp [calgA_apply]

theorem calg_minpoly_rat : minpoly ℚ (gen β) = (minpoly ℤ β).map (Int.castRingHom ℚ) := by
  rw [gen, IntermediateField.minpoly_gen,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.out]
  rfl

/-- Paper: c:geometry. The characteristic polynomial of `A` is the minimal polynomial `f`
of `β` over `ℤ`. -/
theorem calgA_charpoly : (calgA β).charpoly = minpoly ℤ β := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [← Matrix.charpoly_map, calgA_map_eq_leftMulMatrix, ← calg_pbasis_gen,
    charpoly_leftMulMatrix, calg_pbasis_gen, calg_minpoly_rat]

theorem calg_norm_gen :
    Algebra.norm ℚ (gen β) = ((-1) ^ dimP β * (minpoly ℤ β).coeff 0 : ℤ) := by
  rw [← calg_pbasis_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, calg_pbasis_gen,
    calg_minpoly_rat, Polynomial.coeff_map]
  push_cast
  rfl

/-- Paper: c:geometry. `det A = (−1)^d f(0) = N(β)`, the field norm of `β`. -/
theorem calgA_det : (calgA β).det = (-1) ^ dimP β * (minpoly ℤ β).coeff 0 := by
  have h := Algebra.norm_eq_matrix_det (pbasis β).basis (gen β)
  have h2 := RingHom.map_det (Int.castRingHom ℚ) (calgA β)
  rw [RingHom.mapMatrix_apply] at h2
  rw [← calgA_map_eq_leftMulMatrix, ← h2, calg_norm_gen, eq_intCast] at h
  exact_mod_cast h.symm

/-- Paper: c:geometry. `|det A| = N_β`. -/
theorem calgA_det_natAbs : (calgA β).det.natAbs = calgNβ β := by
  rw [calgA_det, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul]
  rfl

theorem calgNβ_pos (hβ0 : β ≠ 0) : 0 < calgNβ β := by
  unfold calgNβ
  refine Int.natAbs_pos.2 fun h => ?_
  have h2 := minpoly.coeff_zero_ne_zero (A := ℚ) (isIntegral_rat (β := β)) hβ0
  apply h2
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.out, Polynomial.coeff_map, h]
  simp

/-! ### The trace-dual frequency and the dual action of `A` -/

variable (β) in
/-- Paper: c:trace-dual. The trace-dual element `ξ(k) = ∑_j k_j β^∨_j ∈ ℚ(β)` of an
integral character row `k`, determined by `Tr(ξ(k) β^i) = k_i` (`calg_trace_calgXi`). Its real
value is `Pisot.xiF β k` (`coe_calgXi`). -/
def calgXi (k : Fin (dimP β) → ℤ) : Fld β := ∑ j, (k j : Fld β) * dualB β j

theorem coe_calgXi (k : Fin (dimP β) → ℤ) : ((calgXi β k : Fld β) : ℝ) = xiF β k := by
  unfold calgXi xiF Pisot.eta
  push_cast
  rfl

theorem calgXi_eq_sum_smul (k : Fin (dimP β) → ℤ) :
    calgXi β k = ∑ j, ((k j : ℚ)) • dualB β j := by
  unfold calgXi
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.smul_def]
  push_cast
  rfl

/-- `Tr(ξ(k) β^i) = k_i`. -/
theorem calg_trace_calgXi (k : Fin (dimP β) → ℤ) (i : Fin (dimP β)) :
    Algebra.trace ℚ (Fld β) (calgXi β k * gen β ^ (i : ℕ)) = k i := by
  rw [calgXi_eq_sum_smul, Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, map_smul, trace_dualB_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- An element is determined by its traces against the power basis. -/
theorem calg_eq_sum_trace (x : Fld β) :
    x = ∑ i : Fin (dimP β), (Algebra.trace ℚ (Fld β) (x * gen β ^ (i : ℕ))) • dualB β i := by
  conv_lhs => rw [← (dualB β).sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [dualB, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, pbasis_apply]

theorem calg_eq_calgXi_of_trace (x : Fld β) (k : Fin (dimP β) → ℤ)
    (h : ∀ i : Fin (dimP β), Algebra.trace ℚ (Fld β) (x * gen β ^ (i : ℕ)) = k i) : x = calgXi β k := by
  rw [calg_eq_sum_trace x, calgXi_eq_sum_smul]
  simp_rw [h]

theorem calg_trace_calgXi_ofCoords (k c : Fin (dimP β) → ℤ) :
    Algebra.trace ℚ (Fld β) (calgXi β k * ofCoords β c) = ((k ⬝ᵥ c : ℤ) : ℚ) := by
  unfold ofCoords
  rw [Finset.mul_sum, map_sum, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show calgXi β k * ((c m : Fld β) * gen β ^ (m : ℕ)) =
      ((c m : ℚ)) • (calgXi β k * gen β ^ (m : ℕ)) by
    rw [Rat.smul_def]; push_cast; ring, map_smul, calg_trace_calgXi, smul_eq_mul]
  ring

/-- Paper: c:trace-dual. `ξ(kA) = β ξ(k)`: the transpose of `A` acts on the dual coordinates
as multiplication by `β`. -/
theorem calgXi_vecMul (k : Fin (dimP β) → ℤ) : calgXi β (k ᵥ* calgA β) = gen β * calgXi β k := by
  symm
  apply calg_eq_calgXi_of_trace
  intro i
  rw [show gen β * calgXi β k * gen β ^ (i : ℕ) = calgXi β k * gen β ^ ((i : ℕ) + 1) by ring,
    ← ofCoords_compCol, calg_trace_calgXi_ofCoords]
  rfl

/-- Paper: c:trace-dual. `ξ(kA^j) = β^j ξ(k)` for `j ≥ 0`. -/
theorem calgXi_vecMul_pow (k : Fin (dimP β) → ℤ) (j : ℕ) :
    calgXi β (k ᵥ* (calgA β ^ j)) = gen β ^ j * calgXi β k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← vecMul_vecMul, calgXi_vecMul, ih, pow_succ]
    ring

/-- Paper: c:trace-dual, real form: `ξ(kA^j) = β^j ξ(k)` for the real values `Pisot.xiF`. -/
theorem calg_xiF_vecMul_pow (k : Fin (dimP β) → ℤ) (j : ℕ) :
    xiF β (k ᵥ* (calgA β ^ j)) = β ^ j * xiF β k := by
  rw [← coe_calgXi, calgXi_vecMul_pow, ← coe_calgXi]
  push_cast
  rfl

/-- The character `k` of `V = ℝ^d/ℤ^d` on the physical point `t·η` is `t·ξ(k)`. -/
theorem calg_dot_physPoint (k : Fin (dimP β) → ℤ) (t : ℝ) :
    (fun i => (k i : ℝ)) ⬝ᵥ physPoint β t = t * xiF β k := by
  unfold xiF physPoint
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Characters and `A`: `k · (A l) = (kA) · l`. -/
theorem calg_dot_Amul (k : Fin (dimP β) → ℤ) (l : Fin (dimP β) → ℝ) :
    (fun i => (k i : ℝ)) ⬝ᵥ Amul l = (fun i => ((k ᵥ* calgA β) i : ℝ)) ⬝ᵥ l := by
  rw [← calgA_map_mulVec, dotProduct_mulVec]
  congr 1
  funext i
  simp only [vecMul, dotProduct, Matrix.map_apply, calgA_apply]
  push_cast
  rfl

/-! ### The integral matrix `N_β A^{−1}` -/

variable (β) in
/-- `N_β A^{−1} = sign(det A) · adj(A)`, an integral matrix. -/
def calgAinvN : Matrix (Fin (dimP β)) (Fin (dimP β)) ℤ :=
  Int.sign (calgA β).det • adjugate (calgA β)

theorem calgAinvN_mul : calgAinvN β * calgA β = ((calgNβ β : ℤ)) • (1 : Matrix _ _ ℤ) := by
  rw [calgAinvN, smul_mul_assoc, adjugate_mul, smul_smul, Int.sign_mul_self, calgA_det_natAbs]

theorem mul_calgAinvN : calgA β * calgAinvN β = ((calgNβ β : ℤ)) • (1 : Matrix _ _ ℤ) := by
  rw [calgAinvN, mul_smul_comm, mul_adjugate, smul_smul, Int.sign_mul_self, calgA_det_natAbs]

/-- Paper: parameter block of c:pisot-lower. `N_β^b A^{−b}` is integral: the integral matrix
`(N_β A^{−1})^b` satisfies `(N_β A^{−1})^b A^b = A^b (N_β A^{−1})^b = N_β^b · 1`. -/
theorem calgAinvN_pow_mul (b : ℕ) :
    calgAinvN β ^ b * calgA β ^ b = ((calgNβ β : ℤ) ^ b) • (1 : Matrix _ _ ℤ) ∧
      calgA β ^ b * calgAinvN β ^ b = ((calgNβ β : ℤ) ^ b) • (1 : Matrix _ _ ℤ) := by
  have hc : Commute (calgAinvN β) (calgA β) := by
    rw [Commute, SemiconjBy, calgAinvN_mul, mul_calgAinvN]
  constructor
  · rw [← hc.mul_pow, calgAinvN_mul, _root_.smul_pow, one_pow]
  · rw [← hc.symm.mul_pow, mul_calgAinvN, _root_.smul_pow, one_pow]

theorem calg_ofCoords_smul (n : ℤ) (c : Fin (dimP β) → ℤ) :
    ofCoords β (n • c) = (n : Fld β) * ofCoords β c := by
  unfold ofCoords
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- `ofCoords ((N_β A^{−1})^b c) = (N_β/β)^b · ofCoords c`. -/
theorem calgAinvN_pow_ofCoords_mulVec (hβ0 : β ≠ 0) (b : ℕ) (c : Fin (dimP β) → ℤ) :
    ofCoords β ((calgAinvN β ^ b) *ᵥ c) = ((calgNβ β : Fld β) * (gen β)⁻¹) ^ b * ofCoords β c := by
  have hg : gen β ≠ 0 := fun h => hβ0 (by rw [← coe_gen β, h]; rfl)
  have h := calgA_pow_ofCoords_mulVec (β := β) b ((calgAinvN β ^ b) *ᵥ c)
  rw [mulVec_mulVec, (calgAinvN_pow_mul b).2, smul_mulVec, one_mulVec,
    calg_ofCoords_smul] at h
  have hgb : gen β ^ b ≠ 0 := pow_ne_zero _ hg
  rw [mul_pow, inv_pow]
  field_simp
  push_cast at h
  linear_combination -h

end GelfondSarnak.PisotNumeration
