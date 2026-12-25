import GelfondSarnak.Pisot.TraceForm
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinates of the solenoid torus (Appendix C, Section `c:geometry`)

The paper works in `V ≅ ℝ ⊗ ℚ(β)` with the lattice `𝓛` of `𝒪` and the physical ray
`p_h(t) = (−β^{−h}t, 0) (mod 𝓛)`. In the coordinates of the power basis `1, β, …, β^{d−1}`,
`V = ℝ^d`, the lattice of `ℤ[β]` is `ℤ^d`, and:

* the physical value of `λ ∈ ℝ^d` is `∑ λ_k β^k` (`phys`), its conjugate under an embedding `σ`
  is `∑ λ_k σ(β)^k` (`conjF`);
* the point of `V` with physical coordinate `t` and vanishing nonphysical coordinates is
  `t·η`, where `η_k` is the real value of the `k`-th trace-dual basis element
  (`physPoint`, `phys_physPoint`, `conjF_physPoint`). This is the trace-dual description
  `ξ(k)` of characters in (c:trace-dual);
* elements of `ℤ[β]` have integer coordinates (`exists_int_coords`), and an integer vector with
  physical value zero vanishes (`int_coords_eq_zero`): "lattice vectors with zero physical
  coordinate are zero";
* the lift identity of (c:code-formula): `t·η + c` has physical value `t + Y` and conjugates
  `σ(Y)` for `Y = ∑ c_k β^k` (`phys_lift`, `conjF_lift`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Module

noncomputable section

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

variable (β) in
/-- The power basis `1, β, …, β^{d−1}` of `ℚ(β)`. -/
def pbasis : PowerBasis ℚ (Fld β) := IntermediateField.adjoin.powerBasis isIntegral_rat

variable (β) in
/-- The degree `d`. -/
abbrev dimP : ℕ := (pbasis β).dim

theorem pbasis_apply (k : Fin (dimP β)) : (pbasis β).basis k = gen β ^ (k : ℕ) := by
  rw [PowerBasis.coe_basis]
  rfl

variable (β) in
/-- The trace-dual basis of the power basis. -/
def dualB : Basis (Fin (dimP β)) ℚ (Fld β) :=
  (Algebra.traceForm ℚ (Fld β)).dualBasis (traceForm_nondegenerate ℚ (Fld β)) (pbasis β).basis

theorem trace_dualB_mul (i k : Fin (dimP β)) :
    Algebra.trace ℚ (Fld β) (dualB β i * gen β ^ (k : ℕ)) = if k = i then 1 else 0 := by
  rw [← pbasis_apply, ← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ i k

variable (β) in
/-- `η_k`: the real value of the `k`-th trace-dual basis element. -/
def eta (k : Fin (dimP β)) : ℝ := ((dualB β k : Fld β) : ℝ)

variable (β) in
/-- The physical value `∑ λ_k β^k` of a coordinate vector. -/
def phys (l : Fin (dimP β) → ℝ) : ℝ := ∑ k, l k * β ^ (k : ℕ)

variable (β) in
/-- The conjugate `∑ λ_k σ(β)^k` of a coordinate vector under an embedding `σ`. -/
def conjF (σ : Emb β) (l : Fin (dimP β) → ℝ) : ℂ := ∑ k, (l k : ℂ) * σ (gen β) ^ (k : ℕ)

theorem card_emb : Fintype.card (Emb β) = dimP β := by
  rw [AlgHom.card, PowerBasis.finrank]

open Classical in
/-- Orthogonality of the embeddings with respect to the power basis and its trace dual:
`∑_k σ(β^k) τ(β^∨_k) = δ_{στ}`. -/
theorem sum_emb_pow_dual (σ τ : Emb β) :
    ∑ k : Fin (dimP β), σ (gen β) ^ (k : ℕ) * τ (dualB β k) = if σ = τ then 1 else 0 := by
  classical
  let e : Emb β ≃ Fin (dimP β) := Fintype.equivFinOfCardEq card_emb
  let X : Matrix (Fin (dimP β)) (Fin (dimP β)) ℂ := Matrix.of fun k j => (e.symm j) (gen β) ^ (k : ℕ)
  let Y : Matrix (Fin (dimP β)) (Fin (dimP β)) ℂ := Matrix.of fun k j => (e.symm j) (dualB β k)
  have hYX : Y * X.transpose = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, X, Y]
    have h := trace_eq_sum (β := β) (dualB β i * gen β ^ (k : ℕ))
    rw [trace_dualB_mul] at h
    have h2 : ∑ j : Fin (dimP β), (e.symm j) (dualB β i) * (e.symm j) (gen β) ^ (k : ℕ) =
        ∑ ψ : Emb β, ψ (dualB β i * gen β ^ (k : ℕ)) := by
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]
    rw [h2, ← h]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  have hXY : X.transpose * Y = 1 := mul_eq_one_comm.mp hYX
  have := congrFun (congrFun hXY (e σ)) (e τ)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, X, Y,
    Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at this
  exact this

open Classical in
/-- `∑_k σ(β)^k η_k = δ_{σ, real}`. -/
theorem sum_emb_pow_eta (σ : Emb β) :
    ∑ k : Fin (dimP β), σ (gen β) ^ (k : ℕ) * ((eta β k : ℝ) : ℂ) =
      if σ = realEmb β then 1 else 0 := by
  rw [← sum_emb_pow_dual σ (realEmb β)]
  rfl

theorem sum_pow_eta : ∑ k : Fin (dimP β), β ^ (k : ℕ) * eta β k = 1 := by
  have h := sum_emb_pow_eta (β := β) (realEmb β)
  simp only [ite_true] at h
  have h' : ((∑ k : Fin (dimP β), β ^ (k : ℕ) * eta β k : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [realEmb_apply, coe_gen]
  exact_mod_cast h'

variable (β) in
/-- The point `t·η` of `V`: physical coordinate `t`, nonphysical coordinates zero. -/
def physPoint (t : ℝ) : Fin (dimP β) → ℝ := fun k => t * eta β k

theorem phys_physPoint (t : ℝ) : phys β (physPoint β t) = t := by
  unfold phys physPoint
  have : ∑ k : Fin (dimP β), t * eta β k * β ^ (k : ℕ) =
      t * ∑ k : Fin (dimP β), β ^ (k : ℕ) * eta β k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this, sum_pow_eta, mul_one]

theorem conjF_physPoint (σ : Emb β) (hσ : σ ≠ realEmb β) (t : ℝ) :
    conjF β σ (physPoint β t) = 0 := by
  unfold conjF physPoint
  have h := sum_emb_pow_eta σ
  simp only [hσ, ite_false] at h
  have : ∑ k : Fin (dimP β), ((t * eta β k : ℝ) : ℂ) * σ (gen β) ^ (k : ℕ) =
      (t : ℂ) * ∑ k : Fin (dimP β), σ (gen β) ^ (k : ℕ) * ((eta β k : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [this, h, mul_zero]

/-! ### Integer coordinates -/

variable (β) in
/-- The element `∑ c_k β^k` of `ℤ[β]` with integer coordinates `c`. -/
def ofCoords (c : Fin (dimP β) → ℤ) : Fld β := ∑ k, (c k : Fld β) * gen β ^ (k : ℕ)

theorem coe_ofCoords (c : Fin (dimP β) → ℤ) :
    ((ofCoords β c : Fld β) : ℝ) = ∑ k, (c k : ℝ) * β ^ (k : ℕ) := by
  unfold ofCoords
  push_cast
  rfl

theorem dimP_eq : dimP β = (minpoly ℤ β).natDegree := by
  rw [← finrank_fld (β := β), PowerBasis.finrank]

/-- Every element of `ℤ[β]` has integer coordinates in the power basis. -/
theorem exists_int_coords {x : ℝ} (hx : x ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    ∃ c : Fin (dimP β) → ℤ, x = ∑ k, (c k : ℝ) * β ^ (k : ℕ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx
  obtain ⟨p, rfl⟩ := hx
  have hmon := minpoly.monic hβ.out
  set r := p %ₘ minpoly ℤ β
  have hr : Polynomial.aeval β p = Polynomial.aeval β r :=
    (Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ β)).symm
  have hdeg : r.natDegree < dimP β ∨ r = 0 := by
    by_cases h0 : r = 0
    · exact Or.inr h0
    · left
      rw [dimP_eq]
      exact Polynomial.natDegree_modByMonic_lt p hmon (minpoly.ne_one ℤ β)
  refine ⟨fun k => r.coeff k, ?_⟩
  rw [hr, Polynomial.aeval_eq_sum_range' (n := dimP β)]
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Algebra.smul_def]
  · rcases hdeg with h | h
    · exact h
    · rw [h, Polynomial.natDegree_zero]
      exact Nat.pos_of_ne_zero (by
        rw [dimP_eq]
        exact (minpoly.natDegree_pos hβ.out).ne')

/-- An integer vector with physical value zero vanishes. -/
theorem int_coords_eq_zero (c : Fin (dimP β) → ℤ) (h : ∑ k, (c k : ℝ) * β ^ (k : ℕ) = 0) :
    c = 0 := by
  have h' : ofCoords β c = 0 := by
    apply Subtype.val_injective
    rw [coe_ofCoords, h]
    rfl
  have hli := (pbasis β).basis.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  funext k
  have := hli (fun k => (c k : ℚ)) (by
    rw [← h']
    unfold ofCoords
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pbasis_apply, Rat.smul_def]
    push_cast
    rfl) k
  exact_mod_cast this

/-! ### The lift identity -/

theorem phys_lift (t : ℝ) (c : Fin (dimP β) → ℤ) :
    phys β (physPoint β t + fun k => (c k : ℝ)) = t + ∑ k, (c k : ℝ) * β ^ (k : ℕ) := by
  have h := phys_physPoint (β := β) t
  unfold phys at h ⊢
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [h]

theorem conjF_lift (σ : Emb β) (hσ : σ ≠ realEmb β) (t : ℝ) (c : Fin (dimP β) → ℤ) :
    conjF β σ (physPoint β t + fun k => (c k : ℝ)) = σ (ofCoords β c) := by
  have h0 := conjF_physPoint σ hσ t
  unfold conjF at h0 ⊢
  unfold ofCoords
  rw [map_sum]
  have : ∑ k : Fin (dimP β), (((physPoint β t + fun k => (c k : ℝ)) k : ℝ) : ℂ) *
      σ (gen β) ^ (k : ℕ) = ∑ k : Fin (dimP β), ((physPoint β t k : ℝ) : ℂ) *
      σ (gen β) ^ (k : ℕ) + ∑ k : Fin (dimP β), ((c k : ℝ) : ℂ) * σ (gen β) ^ (k : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [this, h0, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_intCast]
  push_cast
  rfl

end

end GelfondSarnak.Pisot
