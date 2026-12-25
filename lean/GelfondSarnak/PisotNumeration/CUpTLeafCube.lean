import GelfondSarnak.PisotNumeration.CUpTLeafRearr

/-!
# The cube of one leaf becomes the next stage

Paper: c:upper-tree. After the shifted Cauchy–Schwarz steps of leaf `e`, the cube of the
retained rest in the directions of leaf `e`, at the leaf value `1 + n`, is the integrand of
stage `e + 1` with the new pairs appended and the leaf value `n + 1` fixed.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)
variable {ng d : ℕ} (Dt : CUpTData ι ng nS d) (Fl : Fin ng → Fin nS → ℝ → ℂ)

/-- Multiplication of a draw by the multiplier of its leaf. -/
def mulr (e : Fin L.K) (hr : 0 < L.r e) : Fin (L.Bl e) → Fin (L.r e * L.Bl e) :=
  fun p => ⟨L.r e * p.val, Nat.mul_lt_mul_of_pos_left p.isLt hr⟩

theorem drawDifference_mulr (e : Fin L.K) (hr : 0 < L.r e) (p p' : Fin (L.Bl e)) :
    drawDifference (L.mulr e hr p, L.mulr e hr p') = (L.r e : ℤ) * ((p.val : ℤ) - p'.val) := by
  unfold drawDifference drawStep mulr
  push_cast; ring

/-- Paper: c:upper-tree, the cube of leaf `e` is the next stage. -/
theorem cube_next (hT : 0 < Dt.T) (e : Fin L.K) (ι0 : L.Int) (ω : L.LeafV)
    (pre : List (Fin L.B × Fin L.B)) (hlen : pre.length = L.off d₀ e)
    (v : Fin (L.na d₀ e) → Fin (L.Bl e) × Fin (L.Bl e)) (n : Fin (L.Y e)) :
    letI : Nonempty (Fin Dt.T) := ⟨⟨0, hT⟩⟩
    (L.leafLaw.prod (FiniteLaw.uniform (Fin Dt.T))).complex (fun q =>
      complexCube (L.Rt d₀ Dt Fl e ι0 ω pre q)
        (fun j : Fin (L.na d₀ e) => (L.r e : ℤ) * cupTPd (L.newPairs d₀ e v) j.val) (1 + n.val)) =
      L.leafLaw.complex (fun ω'' => L.V d₀ Dt Fl (e.val + 1) ι0
        (L.mergeL (e.val + 1) (Function.update ω e n) ω'') (pre ++ L.newPairs d₀ e v)) := by
  letI : Nonempty (Fin Dt.T) := ⟨⟨0, hT⟩⟩
  rw [FiniteLaw.prod_complex]
  congr 1; funext ω''
  unfold V
  rw [cupT_cupMean_eq _ hT]
  congr 1; funext t
  rw [cupT_complexCube_eq_bool]
  unfold Rt
  rw [cupT_cube_concat_gen]
  refine Finset.prod_congr rfl (fun τ _ => ?_)
  congr 2
  rw [mergeL_succ_update, yvals_update, L.pt_succ d₀ e ι0 _ _ pre _ hlen τ]
  unfold vert
  congr 2
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  push_cast
  ring

end CUpTLeaf

end GelfondSarnak.PisotNumeration
