import GelfondSarnak.Local.CellHaarReplacement
import GelfondSarnak.Local.CellCubeNorm
import GelfondSarnak.Local.CubeAverages

/-! # Haar replacement of the actual retained bounded cell cube

Every retained offset and every conjugated vertex is kept. The replacement
uses exactly the original base-point discrepancy and linear jump count.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
The actual affine retained product gives exactly the bounded-function
Haar cube at its original increments and original base point. -/
theorem complexCube_linear_cellValues {a s : ℕ} (Q : ℕ)
    (table : Fin s → ℕ → ℂ) (offset : Fin s → ℝ) (x v : ℝ)
    (b : Fin a → ℤ) (y : ℤ) :
    complexCube (fun t => Automata.cellWindowProduct Q table offset (x + v * (t : ℝ))) b y =
      Automata.functionCube
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset)
        (fun i => ((v * (b i : ℝ) : ℝ) : UnitAddCircle))
        ((x + v * (y : ℝ) : ℝ) : UnitAddCircle) := by
  rw [Automata.haarCellCube_eq_real (AddMonoidHom.id UnitAddCircle) Q table offset
    ((x + v * (y : ℝ) : ℝ) : UnitAddCircle)
    (fun i => ((v * (b i : ℝ) : ℝ) : UnitAddCircle))
    (x + v * (y : ℝ)) (fun i => v * (b i : ℝ)) rfl (fun _ => rfl)]
  unfold complexCube Automata.realCellCube Automata.functionCube
  apply Finset.prod_congr rfl
  intro vertex _
  apply congrArg (conjugatePow vertex.card)
  apply congrArg (Automata.cellWindowProduct Q table offset)
  push_cast
  rw [← Finset.mul_sum]
  ring

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
The exact retained cell cube has the original linear Haar replacement
cost, including all actual offsets and conjugated vertices. -/
theorem retained_cellCube_haar_error {ι : Type*} [Fintype ι] {a s Q : ℕ}
    (hQ : 0 < Q) (table : Fin s → ℕ → ℂ)
    (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (z : Fin a → ℝ)
    (p : FiniteLaw ι) (u : ι → UnitAddCircle)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hdisc : ∀ I : ArcSet,
      |p.real (fun i => if u i ∈ I.carrier then 1 else 0) - I.length| ≤ epsilon) :
    ‖p.complex (fun i => Automata.functionCube
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset)
        (fun j => (z j : UnitAddCircle)) (u i)) -
      ∫ x : UnitAddCircle, Automata.functionCube
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset)
        (fun j => (z j : UnitAddCircle)) x‖ ≤
          (2 + (s : ℝ) * 2 ^ a * Q) * epsilon := by
  have h := shiftedCellProduct_haar_error p u
    (Finset.univ : Finset (CubeVertex a × Fin s)) (fun _ => Q)
    (fun _ _ => hQ) (cellCubeTable table)
    (fun index _ v hv => norm_cellCubeTable_le_one table hbound index v hv)
    (cellCubeOffset offset z) hepsilon hdisc
  have hcount : (∑ _index : CubeVertex a × Fin s, (Q : ℝ)) =
      (s : ℝ) * 2 ^ a * Q := by
    simp only [CubeVertex, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  simp_rw [haarCellCube_eq_real_lifts, realCellCube_eq_circleCellProduct]
  simpa only [shiftedCellProduct, hcount] using h

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer. At fixed actual
offsets and draws, the original interval mean is replaced by the exact retained Haar cube
norm. -/
theorem interval_retained_cellCube_le_haar {a s Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) (table : Fin s → ℕ → ℂ)
    (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (x v : ℝ) (A : ℤ) (b : Fin a → ℤ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hdisc : ∀ I : ArcSet,
      |(L : ℝ)⁻¹ * ∑ n : Fin L,
        (if ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) -
          I.length| ≤ epsilon) :
    ‖intervalMean A L (complexCube
      (fun t => Automata.cellWindowProduct Q table offset (x + v * (t : ℝ))) b)‖ ≤
        cellCubeNorm Q table offset (fun j => ((v * (b j : ℝ) : ℝ) : UnitAddCircle)) +
          (2 + (s : ℝ) * 2 ^ a * Q) * epsilon := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [intervalMean_eq_uniform A hL]
  simp_rw [complexCube_linear_cellValues]
  have h := retained_cellCube_haar_error hQ table hbound offset (fun j => v * (b j : ℝ))
    (FiniteLaw.uniform (Fin L))
    (fun n => ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle)) hepsilon
    (fun I => by simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using hdisc I)
  have hn := norm_le_norm_add_norm_sub
    (∫ x : UnitAddCircle, Automata.functionCube
      (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset)
      (fun j => ((v * (b j : ℝ) : ℝ) : UnitAddCircle)) x)
    ((FiniteLaw.uniform (Fin L)).complex (fun n => Automata.functionCube
      (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset)
      (fun j => ((v * (b j : ℝ) : ℝ) : UnitAddCircle))
      ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle)))
  rw [norm_sub_rev] at hn
  unfold cellCubeNorm
  linarith

end GelfondSarnak.Local
