module

public import GelfondSarnak.Carry.Tree
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-!
# Real cube phases and their finite cell values

The real window phase on every cell is the finite carry phase, with the
fractional inputs supplying the initial carry state. Adding one cube
coordinate takes the difference of the two lower dimensional phases.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: b:lem-randomoffsets. The alternating phase of all shifted digit windows. -/
def realCubePhase {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ : ℝ) (x : Fin a → ℝ) : ℝ :=
  ∑ j, cubeSignedSum fun ω =>
    weightedDigitSum q (w j) (windowReadout Q (x₀ + ∑ i ∈ ω, x i + c j))

/-- Paper: b:lem-randomoffsets. A real window reads a valid residue. -/
theorem windowReadout_lt {Q : ℕ} (hQ : 0 < Q) (c : ℝ) : windowReadout Q c < Q := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  apply (Int.toNat_lt' hQ).2
  apply Int.floor_lt.2
  push_cast
  nlinarith [Int.fract_lt_one c]

/-- Paper: b:lem-randomoffsets. The bounded integer portions of the real offsets. -/
def windowOffsetResidues {s Q : ℕ} (hQ : 0 < Q) (c : Fin s → ℝ) : Fin s → Fin Q :=
  fun j => ⟨windowReadout Q (c j), windowReadout_lt hQ (c j)⟩

/-- Paper: b:lem-randomoffsets. Fractional coordinates determine all initial carries. -/
def fractionalCarryState {a s : ℕ} (Q : ℕ) (c : Fin s → ℝ) (v₀ : ℝ) (v : Fin a → ℝ)
    (hv₀ : 0 ≤ v₀ ∧ v₀ < 1) (hv : ∀ i, 0 ≤ v i ∧ v i < 1) : CarryState a s :=
  fun j ω => ⟨fractionalCarry v₀ v (Int.fract ((Q : ℝ) * c j)) ω,
    Nat.lt_succ_of_le (fractionalCarry_le hv₀ hv
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ω)⟩

/-- Paper: b:lem-randomoffsets. The real cube phase on a cell is exactly its finite carry phase. -/
theorem realCubePhase_cell {a s Q : ℕ} (hQ : 0 < Q) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (u : CarryInput a Q)
    (v₀ : ℝ) (v : Fin a → ℝ) (hv₀ : 0 ≤ v₀ ∧ v₀ < 1)
    (hv : ∀ i, 0 ≤ v i ∧ v i < 1) :
    realCubePhase q Q w c (((u.1.val : ℝ) + v₀) / Q)
      (fun i => (((u.2 i).val : ℝ) + v i) / Q) =
      carryBlockPhase q w u (windowOffsetResidues hQ c) (fractionalCarryState Q c v₀ v hv₀ hv) := by
  unfold realCubePhase carryBlockPhase
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg cubeSignedSum
  funext ω
  rw [windowReadout_cube_offset hQ _ _ v₀ v (c j) hv₀.1 (fun i => (hv i).1)]
  rfl

/-- Paper: b:lem-randomoffsets. The cellwise uniform average equals the finite carry correlation. -/
theorem finite_realCubePhase_cell {a s Q : ℕ} (hQ : 0 < Q) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (v₀ : ℝ) (v : Fin a → ℝ) (hv₀ : 0 ≤ v₀ ∧ v₀ < 1)
    (hv : ∀ i, 0 ≤ v i ∧ v i < 1) :
    ((Q ^ (a + 1) : ℕ) : ℂ)⁻¹ * ∑ u : CarryInput a Q,
      e (realCubePhase q Q w c (((u.1.val : ℝ) + v₀) / Q)
        (fun i => (((u.2 i).val : ℝ) + v i) / Q)) =
      finiteCarryCorrelation q w (windowOffsetResidues hQ c) (fractionalCarryState Q c v₀ v hv₀ hv) := by
  simp only [realCubePhase_cell hQ q w c _ v₀ v hv₀ hv, finiteCarryCorrelation]

/-- Paper: b:lem-randomoffsets. Every cube integrand has norm one. -/
theorem norm_e_realCubePhase {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ : ℝ) (x : Fin a → ℝ) :
    ‖e (realCubePhase q Q w c x₀ x)‖ = 1 := norm_e _

/-- Paper: b:lem-randomoffsets. A cube splits according to its first coordinate. -/
theorem cubeSignedSum_succ {a : ℕ} (f : CubeVertex (a + 1) → ℝ) :
    cubeSignedSum f =
      cubeSignedSum (fun ω : CubeVertex a => f (ω.image Fin.succ)) -
      cubeSignedSum (fun ω : CubeVertex a => f (insert 0 (ω.image Fin.succ))) := by
  classical
  have hzero : (0 : Fin (a + 1)) ∉ (Finset.univ : Finset (Fin a)).image Fin.succ := by simp
  have huniv : (Finset.univ : Finset (Fin (a + 1))) =
      insert 0 ((Finset.univ : Finset (Fin a)).image Fin.succ) := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  unfold cubeSignedSum
  rw [← Finset.powerset_univ (α := Fin (a + 1)), huniv,
    Finset.sum_powerset_insert hzero]
  simp only [Finset.powerset_image, Finset.powerset_univ]
  rw [Finset.sum_image, Finset.sum_image]
  · simp only [Finset.card_image_of_injective _ (Fin.succ_injective a)]
    have hz (ω : CubeVertex a) : (0 : Fin (a + 1)) ∉ ω.image Fin.succ := by simp
    simp_rw [Finset.card_insert_of_notMem (hz _), pow_succ]
    simp only [Finset.card_image_of_injective _ (Fin.succ_injective a),
      mul_neg_one, neg_mul, Finset.sum_neg_distrib]
    ring
  · exact (Finset.image_injective (Fin.succ_injective a)).injOn
  · exact (Finset.image_injective (Fin.succ_injective a)).injOn

/-- Paper: b:lem-randomoffsets. Adding one increment takes a difference of lower cube phases. -/
theorem realCubePhase_cons {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ t : ℝ) (x : Fin a → ℝ) :
    realCubePhase q Q w c x₀ (Fin.cons t x) =
      realCubePhase q Q w c x₀ x - realCubePhase q Q w c (x₀ + t) x := by
  classical
  unfold realCubePhase
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [cubeSignedSum_succ]
  congr 1 <;> apply congrArg cubeSignedSum <;> funext ω
  · congr 2
    rw [Finset.sum_image]
    · simp
    · exact (Fin.succ_injective a).injOn
  · congr 2
    rw [Finset.sum_insert (by simp), Finset.sum_image]
    · simp [add_assoc]
    · exact (Fin.succ_injective a).injOn

/-- Paper: b:lem-randomoffsets. Integer changes of the base point preserve the phase. -/
theorem realCubePhase_add_int {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ : ℝ) (x : Fin a → ℝ) (z : ℤ) :
    realCubePhase q Q w c (x₀ + z) x = realCubePhase q Q w c x₀ x := by
  unfold realCubePhase cubeSignedSum
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro ω hω
  dsimp only
  rw [show (x₀ + (z : ℝ)) + (∑ i ∈ ω, x i) + c j =
      (x₀ + (∑ i ∈ ω, x i) + c j) + z by ring, windowReadout_add_int]

/-- Paper: b:lem-randomoffsets. Window readout is measurable. -/
theorem measurable_windowReadout (Q : ℕ) : Measurable (windowReadout Q) := by
  exact (measurable_of_countable (fun z : ℤ => z.toNat)).comp
    ((measurable_const.mul measurable_fract).floor)

/-- Paper: b:lem-randomoffsets. The real cube phase is jointly measurable. -/
theorem measurable_realCubePhase {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) : Measurable (fun y : ℝ × (Fin a → ℝ) => realCubePhase q Q w c y.1 y.2) := by
  unfold realCubePhase cubeSignedSum
  apply Finset.measurable_sum
  intro j hj
  apply Finset.measurable_sum
  intro ω hω
  apply Measurable.const_mul
  exact (measurable_of_countable (weightedDigitSum q (w j))).comp
    ((measurable_windowReadout Q).comp
      ((measurable_fst.add (Finset.measurable_sum _ fun i hi =>
        (measurable_pi_apply i).comp measurable_snd)).add_const (c j)))

/-- Paper: b:lem-randomoffsets. The complex cube integrand is jointly measurable. -/
theorem measurable_e_realCubePhase {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) : Measurable (fun y : ℝ × (Fin a → ℝ) => e (realCubePhase q Q w c y.1 y.2)) := by
  exact (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp
    (measurable_realCubePhase q Q w c)

/-- Paper: b:lem-randomoffsets. Integer changes in every cube input preserve the phase. -/
theorem realCubePhase_add_ints {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ : ℝ) (x : Fin a → ℝ) (z₀ : ℤ) (z : Fin a → ℤ) :
    realCubePhase q Q w c (x₀ + z₀) (fun i => x i + z i) = realCubePhase q Q w c x₀ x := by
  unfold realCubePhase cubeSignedSum
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro ω hω
  dsimp only
  rw [Finset.sum_add_distrib]
  have heq : (x₀ + (z₀ : ℝ)) + ((∑ i ∈ ω, x i) + ∑ i ∈ ω, (z i : ℝ)) + c j =
      (x₀ + (∑ i ∈ ω, x i) + c j) + ((z₀ + ∑ i ∈ ω, z i : ℤ) : ℝ) := by
    push_cast
    ring
  rw [heq, windowReadout_add_int]

/-- Paper: b:lem-randomoffsets. A translated real coordinate is its shifted cell coordinate plus an
integer. -/
theorem translate_cell_decomposition {Q : ℕ} (hQ : 0 < Q) (v : ℝ) (u : Fin Q) :
    v + (u.val : ℝ) / Q =
      (((u + (⟨windowReadout Q v, windowReadout_lt hQ v⟩ : Fin Q)).val : ℝ) +
        Int.fract ((Q : ℝ) * v)) / Q +
      ((⌊v⌋ + (((u.val + windowReadout Q v) / Q : ℕ) : ℤ) : ℤ) : ℝ) := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hdecomp := real_offset_decomposition hQ v
  have hmod : (((u.val + windowReadout Q v) % Q : ℕ) : ℝ) +
      (Q : ℝ) * ((u.val + windowReadout Q v) / Q : ℕ) =
      (u.val : ℝ) + windowReadout Q v := by
    exact_mod_cast Nat.mod_add_div (u.val + windowReadout Q v) Q
  simp only [Fin.val_add, Int.cast_add, Int.cast_natCast]
  field_simp at hdecomp ⊢
  nlinarith

/-- Paper: b:lem-randomoffsets. Cyclic translation permutes all finite cube inputs. -/
def carryInputTranslateEquiv {a Q : ℕ} (hQ : 0 < Q) (D : CarryInput a Q) :
    CarryInput a Q ≃ CarryInput a Q := by
  letI : NeZero Q := ⟨hQ.ne'⟩
  exact Equiv.prodCongr (Equiv.addRight D.1) (Equiv.piCongrRight fun i => Equiv.addRight (D.2 i))

/-- Paper: b:lem-randomoffsets. Arbitrary real base points admit the same exact finite translate
average. -/
theorem finite_realCubePhase_translates {a s Q : ℕ} (hQ : 0 < Q) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (v₀ : ℝ) (v : Fin a → ℝ) :
    ((Q ^ (a + 1) : ℕ) : ℂ)⁻¹ * ∑ u : CarryInput a Q,
      e (realCubePhase q Q w c (v₀ + (u.1.val : ℝ) / Q)
        (fun i => v i + ((u.2 i).val : ℝ) / Q)) =
      finiteCarryCorrelation q w (windowOffsetResidues hQ c)
        (fractionalCarryState Q c (Int.fract ((Q : ℝ) * v₀))
          (fun i => Int.fract ((Q : ℝ) * v i))
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          (fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)) := by
  let D : CarryInput a Q :=
    (⟨windowReadout Q v₀, windowReadout_lt hQ v₀⟩,
      fun i => ⟨windowReadout Q (v i), windowReadout_lt hQ (v i)⟩)
  let ρ₀ := Int.fract ((Q : ℝ) * v₀)
  let ρ := fun i => Int.fract ((Q : ℝ) * v i)
  have heq (u : CarryInput a Q) :
      realCubePhase q Q w c (v₀ + (u.1.val : ℝ) / Q)
        (fun i => v i + ((u.2 i).val : ℝ) / Q) =
      realCubePhase q Q w c
        ((((carryInputTranslateEquiv hQ D u).1.val : ℝ) + ρ₀) / Q)
        (fun i => ((((carryInputTranslateEquiv hQ D u).2 i).val : ℝ) + ρ i) / Q) := by
    simp_rw [translate_cell_decomposition hQ]
    exact realCubePhase_add_ints q Q w c _ _ _ _
  simp_rw [heq]
  rw [(carryInputTranslateEquiv hQ D).sum_comp
    (fun u => e (realCubePhase q Q w c (((u.1.val : ℝ) + ρ₀) / Q)
      (fun i => (((u.2 i).val : ℝ) + ρ i) / Q)))]
  exact finite_realCubePhase_cell hQ q w c ρ₀ ρ
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)

end GelfondSarnak
