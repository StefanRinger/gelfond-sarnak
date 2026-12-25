module

public import GelfondSarnak.Carry.CellPhase
public import GelfondSarnak.Carry.HaarTools
public import GelfondSarnak.Foundation.CircleMeasure

@[expose] public section

/-!
# Digit windows on Haar groups

Both groups in the paper map additively to the unit circle: the circle
itself by the identity and the `Q`-point grid by `ZMod.toAddCircle`.
Using the representative in `[0,1)` makes the common cube phase concrete.
-/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate

/-- Paper: `b:lem-randomoffsets`, the canonical real representative of a circle point. -/
def circleRepresentative (x : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 x

@[simp] theorem coe_circleRepresentative (x : UnitAddCircle) :
    (circleRepresentative x : UnitAddCircle) = x := AddCircle.coe_equivIco

@[simp] theorem circleRepresentative_coe (x : ℝ) :
    circleRepresentative (x : UnitAddCircle) = Int.fract x := by
  simpa only [circleRepresentative, div_one, mul_one] using
    (AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) x)

theorem measurable_circleRepresentative : Measurable circleRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem circleRepresentative_of_coe_eq (x : UnitAddCircle) (y : ℝ)
    (h : x = (y : UnitAddCircle)) : circleRepresentative x = Int.fract y := by
  rw [h, circleRepresentative_coe]

theorem realCubePhase_fract_base {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ : ℝ) (x : Fin a → ℝ) :
    realCubePhase q Q w c (Int.fract x₀) x = realCubePhase q Q w c x₀ x := by
  have h := realCubePhase_add_int q Q w c (Int.fract x₀) x ⌊x₀⌋
  simpa only [Int.fract_add_floor] using h.symm

theorem realCubePhase_fract_inputs {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ : ℝ) (x : Fin a → ℝ) :
    realCubePhase q Q w c (Int.fract x₀) (fun i => Int.fract (x i)) =
      realCubePhase q Q w c x₀ x := by
  have h := realCubePhase_add_ints q Q w c (Int.fract x₀)
    (fun i => Int.fract (x i)) ⌊x₀⌋ (fun i => ⌊x i⌋)
  simpa only [Int.fract_add_floor] using h.symm

/-- Paper: `b:lem-randomoffsets`, the concrete cube phase for either circle or finite-grid inputs.
-/
def haarCubePhase {G : Type*} [AddCommGroup G] {a s : ℕ}
    (ι : G →+ UnitAddCircle) (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ : G) (x : Fin a → G) : ℝ :=
  realCubePhase q Q w c (circleRepresentative (ι x₀))
    (fun i => circleRepresentative (ι (x i)))

/-- Paper: `b:lem-randomoffsets`, the Haar-group phase agrees with any real lifts of its inputs. -/
theorem haarCubePhase_eq_real {G : Type*} [AddCommGroup G] {a s : ℕ}
    (ι : G →+ UnitAddCircle) (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ : G) (x : Fin a → G) (y₀ : ℝ) (y : Fin a → ℝ)
    (h₀ : ι x₀ = (y₀ : UnitAddCircle)) (h : ∀ i, ι (x i) = (y i : UnitAddCircle)) :
    haarCubePhase ι q Q w c x₀ x = realCubePhase q Q w c y₀ y := by
  unfold haarCubePhase
  simp_rw [h₀, h, circleRepresentative_coe]
  exact realCubePhase_fract_inputs q Q w c y₀ y

/-- Paper: `b:lem-randomoffsets`, the group cube splits into a product and its translated conjugate.
-/
theorem haarCubePhase_cons {G : Type*} [AddCommGroup G] {a s : ℕ}
    (ι : G →+ UnitAddCircle) (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ t : G) (x : Fin a → G) :
    haarCubePhase ι q Q w c x₀ (Fin.cons t x) =
      haarCubePhase ι q Q w c x₀ x - haarCubePhase ι q Q w c (x₀ + t) x := by
  have hcons : (fun i : Fin (a + 1) => circleRepresentative (ι ((Fin.cons t x : Fin (a + 1) → G) i))) =
      Fin.cons (circleRepresentative (ι t)) (fun i => circleRepresentative (ι (x i))) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  unfold haarCubePhase
  rw [hcons, realCubePhase_cons]
  congr 1
  have hsum : ι (x₀ + t) =
      ((circleRepresentative (ι x₀) + circleRepresentative (ι t) : ℝ) : UnitAddCircle) := by
    rw [map_add, AddCircle.coe_add, coe_circleRepresentative, coe_circleRepresentative]
  rw [circleRepresentative_of_coe_eq _ _ hsum]
  exact (realCubePhase_fract_base q Q w c _ _).symm

/-- Paper: `b:lem-randomoffsets`, the complex version of the cube splitting identity. -/
theorem e_haarCubePhase_cons {G : Type*} [AddCommGroup G] {a s : ℕ}
    (ι : G →+ UnitAddCircle) (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ t : G) (x : Fin a → G) :
    e (haarCubePhase ι q Q w c x₀ (Fin.cons t x)) =
      e (haarCubePhase ι q Q w c x₀ x) * conj (e (haarCubePhase ι q Q w c (x₀ + t) x)) := by
  rw [haarCubePhase_cons, sub_eq_add_neg, e_add, e_neg]

/-- Paper: `b:lem-randomoffsets`, measurability on both Haar input groups. -/
theorem measurable_haarCubePhase {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    {a s : ℕ} (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) :
    Measurable (fun p : G × (Fin a → G) => haarCubePhase ι q Q w c p.1 p.2) := by
  have hbase : Measurable (fun p : G × (Fin a → G) => circleRepresentative (ι p.1)) :=
    (measurable_circleRepresentative.comp hι).comp measurable_fst
  have hinc (i : Fin a) : Measurable (fun p : G × (Fin a → G) =>
      circleRepresentative (ι (p.2 i))) :=
    (measurable_circleRepresentative.comp hι).comp ((measurable_pi_apply i).comp measurable_snd)
  unfold haarCubePhase realCubePhase cubeSignedSum
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro ω _
  apply Measurable.const_mul
  exact (measurable_of_countable (weightedDigitSum q (w j))).comp
    ((measurable_windowReadout Q).comp
      ((hbase.add (Finset.measurable_sum _ fun i _ => hinc i)).add_const (c j)))

theorem measurable_e_haarCubePhase {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    {a s : ℕ} (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) :
    Measurable (fun p : G × (Fin a → G) => e (haarCubePhase ι q Q w c p.1 p.2)) := by
  exact (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp
    (measurable_haarCubePhase ι hι q Q w c)

/-- Paper: `b:lem-randomoffsets`, measurable coordinates give a measurable cube phase. -/
theorem measurable_e_haarCubePhase_of_coords {Ω G : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [MeasurableSpace G] {a s : ℕ}
    (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (x₀ : Ω → G) (x : Ω → Fin a → G) (hx₀ : Measurable x₀)
    (hx : ∀ i, Measurable (fun p => x p i)) :
    Measurable (fun p => e (haarCubePhase ι q Q w c (x₀ p) (x p))) := by
  apply (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp
  have hbase := (measurable_circleRepresentative.comp hι).comp hx₀
  have hinc (i : Fin a) := (measurable_circleRepresentative.comp hι).comp (hx i)
  unfold haarCubePhase realCubePhase cubeSignedSum
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro ω _
  apply Measurable.const_mul
  exact (measurable_of_countable (weightedDigitSum q (w j))).comp
    ((measurable_windowReadout Q).comp
      ((hbase.add (Finset.measurable_sum _ fun i _ => hinc i)).add_const (c j)))

/-- Paper: `b:lem-randomoffsets`, a finite translation is the corresponding real grid shift. -/
theorem haarCubePhase_grid_translate {G : Type*} [AddCommGroup G] {a s Q : ℕ}
    (ι : G →+ UnitAddCircle) (q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (x₀ : G) (x : Fin a → G) (u : CarryInput a Q) :
    haarCubePhase ι q Q w c (shift u.1 + x₀) (fun i => shift (u.2 i) + x i) =
      realCubePhase q Q w c (circleRepresentative (ι x₀) + (u.1.val : ℝ) / Q)
        (fun i => circleRepresentative (ι (x i)) + ((u.2 i).val : ℝ) / Q) := by
  apply haarCubePhase_eq_real
  · rw [map_add, hshift, AddCircle.coe_add, coe_circleRepresentative]
    exact add_comm _ _
  · intro i
    rw [map_add, hshift, AddCircle.coe_add, coe_circleRepresentative]
    exact add_comm _ _

/-- Paper: `b:lem-randomoffsets`, every Haar input admits the exact finite carry average. -/
theorem finite_haarCubePhase_translates {G : Type*} [AddCommGroup G] {a s Q : ℕ}
    (hQ : 0 < Q) (ι : G →+ UnitAddCircle) (q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (x₀ : G) (x : Fin a → G) :
    ((Q ^ (a + 1) : ℕ) : ℂ)⁻¹ * ∑ u : CarryInput a Q,
      e (haarCubePhase ι q Q w c (shift u.1 + x₀) (fun i => shift (u.2 i) + x i)) =
      finiteCarryCorrelation q w (windowOffsetResidues hQ c)
        (fractionalCarryState Q c
          (Int.fract ((Q : ℝ) * circleRepresentative (ι x₀)))
          (fun i => Int.fract ((Q : ℝ) * circleRepresentative (ι (x i))))
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          (fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)) := by
  simp_rw [haarCubePhase_grid_translate ι q w c shift hshift]
  exact finite_realCubePhase_translates hQ q w c _ _

end GelfondSarnak
