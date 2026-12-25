module

public import GelfondSarnak.Carry.WindowModels

@[expose] public section

/-!
# From finite carry rows to Haar window correlations

The proof applies to both Haar groups in the paper. Its finite input
is an estimate for every incoming carry state, which is exactly what
the low-to-high operator argument supplies.
-/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate

local instance measurableAdd_prod {A B : Type*} [Add A] [Add B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableAdd A] [MeasurableAdd B] :
    MeasurableAdd (A × B) where
  measurable_const_add c := (measurable_fst.const_add c.1).prodMk (measurable_snd.const_add c.2)
  measurable_add_const c := (measurable_fst.add_const c.1).prodMk (measurable_snd.add_const c.2)

/-- Paper: `b:lem-randomoffsets`, the norm-averaged lower cube denoted by `A(c)` in the paper. -/
def haarWindowCorrelation {G : Type*} [AddCommGroup G] [MeasurableSpace G] {s : ℕ}
    (μ : Measure G) (ι : G →+ UnitAddCircle) (q Q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (n : ℕ) : ℝ :=
  ∫ z : Fin n → G, ‖∫ x, e (haarCubePhase ι q Q w c x z) ∂μ‖
    ∂(Measure.pi fun _ : Fin n => μ)

theorem haarWindowCorrelation_nonneg {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    {s : ℕ} (μ : Measure G) (ι : G →+ UnitAddCircle) (q Q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (n : ℕ) :
    0 ≤ haarWindowCorrelation μ ι q Q w c n := integral_nonneg fun _ => norm_nonneg _

/-- Paper: `b:lem-randomoffsets`, the cube after the Cauchy--Schwarz step. -/
def doubledHaarCube {G : Type*} [AddCommGroup G] {n s : ℕ}
    (ι : G →+ UnitAddCircle) (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (p : (Fin n → G) × (G × G)) : ℂ :=
  e (haarCubePhase ι q Q w c p.2.1 (Fin.cons p.2.2 p.1 : Fin (n + 1) → G))

theorem measurable_doubledHaarCube {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    {n s : ℕ} (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) :
    Measurable (doubledHaarCube (n := n) ι q Q w c) := by
  unfold doubledHaarCube
  apply measurable_e_haarCubePhase_of_coords (Ω := (Fin n → G) × (G × G)) (a := n + 1) ι hι q Q w c
    (fun p => p.2.1) (fun p => (Fin.cons p.2.2 p.1 : Fin (n + 1) → G))
  · exact measurable_fst.comp measurable_snd
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_snd.comp measurable_snd
    · exact (measurable_pi_apply j).comp measurable_fst

theorem norm_doubledHaarCube {G : Type*} [AddCommGroup G] {n s : ℕ}
    (ι : G →+ UnitAddCircle) (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (p : (Fin n → G) × (G × G)) : ‖doubledHaarCube ι q Q w c p‖ = 1 := norm_e _

/-- Paper: `b:lem-randomoffsets`, the Cauchy--Schwarz majorization by the full cube integral. -/
theorem haarWindowCorrelation_sq_le {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd G] {n s : ℕ} (μ : Measure G) [IsProbabilityMeasure μ]
    [IsAddLeftInvariant μ] (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) :
    haarWindowCorrelation μ ι q Q w c n ^ 2 ≤
      (∫ p, doubledHaarCube (n := n) ι q Q w c p
        ∂((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ))).re := by
  let ν := Measure.pi fun _ : Fin n => μ
  have hF := measurable_doubledHaarCube (n := n) ι hι q Q w c
  have hFi : Integrable (doubledHaarCube (n := n) ι q Q w c) (ν.prod (μ.prod μ)) :=
    Integrable.of_bound hF.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => (norm_doubledHaarCube ι q Q w c p).le)
  have hsection (z : Fin n → G) :
      Integrable (fun p : G × G => doubledHaarCube ι q Q w c (z, p)) (μ.prod μ) :=
    Integrable.of_bound (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => (norm_doubledHaarCube ι q Q w c (z, p)).le)
  have heq : (∫ p, doubledHaarCube (n := n) ι q Q w c p ∂(ν.prod (μ.prod μ))) =
      ∫ z, ∫ x, ∫ t,
        e (haarCubePhase ι q Q w c x z) * conj (e (haarCubePhase ι q Q w c (x + t) z))
        ∂μ ∂μ ∂ν := by
    rw [integral_prod _ hFi]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    dsimp only
    rw [integral_prod _ (hsection z)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    exact e_haarCubePhase_cons ι q Q w c x t z
  rw [show ((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ)) = ν.prod (μ.prod μ) from rfl, heq]
  exact sq_mean_norm_le_haar_correlation ν μ
    (fun z x => e (haarCubePhase ι q Q w c x z))
    (measurable_e_haarCubePhase_of_coords ι hι q Q w c
      (fun p : (Fin n → G) × G => p.2) (fun p => p.1)
      measurable_snd (fun i => (measurable_pi_apply i).comp measurable_fst))
    (fun _ _ => (norm_e _).le)

/-- Paper: `b:lem-randomoffsets`, finite translations in the doubled-cube coordinate order. -/
def doubledCubeGridShift {G : Type*} {n Q : ℕ} (shift : Fin Q → G)
    (u : CarryInput (n + 1) Q) : (Fin n → G) × (G × G) :=
  ((fun i => shift (u.2 i.succ)), (shift u.1, shift (u.2 0)))

/-- Paper: `b:lem-randomoffsets`, the full Haar-to-carry bridge, uniform over incoming states. -/
theorem haarWindowCorrelation_le_of_finiteCarryBound {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] {n s Q : ℕ}
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (hQ : 0 < Q) (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (B : ℝ) (hB : 0 ≤ B)
    (hcarry : ∀ r : CarryState (n + 1) s,
      Real.sqrt ‖finiteCarryCorrelation q w (windowOffsetResidues hQ c) r‖ ≤ B) :
    haarWindowCorrelation μ ι q Q w c n ≤ B := by
  let ν := (Measure.pi fun _ : Fin n => μ).prod (μ.prod μ)
  let F := doubledHaarCube (n := n) ι q Q w c
  have hFm : Measurable F := measurable_doubledHaarCube (n := n) ι hι q Q w c
  have hFi : Integrable F ν := Integrable.of_bound hFm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => (norm_doubledHaarCube ι q Q w c p).le)
  letI : Nonempty (CarryInput (n + 1) Q) :=
    ⟨(⟨0, hQ⟩, fun _ => ⟨0, hQ⟩)⟩
  have htranslate (p : (Fin n → G) × (G × G)) :
      ‖(Fintype.card (CarryInput (n + 1) Q) : ℂ)⁻¹ *
        ∑ u : CarryInput (n + 1) Q, F (doubledCubeGridShift shift u + p)‖ ≤ B ^ 2 := by
    have heq (u : CarryInput (n + 1) Q) :
        F (doubledCubeGridShift shift u + p) =
          e (haarCubePhase ι q Q w c (shift u.1 + p.2.1)
            (fun i => shift (u.2 i) + (Fin.cons p.2.2 p.1 : Fin (n + 1) → G) i)) := by
      dsimp [F, doubledHaarCube, doubledCubeGridShift]
      congr 2
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp_rw [heq]
    rw [card_carryInput, finite_haarCubePhase_translates hQ ι q w c shift hshift]
    exact (Real.sqrt_le_iff.1 (hcarry _)).2
  have hnorm := norm_haar_integral_le_of_uniform_translate ν F hFi
    (doubledCubeGridShift shift) (B ^ 2) htranslate
  have hcs := haarWindowCorrelation_sq_le (n := n) μ ι hι q Q w c
  have hsquare : haarWindowCorrelation μ ι q Q w c n ^ 2 ≤ B ^ 2 :=
    (hcs.trans (Complex.re_le_norm _)).trans hnorm
  nlinarith [haarWindowCorrelation_nonneg μ ι q Q w c n]

end GelfondSarnak
