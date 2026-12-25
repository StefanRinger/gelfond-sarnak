module

public import GelfondSarnak.Local.AffineOriginalInputs

@[expose] public section

/-! # Complete lower affine data for the original separate degree-one cube -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Drawing Filter
open scoped BigOperators

/-- An original lower window with its literal affine cube displacement. -/
structure AffineLowerWindow {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) where
  label : LocalLabel shape
  height : ℕ
  height_pos : 1 ≤ height
  height_le : height ≤ grid.lowerHeight label.2.1
  shift : ℤ
  shift_bound : |(shift : ℝ)| ≤ localOuterLength N

namespace AffineLowerWindow

variable {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
  {grid : LocalGrid fixed (localEpsilon fixed) N}

def IsRetained (window : AffineLowerWindow grid) : Prop :=
  window.label ∈ fixed.retained ∧ window.height = grid.retainedHeight

def IsDiscarded (window : AffineLowerWindow grid) : Prop :=
  window.label ∈ fixed.retained → window.height ≠ grid.retainedHeight

def start (window : AffineLowerWindow grid) (x : Fin (localOuterLength N)) : ℤ :=
  (x.val : ℤ) + window.shift

def modulus (window : AffineLowerWindow grid) : ℕ :=
  localBaseRadix fixed (localEpsilon fixed) N window.label.2.1 ^ window.height

def actualWindow (window : AffineLowerWindow grid) (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) (w : ℕ → ℝ) (t : ℤ) : ℂ :=
  digitWindow (shape.base window.label.2.1) (localBaseRadix fixed (localEpsilon fixed) N window.label.2.1) w
    ((datum.polynomial window.label).eval ((window.start x : ℝ) + (datum.step : ℝ) * (t : ℝ)) /
      window.modulus)

def toLowerCopy (window : AffineLowerWindow grid) (datum : LocalDatum shape)
    (hR : datum.returnModulus = 1) (x : Fin (localOuterLength N)) : LowerWindowCopy grid datum x :=
  affineOriginalLowerCopy grid datum hR x window.label window.height window.height_pos
    window.height_le window.shift window.shift_bound

/-- Paper: b:sp-lowform. The constructed affine copy has exactly the original shifted polynomial
window. -/
theorem toLowerCopy_actualWindow (window : AffineLowerWindow grid) (datum : LocalDatum shape)
    (hR : datum.returnModulus = 1) (x : Fin (localOuterLength N)) (w : ℕ → ℝ) (t : ℤ) :
    (window.toLowerCopy datum hR x).actualWindow w t = window.actualWindow datum x w t := rfl

/-- The all-zero affine reference copy retains its exact original label and height. -/
def reference (grid : LocalGrid fixed (localEpsilon fixed) N) : AffineLowerWindow grid where
  label := fixed.reference
  height := grid.retainedHeight
  height_pos := grid.retainedHeight_pos
  height_le := grid.retainedHeight_le
  shift := 0
  shift_bound := by simpa using Nat.cast_nonneg (localOuterLength N)

/-- Paper: b:sp-lowform. The original affine reference copy is retained. -/
theorem reference_isRetained : (reference grid).IsRetained := ⟨fixed.reference_mem, rfl⟩

/-- Paper: b:sp-iteration, b:sp-lowform. An actual affine cube mask constructs an original lower
window using its literal signed draw sum. -/
def ofCube {a B : ℕ} (label : LocalLabel shape) (height : ℕ)
    (hheight : 1 ≤ height) (hmax : height ≤ grid.lowerHeight label.2.1)
    (mask : Finset (Fin a)) (draws : Fin a → Fin B × Fin B)
    (hbudget : a * B ≤ localOuterLength N) : AffineLowerWindow grid where
  label := label
  height := height
  height_pos := hheight
  height_le := hmax
  shift := cubePairShiftInt mask draws
  shift_bound := cubePairShiftInt_abs_le_length mask draws hbudget

end AffineLowerWindow

/-- The exact final copied affine product, with arbitrary independently signed digit weights. -/
def affineLowerProduct {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    {grid : LocalGrid fixed (localEpsilon fixed) N} (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) {a r : ℕ}
    (retained : Fin r → AffineLowerWindow grid) (discarded : Fin a → AffineLowerWindow grid)
    (w : Fin r → ℕ → ℝ) (weight : Fin a → ℕ → ℝ) (t : ℤ) : ℂ :=
  (∏ j, (retained j).actualWindow datum x (w j) t) *
    ∏ j, (discarded j).actualWindow datum x (weight j) t

/-- The actual affine offsets have original unshifted reference `x` and original copied starts
`x+rσ`. -/
def affineLowerDatum {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    {grid : LocalGrid fixed (localEpsilon fixed) N} (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) (slopes : LocalLabel shape → ℝ) {a r : ℕ}
    (retained : Fin r → AffineLowerWindow grid) (discarded : Fin a → AffineLowerWindow grid)
    (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ) : LowerAffineDatum a r where
  retainedOffsets j := ((datum.polynomial (retained j).label).eval ((retained j).start x : ℝ) -
    (datum.polynomial fixed.reference).eval (x.val : ℝ)) / grid.targetModulus
  retainedOrigin := (datum.polynomial fixed.reference).eval (x.val : ℝ) / grid.targetModulus
  retainedSlope := slopes fixed.reference / grid.targetModulus
  retainedResidual j t := (rg j).eval (t : ℝ)
  discardedOffsets j := (datum.polynomial (discarded j).label).eval ((discarded j).start x : ℝ) /
    (discarded j).modulus
  discardedSlopes j := slopes (discarded j).label / (discarded j).modulus
  discardedResidual := dg

/-- Paper: b:sp-lowform. The actual all-zero affine reference has offset exactly zero. -/
theorem affineLowerDatum_reference_offset {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {grid : LocalGrid fixed (localEpsilon fixed) N} (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) (slopes : LocalLabel shape → ℝ) {a r : ℕ}
    (retained : Fin r → AffineLowerWindow grid) (discarded : Fin a → AffineLowerWindow grid)
    (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ) (j : Fin r)
    (hj : retained j = AffineLowerWindow.reference grid) :
    (affineLowerDatum datum x slopes retained discarded rg dg).retainedOffsets j = 0 := by
  simp [affineLowerDatum, hj, AffineLowerWindow.reference, AffineLowerWindow.start]

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix. The actual degree-one branch constructs a complete
valid lower datum outside the original bad event, simultaneously for all actual copied windows and
all later signed digit weights. The starts are exactly `x+rσ`, the reference is the original `x`,
and `R₀=1` is derived from the original root test. -/
theorem originalAffine_lowerData {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes) (htests : LocalSlopeTests grid data slopes)
    (hroot : ∀ index, 0 < data.mass index → LocalRootTests grid (data.datum index)) :
    ∃ event : Finset (Fin count × Fin (localOuterLength N)),
      localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
      ∀ index : Fin count, 0 < data.mass index →
      ∀ x : Fin (localOuterLength N), (index, x) ∉ event →
      ∀ (a r : ℕ) (retained : Fin r → AffineLowerWindow grid) (discarded : Fin a → AffineLowerWindow grid),
        (∀ j, (retained j).IsRetained) → (∀ j, (discarded j).IsDiscarded) →
        ∃ (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ),
          let actual := affineLowerDatum (data.datum index) x (slopes index x) retained discarded rg dg
          actual.Valid (localRadix fixed (localEpsilon fixed) N)
            (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
          ∀ (w : Fin r → ℕ → ℝ) (weight : Fin a → ℕ → ℝ),
            ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
              (affineLowerProduct (data.datum index) x retained discarded w weight)‖ =
              lowerAffineQuantity (shape.base fixed.reference.2.1) (localRadix fixed (localEpsilon fixed) N)
                (localInnerLength fixed (localEpsilon fixed) N) w
                (fun j => shape.base (discarded j).label.2.1)
                (fun j => localBaseRadix fixed (localEpsilon fixed) N (discarded j).label.2.1) weight actual := by
  have hQ : 1 ≤ localRadix fixed (localEpsilon fixed) N :=
    Nat.one_le_pow _ _ (by have := shape.base_ge_two fixed.reference.2.1; omega)
  obtain ⟨event, hmass, hgood⟩ := localTests_actual_lowerData grid data slopes hform htests hQ
  refine ⟨event, hmass, ?_⟩
  intro index hindex x hx a r retained discarded hretained hdiscarded
  have hr := hroot index hindex
  rw [LocalRootTests, if_pos hs] at hr
  let retainedCopy j := (retained j).toLowerCopy (data.datum index) hr.1 x
  let discardedCopy j := (discarded j).toLowerCopy (data.datum index) hr.1 x
  obtain ⟨rg, dg, hvalid, heq⟩ := hgood index hindex x hx a r (x.val : ℤ)
    retainedCopy discardedCopy hretained hdiscarded
  exact ⟨rg, dg, hvalid, heq⟩

end GelfondSarnak.Local
