module

public import GelfondSarnak.Local.CubeInputShifts
public import GelfondSarnak.Local.ActualLowerTests

@[expose] public section

/-! # The complete lower datum at the actual original upper cube vertices -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Drawing Filter
open scoped BigOperators

/-- A lower-window label and height together with its actual admissible upper cube displacement. -/
structure CubeLowerWindow {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) where
  label : LocalLabel shape
  height : ℕ
  height_pos : 1 ≤ height
  height_le : height ≤ grid.lowerHeight label.2.1
  shift : ℕ → ℤ
  admissible : AdmissibleLeafShift fixed N shift

namespace CubeLowerWindow

variable {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
  {grid : LocalGrid fixed (localEpsilon fixed) N}

def IsRetained (window : CubeLowerWindow grid) : Prop :=
  window.label ∈ fixed.retained ∧ window.height = grid.retainedHeight

def IsDiscarded (window : CubeLowerWindow grid) : Prop :=
  window.label ∈ fixed.retained → window.height ≠ grid.retainedHeight

def start (window : CubeLowerWindow grid) (hs : 2 ≤ shape.degree)
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N) : ℤ :=
  shiftedTreePoint fixed hs grid datum (originalSampleInput fixed N v) window.shift

def modulus (window : CubeLowerWindow grid) : ℕ :=
  localBaseRadix fixed (localEpsilon fixed) N window.label.2.1 ^ window.height

def actualWindow (window : CubeLowerWindow grid) (hs : 2 ≤ shape.degree)
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N) (w : ℕ → ℝ) (t : ℤ) : ℂ :=
  digitWindow (shape.base window.label.2.1) (localBaseRadix fixed (localEpsilon fixed) N window.label.2.1) w
    ((datum.polynomial window.label).eval ((window.start hs datum v : ℝ) + (datum.step : ℝ) * (t : ℝ)) /
      window.modulus)

/-- The proof-bearing lower copy is built from the true cube point, rather than supplied as an
abstract admissible start. -/
def toLowerCopy (window : CubeLowerWindow grid) (hs : 2 ≤ shape.degree)
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N)
    (hbound : |(window.start hs datum v : ℝ)| ≤ 2 * N ^ (2 : ℕ)) :
    LowerWindowCopy grid datum (v 0) where
  label := window.label
  height := window.height
  height_pos := window.height_pos
  height_le := window.height_le
  start := window.start hs datum v
  start_bound := hbound
  start_mod := by
    have h := shiftedTreePoint_modEq fixed hs grid datum (originalSampleInput fixed N v)
      window.shift window.admissible.1
    simpa only [start, show (0 : ℕ) = (0 : OriginalInputIndex fixed).val from rfl, originalSampleInput_index] using h

/-- Paper: b:sp-lowform. The constructed copy reads exactly the original polynomial at the literal
cube point. -/
theorem toLowerCopy_actualWindow (window : CubeLowerWindow grid) (hs : 2 ≤ shape.degree)
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N)
    (hbound : |(window.start hs datum v : ℝ)| ≤ 2 * N ^ (2 : ℕ)) (w : ℕ → ℝ) (t : ℤ) :
    (window.toLowerCopy hs datum v hbound).actualWindow w t = window.actualWindow hs datum v w t := rfl

/-- Paper: b:sp-lowform. The exact all-zero reference window is an admissible actual cube label. -/
def reference (grid : LocalGrid fixed (localEpsilon fixed) N) : CubeLowerWindow grid where
  label := fixed.reference
  height := grid.retainedHeight
  height_pos := grid.retainedHeight_pos
  height_le := grid.retainedHeight_le
  shift := fun _ => 0
  admissible := admissibleLeafShift_zero fixed N

/-- Paper: b:sp-lowform. The reference label is retained at its prescribed exact height. -/
theorem reference_isRetained : (reference grid).IsRetained := ⟨fixed.reference_mem, rfl⟩

/-- Paper: b:sp-lowform. The all-zero reference start is exactly the original substituted input. -/
theorem reference_start (hs : 2 ≤ shape.degree) (datum : LocalDatum shape)
    (v : OriginalTreeSample fixed N) :
    (reference grid).start hs datum v = actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v) := by
  exact shiftedTreePoint_zero fixed hs grid datum _

end CubeLowerWindow

/-- The exact final copied product at the original upper cube vertices, with arbitrary signed
weights on every copy. -/
def cubeLowerProduct {shape : LocalShape} {fixed : LocalFixed shape} (hs : 2 ≤ shape.degree)
    {N : ℝ} {grid : LocalGrid fixed (localEpsilon fixed) N} (datum : LocalDatum shape)
    (v : OriginalTreeSample fixed N) {a r : ℕ}
    (retained : Fin r → CubeLowerWindow grid) (discarded : Fin a → CubeLowerWindow grid)
    (w : Fin r → ℕ → ℝ) (weight : Fin a → ℕ → ℝ) (t : ℤ) : ℂ :=
  (∏ j, (retained j).actualWindow hs datum v (w j) t) *
    ∏ j, (discarded j).actualWindow hs datum v (weight j) t

/-- The actual final offsets use the unshifted original reference input and the true copied cube
points. -/
def cubeLowerDatum {shape : LocalShape} {fixed : LocalFixed shape} (hs : 2 ≤ shape.degree)
    {N : ℝ} {grid : LocalGrid fixed (localEpsilon fixed) N} (datum : LocalDatum shape)
    (v : OriginalTreeSample fixed N) (slopes : LocalLabel shape → ℝ) {a r : ℕ}
    (retained : Fin r → CubeLowerWindow grid) (discarded : Fin a → CubeLowerWindow grid)
    (retainedRemainder : Fin r → Polynomial ℝ) (discardedRemainder : Fin a → Polynomial ℝ) :
    LowerAffineDatum a r where
  retainedOffsets j := ((datum.polynomial (retained j).label).eval ((retained j).start hs datum v : ℝ) -
    (datum.polynomial fixed.reference).eval (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v) : ℝ)) /
      grid.targetModulus
  retainedOrigin := (datum.polynomial fixed.reference).eval
    (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v) : ℝ) / grid.targetModulus
  retainedSlope := slopes fixed.reference / grid.targetModulus
  retainedResidual j t := (retainedRemainder j).eval (t : ℝ)
  discardedOffsets j := (datum.polynomial (discarded j).label).eval ((discarded j).start hs datum v : ℝ) /
    (discarded j).modulus
  discardedSlopes j := slopes (discarded j).label / (discarded j).modulus
  discardedResidual := discardedRemainder

/-- Paper: b:sp-lowform. The true reference coordinate of the constructed final datum has offset
exactly zero. -/
theorem cubeLowerDatum_reference_offset {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} {grid : LocalGrid fixed (localEpsilon fixed) N}
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N) (slopes : LocalLabel shape → ℝ)
    {a r : ℕ} (retained : Fin r → CubeLowerWindow grid) (discarded : Fin a → CubeLowerWindow grid)
    (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ)
    (j : Fin r) (hj : retained j = CubeLowerWindow.reference grid) :
    (cubeLowerDatum hs datum v slopes retained discarded rg dg).retainedOffsets j = 0 := by
  simp only [cubeLowerDatum, hj]
  rw [CubeLowerWindow.reference_start]
  simp only [CubeLowerWindow.reference, sub_self, zero_div]

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix. The original hypotheses construct the complete
valid lower datum for all actual upper cube vertices outside the same original bad event. -/
theorem eventually_originalCube_lowerData {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (count : ℕ) (data : LocalData shape count) (slopes : LocalSlopes shape count N),
      LocalAffineForm grid data slopes → LocalSlopeTests grid data slopes →
      (∀ index, 0 < data.mass index →
        (data.datum index).returnModulus ≤ N ^ (19 / 25 : ℝ) ∧ LocalRootTests grid (data.datum index)) →
      ∃ event : Finset (Fin count × Fin (localOuterLength N)),
        localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
        ∀ index : Fin count, 0 < data.mass index →
        ∀ v : OriginalTreeSample fixed N, (index, v 0) ∉ event →
        ∀ (a r : ℕ) (retained : Fin r → CubeLowerWindow grid) (discarded : Fin a → CubeLowerWindow grid),
          (∀ j, (retained j).IsRetained) → (∀ j, (discarded j).IsDiscarded) →
          ∃ (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ),
            let actual := cubeLowerDatum hs (data.datum index) v (slopes index (v 0)) retained discarded rg dg
            actual.Valid (localRadix fixed (localEpsilon fixed) N)
              (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
            ∀ (w : Fin r → ℕ → ℝ) (weight : Fin a → ℕ → ℝ),
              ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
                (cubeLowerProduct hs (data.datum index) v retained discarded w weight)‖ =
                lowerAffineQuantity (shape.base fixed.reference.2.1) (localRadix fixed (localEpsilon fixed) N)
                  (localInnerLength fixed (localEpsilon fixed) N) w
                  (fun j => shape.base (discarded j).label.2.1)
                  (fun j => localBaseRadix fixed (localEpsilon fixed) N (discarded j).label.2.1) weight actual := by
  filter_upwards [eventually_shiftedTreePoint_bound fixed hs] with N hbound
  intro grid count data slopes hform htests hroot
  have hQ : 1 ≤ localRadix fixed (localEpsilon fixed) N := by
    exact Nat.one_le_pow _ _ (by have := shape.base_ge_two fixed.reference.2.1; omega)
  obtain ⟨event, hmass, hgood⟩ := localTests_actual_lowerData grid data slopes hform htests hQ
  refine ⟨event, hmass, ?_⟩
  intro index hindex v hv a r retained discarded hretained hdiscarded
  have hb (window : CubeLowerWindow grid) : |(window.start hs (data.datum index) v : ℝ)| ≤ 2 * N ^ (2 : ℕ) :=
    hbound grid (data.datum index) (hroot index hindex).2 (hroot index hindex).1 v window.shift window.admissible
  let retainedCopy j := (retained j).toLowerCopy hs (data.datum index) v (hb (retained j))
  let discardedCopy j := (discarded j).toLowerCopy hs (data.datum index) v (hb (discarded j))
  obtain ⟨rg, dg, hvalid, heq⟩ := hgood index hindex (v 0) hv a r
    (actualTreeTranslation fixed hs grid (data.datum index) (originalSampleInput fixed N v))
    retainedCopy discardedCopy hretained hdiscarded
  exact ⟨rg, dg, hvalid, heq⟩

end GelfondSarnak.Local
