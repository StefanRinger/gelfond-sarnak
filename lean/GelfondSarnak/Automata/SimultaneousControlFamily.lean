import GelfondSarnak.Automata.SimultaneousControlGeometry

/-!
# The literal finite common control family

The index type includes every progression index, selected subcube,
active/flat choice and comparison side. Its numbers are actual natural
floors and carry-box integers. All variable word lengths and all incoming
carries are handled by the single threshold proved for the geometry.
Duplicate numerical choices are then removed before operator weighting.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame.ControlGeometry

noncomputable section
open Classical

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} {F : ResetFrame M} {a : ℕ} {epsilon : ℝ}
  (geometry : F.ControlGeometry a epsilon)

/-- Every literal color-control choice, before removal of duplicates. -/
abbrev ImageChoice :=
  Σ edge : F.OrientedColorEdge epsilon,
    Fin q × F.transitionGroup ×
      {p : Fin (geometry.count edge + 1) // a ≤ p.val} ×
        CubeVertex a × Bool × Bool

/-- Every literal carry-control choice, before removal of duplicates.
The final Boolean selects digit zero or the specified digit. -/
abbrev CarryChoice (_geometry : F.ControlGeometry a epsilon) :=
  Fin q × F.transitionGroup × Bool × Bool

/-- The actual finite witness index for the complete common family. -/
abbrev Choice := geometry.ImageChoice ⊕ geometry.CarryChoice

/-- The literal selection of a carry comparison and its flat pair. -/
def carryChoice (digit : Fin q) (sigma : F.transitionGroup) (flat side : Bool) :
    geometry.CarryChoice := (digit, sigma, flat, side)

/-- The edge of a literal image choice. -/
def imageEdge (c : geometry.ImageChoice) := c.1

/-- The specified digit of a literal image choice. -/
def imageDigit (c : geometry.ImageChoice) := c.2.1

/-- The loop label of a literal image choice. -/
def imageLoopLabel (c : geometry.ImageChoice) := c.2.2.1

/-- The progression index, with its actual admissibility proof. -/
def imageIndex (c : geometry.ImageChoice) := c.2.2.2.1

/-- The selected active subcube. -/
def imageSelection (c : geometry.ImageChoice) := c.2.2.2.2.1

/-- Whether all active increments are replaced by zero. -/
def imageFlat (c : geometry.ImageChoice) := c.2.2.2.2.2.1

/-- Which of the two literal image control words is used. -/
def imageSide (c : geometry.ImageChoice) := c.2.2.2.2.2.2

/-- The literal selection of a progression comparison and its flat pair. -/
def imageChoice (edge : F.OrientedColorEdge epsilon) (digit : Fin q)
    (sigma : F.transitionGroup) (p : Fin (geometry.count edge + 1)) (hp : a ≤ p.val)
    (selection : CubeVertex a) (flat side : Bool) : geometry.ImageChoice :=
  ⟨edge, digit, sigma, ⟨p, hp⟩, selection, flat, side⟩

/-- The actual start point for a selected subcube. -/
def imageStart (c : geometry.ImageChoice) : ℝ :=
  geometry.start (geometry.imageEdge c) +
    (((geometry.imageIndex c).val.val - (geometry.imageSelection c).card : ℕ) : ℝ) *
      geometry.step (geometry.imageEdge c)

/-- Paper: b:finite-window. Every selected subcube start is positive. -/
theorem imageStart_pos (hq : 2 ≤ q) (c : geometry.ImageChoice) :
    0 < geometry.imageStart c := by
  exact add_pos_of_pos_of_nonneg (geometry.start_pos hq (geometry.imageEdge c))
    (mul_nonneg (Nat.cast_nonneg _) (geometry.step_pos _).le)

/-- Paper: b:finite-window. The literal image-control integers
form a canonical block family at each of the proved common lengths. -/
def canonicalImageFamily (hq : 2 ≤ q) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b) :
    CanonicalBlockFamily F hq geometry.ImageChoice a b m :=
  F.roundedImageBlockFamily hq a b m
    (fun c => b - m - geometry.imageUpperLength hq (geometry.imageLoopLabel c))
    geometry.imageStart (fun c => geometry.step (geometry.imageEdge c))
    (fun c => (geometry.imageStart_pos hq c).le) (fun c => (geometry.step_pos _).le)
    geometry.imageSelection geometry.imageFlat geometry.imageDigit geometry.imageSide
    (fun c => geometry.loop (geometry.imageLoopLabel c))
    (fun c => geometry.loop_returns _)
    (by
      intro c
      let vertex : CubeVertex a := if geometry.imageFlat c then ∅ else Finset.univ
      have h := (hblock.2 (geometry.imageEdge c) (geometry.imageLoopLabel c)).2.2.2
        (geometry.imageIndex c).val (geometry.imageIndex c).property
        (geometry.imageSelection c) vertex (a + 1) le_rfl
      change (roundedCubeInput _ (geometry.imageStart c) _ _ _).toNat < _
      cases hf : geometry.imageFlat c with
      | false =>
          simpa only [imageStart, vertex, hf, Bool.false_eq_true, ↓reduceIte, Finset.inter_univ]
            using h.2.1
      | true =>
          simpa only [imageStart, vertex, hf, ↓reduceIte, Finset.inter_empty, Finset.card_empty]
            using h.2.1)
    (fun c => (hblock.2 (geometry.imageEdge c) (geometry.imageLoopLabel c)).2.1)

/-- Paper: b:aut-vertex-tuples. The lower word of a selected
image choice is exactly the canonical rounded progression word,
including the actual incoming carry. -/
theorem canonicalImageFamily_low_eq (hq : 2 ≤ q) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b)
    (c : geometry.ImageChoice) (vertex : CubeVertex a) (carry : Fin (a + 2)) :
    (geometry.canonicalImageFamily hq b m L delta target hblock).low c vertex carry =
      fixedLSDWord (by omega) (b - m - geometry.imageUpperLength hq (geometry.imageLoopLabel c))
        (roundedCubeInput (q ^ (b - m - geometry.imageUpperLength hq (geometry.imageLoopLabel c)))
          (geometry.imageStart c) (geometry.step (geometry.imageEdge c))
          (if geometry.imageFlat c then 0 else (geometry.imageSelection c ∩ vertex).card)
          carry.val).toNat := by
  change fixedLSDWord (by omega) (b - m - geometry.imageUpperLength hq (geometry.imageLoopLabel c))
    (carryTotal _ _ 0 carry.val vertex) = _
  simp only [carryTotal, Nat.add_zero]
  rw [imageFamilyIncrement_sum]
  apply congrArg (fixedLSDWord (by omega) _)
  have h := naturalFloor_cubeInput_eq
    (q ^ (b - m - geometry.imageUpperLength hq (geometry.imageLoopLabel c)))
    (if geometry.imageFlat c then 0 else (geometry.imageSelection c ∩ vertex).card)
    carry.val (geometry.imageStart c) (geometry.step (geometry.imageEdge c))
    (geometry.imageStart_pos hq c).le (geometry.step_pos _).le
  simpa only [Int.toNat_natCast] using congrArg Int.toNat h

/-- Paper: b:aut-vertex-tuples. The literal numerical image
family has exactly the original progression images at every active or
flat vertex. No separate lower-image hypothesis is required. -/
theorem canonicalImageFamily_low_image (hq : 2 ≤ q) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b)
    (c : geometry.ImageChoice) (vertex : CubeVertex a) (carry : Fin (a + 2)) :
    M.image Finset.univ
      ((geometry.canonicalImageFamily hq b m L delta target hblock).low c vertex carry) =
      M.image Finset.univ (geometry.word (geometry.imageEdge c)
        (progressionCubePosition (geometry.imageIndex c).val (geometry.imageSelection c)
          (if geometry.imageFlat c then ∅ else vertex)
          (by simpa only [Fintype.card_fin] using (geometry.imageIndex c).property))) := by
  rw [geometry.canonicalImageFamily_low_eq]
  have h := (hblock.2 (geometry.imageEdge c) (geometry.imageLoopLabel c)).2.2.2
    (geometry.imageIndex c).val (geometry.imageIndex c).property (geometry.imageSelection c)
    (if geometry.imageFlat c then ∅ else vertex) carry.val (by have h := carry.isLt; omega)
  cases hf : geometry.imageFlat c with
  | false => simpa only [imageStart, hf, Bool.false_eq_true, ↓reduceIte] using h.2.2
  | true =>
      simpa only [imageStart, hf, ↓reduceIte, Finset.inter_empty, Finset.card_empty] using h.2.2

/-- Paper: b:aut-vertex-tuples. The canonical lower word gives
the exact natural-index image used in the noncommutative vertex tuple. -/
theorem canonicalImageFamily_low_imageAt (hq : 2 ≤ q) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b)
    (c : geometry.ImageChoice) (vertex : CubeVertex a) (carry : Fin (a + 2)) :
    M.image Finset.univ
      ((geometry.canonicalImageFamily hq b m L delta target hblock).low c vertex carry) =
      (geometry.imageAt (geometry.imageEdge c)
        ((geometry.imageIndex c).val.val - (geometry.imageSelection c).card +
          (if geometry.imageFlat c then 0 else (geometry.imageSelection c ∩ vertex).card))).val := by
  rw [geometry.canonicalImageFamily_low_image]
  rw [← geometry.imageAt_val]
  dsimp only [progressionCubePosition]
  cases hf : geometry.imageFlat c <;>
    simp only [hf, Bool.false_eq_true, ↓reduceIte, progressionCubePosition_val,
      Finset.inter_empty, Finset.card_empty]

/-- Paper: b:finite-window. The actual image-family input integer
is the original controlled cube value at every offset. This identity
connects the finite numerical choices to the protected comparison lemma. -/
theorem canonicalImageFamily_total (hq : 2 ≤ q) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b)
    (c : geometry.ImageChoice) (offset carry : ℕ) (vertex : CubeVertex a) :
    let ell := b - m - geometry.imageUpperLength hq (geometry.imageLoopLabel c)
    let A := (⌊((q ^ ell : ℕ) : ℝ) * geometry.imageStart c⌋).toNat
    let P := (⌊((q ^ ell : ℕ) : ℝ) * geometry.step (geometry.imageEdge c)⌋).toNat
    let control := lsdWordValue (F.upperControlWord hq
      (geometry.loop (geometry.imageLoopLabel c))
      (F.imageFamilyTag (geometry.imageDigit c) (geometry.imageSide c)))
    carryTotal ((geometry.canonicalImageFamily hq b m L delta target hblock).base c)
      ((geometry.canonicalImageFamily hq b m L delta target hblock).increment c)
      offset carry vertex =
        offset + (controlledCubeValue A (q ^ ell) control
          (fun i => if i ∈ geometry.imageSelection c then P else 0)
          (geometry.imageFlat c) vertex + carry) := by
  dsimp only
  change carryTotal (_ + _ * _) (imageFamilyIncrement _ _ _) offset carry vertex = _
  cases hf : geometry.imageFlat c <;>
    simp [carryTotal, controlledCubeValue, cubeLowerSum, imageFamilyIncrement, hf] <;> ring

/-- Paper: b:finite-window. The literal carry-control integers
form a canonical block family with exactly the same total length. -/
def canonicalCarryFamily (hq : 2 ≤ q) (ha : 1 ≤ a) (b m L : ℕ)
    (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b) :
    CanonicalBlockFamily F hq geometry.CarryChoice a b m :=
  F.carryBlockFamily hq a b m ha
    (fun c => b - m - geometry.carryUpperLength c.2.1)
    (fun c => if c.2.2.2 then c.1 else ⟨0, by omega⟩)
    (fun c => c.2.2.1)
    (fun c => geometry.loop c.2.1)
    (fun c => geometry.loop_returns _)
    (fun c => (hblock.1 c.2.1).2.2.1)
    (fun c => (hblock.1 c.2.1).2.2.2.1)
    (fun c => (hblock.1 c.2.1).2.1)

/-- Paper: b:finite-window. The actual carry-family input integer
is exactly the original controlled cube value, at every offset and carry. -/
theorem canonicalCarryFamily_total (hq : 2 ≤ q) (ha : 1 ≤ a) (b m L : ℕ)
    (delta target : ℝ) (hblock : geometry.CommonBlockLengths hq m L delta target b)
    (c : geometry.CarryChoice) (offset carry : ℕ) (vertex : CubeVertex a) :
    let ell := b - m - geometry.carryUpperLength c.2.1
    let control := lsdWordValue (F.carryControlWord hq
      (if c.2.2.2 then c.1.val else 0) (geometry.loop c.2.1))
    carryTotal ((geometry.canonicalCarryFamily hq ha b m L delta target hblock).base c)
      ((geometry.canonicalCarryFamily hq ha b m L delta target hblock).increment c)
      offset carry vertex =
        offset + (controlledCubeValue (q ^ ell - a * (a + 2)) (q ^ ell) control
          (fun _ : Fin a => a + 2) c.2.2.1 vertex + carry) := by
  dsimp only
  cases hf : c.2.2.1 <;> cases hs : c.2.2.2 <;>
    simp [canonicalCarryFamily, carryBlockFamily, carryTotal,
      controlledCubeValue, cubeLowerSum, hf, hs] <;> ring

/-- The literal disjoint union of the image and carry data at a common length. -/
def canonicalControlFamily (hq : 2 ≤ q) (ha : 1 ≤ a) (b m L : ℕ)
    (delta target : ℝ) (hblock : geometry.CommonBlockLengths hq m L delta target b) :
    CanonicalBlockFamily F hq geometry.Choice a b m :=
  (geometry.canonicalImageFamily hq b m L delta target hblock).sum
    (geometry.canonicalCarryFamily hq ha b m L delta target hblock)

/-- Paper: b:finite-window. The complete actual finite control family is constructed beyond
the proved threshold. -/
def actualControlFamily (hq : 2 ≤ q) (ha : 1 ≤ a) (m L : ℕ)
    (delta target : ℝ) (hdelta : 0 < delta) (b : ℕ)
    (hb : geometry.commonBlockThreshold hq m L delta target hdelta ≤ b) :
    CanonicalBlockFamily F hq geometry.Choice a b m :=
  geometry.canonicalControlFamily hq ha b m L delta target
    (geometry.commonBlockThreshold_spec hq m L delta target hdelta b hb)

/-- The actual distinct numerical choices, as a subset of all block inputs. -/
def actualFiniteChoices (hq : 2 ≤ q) (ha : 1 ≤ a) (m L : ℕ)
    (delta target : ℝ) (hdelta : 0 < delta) (b : ℕ)
    (hb : geometry.commonBlockThreshold hq m L delta target hdelta ≤ b) :
    Finset (CarryInput a (q ^ b)) :=
  distinctBlockChoices
    (geometry.actualControlFamily hq ha m L delta target hdelta b hb).choice

/-- Paper: b:finite-window. The complete actual numerical family
is nonempty even if the color graph has no nontrivial oriented edges. -/
theorem actualFiniteChoices_nonempty (hq : 2 ≤ q) (ha : 1 ≤ a) (m L : ℕ)
    (delta target : ℝ) (hdelta : 0 < delta) (b : ℕ)
    (hb : geometry.commonBlockThreshold hq m L delta target hdelta ≤ b) :
    (geometry.actualFiniteChoices hq ha m L delta target hdelta b hb).Nonempty := by
  let c : geometry.Choice := Sum.inr (⟨0, by omega⟩, 1, false, false)
  exact ⟨_, (mem_distinctBlockChoices _ _).mpr ⟨c, rfl⟩⟩

end
end GelfondSarnak.Automata.ResetFrame.ControlGeometry

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- Paper: b:finite-window. The complete actual finite choice set
has one common outgoing image and carry array for all heterogeneous
machines. Only the original foreign high tests are required; the common
threshold constructs all words and bounds, including every main carry.
-/
theorem actualFiniteChoices_common_outgoing {q a s : ℕ}
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : (j : Fin s) → Automaton q (S j)} (F : (j : Fin s) → ResetFrame (M j))
    (hq : 2 ≤ q) (ha : 1 ≤ a) (j₀ : Fin s) (epsilon : ℝ)
    (geometry : (F j₀).ControlGeometry a epsilon)
    (m L : ℕ) (hLm : L ≤ m) (delta target : ℝ) (hdelta : 0 < delta)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ)) (b : ℕ)
    (hb : geometry.commonBlockThreshold hq m L delta target hdelta ≤ b)
    (incoming : (j : Fin s) → CubeVertex a → ResetFrame.Image (M := M j))
    (offset : Fin s → Fin (q ^ b)) (carry : CarryState a s)
    (hzero : (offset j₀).val = 0)
    (hgood : ∀ j, j ≠ j₀ →
      (powerOriginalResetTest q b L (b - L) (by omega)
        (by have h := geometry.commonBlockThreshold_lower hq m L delta target hdelta; omega)
        0 delta).Good (by omega) (F j).resetDigits (offset j)) :
    ∃ outgoing : (j : Fin s) → ResetFrame.Image (M := M j),
      ∀ choice ∈ geometry.actualFiniteChoices hq ha m L delta target hdelta b hb,
        framedBlockOutgoing F (by omega) b incoming offset carry choice =
          (fun j _ => outgoing j, fun _ _ => (⟨0, by omega⟩ : Fin (a + 2))) := by
  have hmb : m ≤ b := by
    have h := geometry.commonBlockThreshold_lower hq m L delta target hdelta
    omega
  obtain ⟨outgoing, hout⟩ := canonical_family_common_outgoing F hq b L m hLm hmb j₀
    delta hpadding (geometry.actualControlFamily hq ha m L delta target hdelta b hb)
    incoming offset carry hzero hgood
  exact ⟨outgoing, distinctBlockChoices_common_outgoing _ _ _ hout⟩

end
end GelfondSarnak.Automata
