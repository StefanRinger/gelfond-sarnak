import GelfondSarnak.Automata.FiniteColorFamilies
import GelfondSarnak.Automata.ImageBlockFamily
import GelfondSarnak.Automata.CarryBlockFamily

/-!
# Simultaneous actual geometry for all color and carry controls

The color graph, progression words and transition loops are those of the
given automaton. They are chosen before the common total block length.
One threshold then works for all their differing upper-word lengths,
every progression index, every subcube and every allowed incoming carry.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Actual finite choices of loops, colored progressions and their
witnessing words. None of these fields is a window or operator estimate. -/
structure ControlGeometry (a : ℕ) (epsilon : ℝ) where
  loop : F.transitionGroup → List (Fin q)
  loop_returns : ∀ sigma, F.act F.baseImage (loop sigma) = F.baseImage
  loop_transition : ∀ sigma, F.groupTransition F.baseImage (loop sigma) = sigma
  count : F.OrientedColorEdge epsilon → ℕ
  start : F.OrientedColorEdge epsilon → ℝ
  step : F.OrientedColorEdge epsilon → ℝ
  word : (edge : F.OrientedColorEdge epsilon) → Fin (count edge + 1) → List (Fin q)
  count_gt : ∀ edge, a < count edge
  step_pos : ∀ edge, 0 < step edge
  span_lt : ∀ edge, (count edge : ℝ) * step edge < epsilon
  word_minimal : ∀ edge i, M.MinimalImage (M.image Finset.univ (word edge i))
  point_mem : ∀ edge i,
    start edge + (i.val : ℝ) * step edge ∈ lsdWordCylinder (word edge i)
  first_image : ∀ edge i, i.val ≤ a → M.image Finset.univ (word edge i) = edge.val.1.val
  last_image : ∀ edge, M.image Finset.univ (word edge (Fin.last (count edge))) = edge.val.2.val

/-- Paper: b:finite-window. The complete finite geometric data is
constructed from the actual automaton; neither connectedness, cylinder
realization nor loop realization is an extra hypothesis. -/
theorem exists_controlGeometry (hq : 2 ≤ q) (a : ℕ) (epsilon : ℝ) :
    Nonempty (F.ControlGeometry a epsilon) := by
  obtain ⟨loop, hloop, htransition⟩ := F.exists_all_control_loops
  obtain ⟨count, start, step, word, h⟩ := F.exists_orientedColor_progressions hq a epsilon
  exact ⟨{
    loop := loop
    loop_returns := hloop
    loop_transition := htransition
    count := count
    start := start
    step := step
    word := word
    count_gt := fun edge => (h edge).1
    step_pos := fun edge => (h edge).2.1
    span_lt := fun edge => (h edge).2.2.1
    word_minimal := fun edge => (h edge).2.2.2.1
    point_mem := fun edge => (h edge).2.2.2.2.1
    first_image := fun edge => (h edge).2.2.2.2.2.1
    last_image := fun edge => (h edge).2.2.2.2.2.2 }⟩

namespace ControlGeometry

variable {F} {a : ℕ} {epsilon : ℝ} (geometry : F.ControlGeometry a epsilon)

/-- The actual left color control length, depending on the loop only. -/
def imageUpperLength (hq : 2 ≤ q) (sigma : F.transitionGroup) : ℕ :=
  (F.imageControlLeft ⟨0, by omega⟩ (geometry.loop sigma)).length

/-- The actual carry-control length, including its two-digit front. -/
def carryUpperLength (sigma : F.transitionGroup) : ℕ :=
  2 + F.word.length + (geometry.loop sigma).length

/-- The actual progression image, extended by the initial color after
the final index so that the finite vertex-isolation lemma applies. -/
def imageAt (edge : F.OrientedColorEdge epsilon) (i : ℕ) : Image (M := M) :=
  if hi : i ≤ geometry.count edge then
    ⟨M.image Finset.univ (geometry.word edge ⟨i, by omega⟩), geometry.word_minimal edge _⟩
  else edge.val.1

/-- Paper: b:aut-vertex-tuples. On every original progression
index the extended image sequence is the literal witnessing word image. -/
theorem imageAt_val (edge : F.OrientedColorEdge epsilon) (i : Fin (geometry.count edge + 1)) :
    (geometry.imageAt edge i.val).val = M.image Finset.univ (geometry.word edge i) := by
  have hi : i.val ≤ geometry.count edge := by have h := i.isLt; omega
  simp only [imageAt, dif_pos hi]

/-- Paper: b:aut-vertex-tuples. The initial segment of the
actual image sequence has exactly the prescribed initial color. -/
theorem imageAt_first (edge : F.OrientedColorEdge epsilon) (i : ℕ) (hi : i ≤ a) :
    geometry.imageAt edge i = edge.val.1 := by
  have hin : i ≤ geometry.count edge := hi.trans (geometry.count_gt edge).le
  apply Subtype.ext
  rw [imageAt, dif_pos hin]
  exact geometry.first_image edge ⟨i, by omega⟩ hi

/-- Paper: b:aut-vertex-tuples. The last actual progression
image has exactly the prescribed terminal color. -/
theorem imageAt_last (edge : F.OrientedColorEdge epsilon) :
    geometry.imageAt edge (geometry.count edge) = edge.val.2 := by
  apply Subtype.ext
  rw [imageAt, dif_pos le_rfl]
  exact geometry.last_image edge

/-- Paper: b:finite-window. The common start points are positive
because they lie inside their actual witnessing word cylinders. -/
theorem start_pos (hq : 2 ≤ q) (edge : F.OrientedColorEdge epsilon) :
    0 < geometry.start edge := by
  have h := lsdWordCylinder_subset_unit hq (geometry.word edge ⟨0, by omega⟩)
    (geometry.point_mem edge ⟨0, by omega⟩)
  simpa only [Nat.cast_zero, zero_mul, add_zero] using h.1

/-- The concrete length, integer-room and canonical-image properties
of a common block. This predicate contains no operator estimate. -/
def CommonBlockLengths (hq : 2 ≤ q) (m L : ℕ)
    (delta target : ℝ) (b : ℕ) : Prop :=
      (∀ sigma : F.transitionGroup,
        let ell := b - m - geometry.carryUpperLength sigma
        L ≤ ell ∧ ell + geometry.carryUpperLength sigma + m = b ∧
        a * (a + 2) ≤ q ^ ell ∧ a + 1 < q ^ ell ∧
        target < delta * (q ^ (ell - L) : ℕ)) ∧
      ∀ (edge : F.OrientedColorEdge epsilon) (sigma : F.transitionGroup),
        let ell := b - m - geometry.imageUpperLength hq sigma
        L ≤ ell ∧ ell + geometry.imageUpperLength hq sigma + m = b ∧
        target < delta * (q ^ (ell - L) : ℕ) ∧
        ∀ (p : Fin (geometry.count edge + 1)) (hp : a ≤ p.val)
          (selection vertex : CubeVertex a) (carry : ℕ), carry ≤ a + 1 →
          let n := roundedCubeInput (q ^ ell)
            (geometry.start edge + ((p.val - selection.card : ℕ) : ℝ) * geometry.step edge)
            (geometry.step edge) (selection ∩ vertex).card carry
          0 ≤ n ∧ n.toNat < q ^ ell ∧
            M.image Finset.univ (fixedLSDWord (by omega) ell n.toNat) =
              M.image Finset.univ (geometry.word edge
                (progressionCubePosition p selection vertex (by simpa only [Fintype.card_fin] using hp)))

/-- Paper: b:finite-window, b:aut-vertex-tuples. The actual complete
color and carry collection has one common total block length. Different
loop/control lengths retain their own lower cut. Every large enough
length gives exact canonical minimal images at all rounded color cube
points and all carries, and the carry box has its full numerical room.
The common positive middle-buffer budget is preserved for both kinds.
-/
theorem exists_common_block_lengths (hq : 2 ≤ q) (m L : ℕ)
    (delta target : ℝ) (hdelta : 0 < delta) :
    ∃ b₀ : ℕ, m + L ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      geometry.CommonBlockLengths hq m L delta target b := by
  have hlocal (edge : F.OrientedColorEdge epsilon) :=
    M.progressionCube_common_images (J := Fin a) hq (geometry.count edge)
      (geometry.start edge) (geometry.step edge) (geometry.word edge)
      (geometry.word_minimal edge) (geometry.point_mem edge)
  choose threshold hthreshold using hlocal
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (a * (a + 2) + a + 1) (show 1 < q by omega)
  let family := Option (F.OrientedColorEdge epsilon) × F.transitionGroup
  let upper : family → ℕ := fun f => match f.1 with
    | none => geometry.carryUpperLength f.2
    | some _ => geometry.imageUpperLength hq f.2
  let bound : family → ℕ := fun f => match f.1 with
    | none => K
    | some edge => max K (threshold edge)
  obtain ⟨b₀, hb₀, hb⟩ := exists_common_control_block_length hq m L upper bound delta target hdelta
  refine ⟨b₀, hb₀, ?_⟩
  intro b hlarge
  unfold CommonBlockLengths
  constructor
  · intro sigma
    have h := hb b hlarge (none, sigma)
    change m + geometry.carryUpperLength sigma + L ≤ b ∧
      K ≤ b - m - geometry.carryUpperLength sigma ∧
      target < delta * (q ^ (b - m - geometry.carryUpperLength sigma - L) : ℕ) at h
    dsimp only
    have hpower := Nat.pow_le_pow_right (by omega : 1 ≤ q) h.2.1
    have hsize := hK.trans_le hpower
    exact ⟨by omega, by omega, by omega, by omega, h.2.2⟩
  · intro edge sigma
    have h := hb b hlarge (some edge, sigma)
    change m + geometry.imageUpperLength hq sigma + L ≤ b ∧
      max K (threshold edge) ≤ b - m - geometry.imageUpperLength hq sigma ∧
      target < delta * (q ^ (b - m - geometry.imageUpperLength hq sigma - L) : ℕ) at h
    dsimp only
    refine ⟨by omega, by omega, h.2.2, ?_⟩
    intro p hp selection vertex carry hcarry
    have hlocalLength : threshold edge ≤ b - m - geometry.imageUpperLength hq sigma :=
      (le_max_right _ _).trans h.2.1
    obtain ⟨v, hlength, hvalue, himage⟩ := hthreshold edge
      (b - m - geometry.imageUpperLength hq sigma) hlocalLength p
      (by simpa only [Fintype.card_fin] using hp) selection vertex carry
      (by simpa only [Fintype.card_fin] using hcarry)
    exact M.canonical_rounded_word_image hq _ _ v hlength hvalue himage

/-- One threshold, chosen from the proved simultaneous geometry. -/
def commonBlockThreshold (hq : 2 ≤ q) (m L : ℕ)
    (delta target : ℝ) (hdelta : 0 < delta) : ℕ :=
  (geometry.exists_common_block_lengths hq m L delta target hdelta).choose

/-- Paper: b:finite-window. The chosen threshold retains the lower
bound needed for the original high and middle cuts. -/
theorem commonBlockThreshold_lower (hq : 2 ≤ q) (m L : ℕ)
    (delta target : ℝ) (hdelta : 0 < delta) :
    m + L ≤ geometry.commonBlockThreshold hq m L delta target hdelta :=
  (geometry.exists_common_block_lengths hq m L delta target hdelta).choose_spec.1

/-- Paper: b:finite-window. Every length beyond the chosen threshold
has all the literal control-family properties. -/
theorem commonBlockThreshold_spec (hq : 2 ≤ q) (m L : ℕ)
    (delta target : ℝ) (hdelta : 0 < delta) (b : ℕ)
    (hb : geometry.commonBlockThreshold hq m L delta target hdelta ≤ b) :
    geometry.CommonBlockLengths hq m L delta target b :=
  (geometry.exists_common_block_lengths hq m L delta target hdelta).choose_spec.2 b hb

end ControlGeometry
end
end GelfondSarnak.Automata.ResetFrame
