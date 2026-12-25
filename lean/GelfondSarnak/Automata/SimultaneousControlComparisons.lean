import GelfondSarnak.Automata.SimultaneousControlTests

/-!
# Protected comparisons of the literal simultaneous choices

The words in this file are read from the actual numerical members of
the common family. The original high and one family-specific middle
test imply cancellation at every foreign machine.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame.ControlGeometry

noncomputable section
open Classical
open scoped BigOperators

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} {F : ResetFrame M} {a : ℕ} {epsilon : ℝ}
  (geometry : F.ControlGeometry a epsilon)

/-- The actual canonical words read by a foreign machine on an image choice. -/
def imageInputWords (hq : 2 ≤ q) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b)
    (offset : ℕ) (carry : CubeVertex a → Fin (a + 2))
    (c : geometry.ImageChoice) (vertex : CubeVertex a) : List (Fin q) :=
  let data := geometry.canonicalImageFamily hq b m L delta target hblock
  fixedLSDWord (by omega) b
    (carryTotal (data.base c) (data.increment c) offset (carry vertex).val vertex)

/-- Paper: b:finite-window. For the actual complete image-control
family the foreign active comparison divided by its flat comparison
is exactly one. Only the original simultaneous offset tests occur in
the hypotheses; the rounded cubes and all integer-word identities are
constructed from the original geometry. -/
theorem image_foreign_flat_one {Sf : Type*} [Fintype Sf] [DecidableEq Sf]
    {Mf : Automaton q Sf} (Ff : ResetFrame Mf)
    (hq : 2 ≤ q) (b m L : ℕ) (hLm : L ≤ m) (delta : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hscale : epsilon * (q ^ L : ℕ) ≤ delta)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (incoming : CubeVertex a → Image (M := Mf))
    (offset : Fin (q ^ b)) (carry : CubeVertex a → Fin (a + 2))
    (hgood : ∀ test,
      (geometry.originalTests hq b m L delta geometry.middleBudget hblock test).Good
        (by omega) Ff.resetDigits offset)
    (edge : F.OrientedColorEdge epsilon) (digit : Fin q) (sigma : F.transitionGroup)
    (p : Fin (geometry.count edge + 1)) (hp : a ≤ p.val) (selection : CubeVertex a) :
    let select := geometry.imageChoice edge digit sigma p hp selection
    let words := geometry.imageInputWords hq b m L delta geometry.middleBudget hblock offset.val carry
    (Ff.wordChoice incoming (words (select false true)) *
      (Ff.wordChoice incoming (words (select false false)))⁻¹) *
      (Ff.wordChoice incoming (words (select true true)) *
        (Ff.wordChoice incoming (words (select true false)))⁻¹)⁻¹ = 1 := by
  let ell := b - m - geometry.imageUpperLength hq sigma
  let A := (⌊((q ^ ell : ℕ) : ℝ) *
    (geometry.start edge + ((p.val - selection.card : ℕ) : ℝ) * geometry.step edge)⌋).toNat
  let B := (⌊((q ^ ell : ℕ) : ℝ) * geometry.start edge⌋).toNat
  let P := (⌊((q ^ ell : ℕ) : ℝ) * geometry.step edge⌋).toNat
  let control : Bool → ℕ := fun side => lsdWordValue
    (F.upperControlWord hq (geometry.loop sigma) (F.imageFamilyTag digit side))
  let increment : Fin a → ℕ := fun i => if i ∈ selection then P else 0
  let select := geometry.imageChoice edge digit sigma p hp selection
  let data := geometry.canonicalImageFamily hq b m L delta geometry.middleBudget hblock
  have hL : L ≤ ell := (hblock.2 edge sigma).1
  have hlength : ell + geometry.imageUpperLength hq sigma + m = b :=
    (hblock.2 edge sigma).2.1
  have hmb : m ≤ b := by omega
  have htotal (flat side : Bool) (d r : ℕ) (vertex : CubeVertex a) :
      carryTotal (data.base (select flat side)) (data.increment (select flat side)) d r vertex =
        d + (controlledCubeValue A (q ^ ell) (control side) increment flat vertex + r) := by
    exact geometry.canonicalImageFamily_total hq b m L delta geometry.middleBudget hblock
      (select flat side) d r vertex
  have hhighGood :
      (powerOriginalResetTest q b L (b - L) (by omega) (by omega) 0 delta).Good
        (by omega) Ff.resetDigits offset := hgood none
  have hmiddleGood :
      (powerOriginalResetTest q b L (ell - L) (by omega) (by omega) B (2 * delta)).Good
        (by omega) Ff.resetDigits offset := hgood (some (some edge, digit, sigma))
  have hband (flat : Bool) (vertex : CubeVertex a) :
      B ≤ A ∧
        ((A - B + cubeLowerSum increment flat vertex + (carry vertex).val : ℕ) : ℝ) <
          2 * delta * (q ^ (ell - L) : ℕ) := by
    have h := geometry.image_middle_band hq b m L delta hblock hscale edge sigma
      p hp selection vertex flat (carry vertex).val (by have h := (carry vertex).isLt; omega)
    cases flat with
    | false =>
        simpa only [increment, cubeLowerSum_selected, Bool.false_eq_true, ↓reduceIte] using h
    | true => simpa only [cubeLowerSum, ↓reduceIte, zero_mul] using h
  have hmiddle (flat : Bool) (vertex : CubeVertex a) :
      (offset.val + B) % q ^ (ell - L) +
        (A - B + cubeLowerSum increment flat vertex + (carry vertex).val) < q ^ (ell - L) :=
    powerOriginalResetTest_protects (by omega) (by omega) B (2 * delta) Ff.resetDigits offset
      hmiddleGood _ (hband flat vertex).2
  have hhigh (flat side : Bool) (vertex : CubeVertex a) :
      offset.val % q ^ (b - L) +
        (controlledCubeValue A (q ^ ((ell - L) + L)) (control side) increment flat vertex +
          (carry vertex).val) < q ^ (b - L) := by
    have h := data.original_high_margin Ff L hLm hmb delta hpadding offset hhighGood
      (select flat side) vertex (carry vertex)
    rw [htotal, Nat.zero_add] at h
    simpa only [Nat.sub_add_cancel hL] using h
  have hreset : ¬ AvoidsReset Ff.resetDigits (finFunctionFinEquiv.symm
      (integerSegment (q ^ (ell - L)) (q ^ L) (pow_pos (by omega) L) (offset.val + B))) := by
    simpa only [OriginalResetTest.word, powerOriginalResetTest] using hmiddleGood.1
  have hcomparison := Ff.controlledCubeWord_flat_one hq incoming b (b - L) offset.val
    A B (ell - L) L control increment (fun vertex => (carry vertex).val)
    (by omega) (by omega) offset.isLt (hband false ∅).1 hhigh hmiddle hreset
  have hword (flat side : Bool) :
      geometry.imageInputWords hq b m L delta geometry.middleBudget hblock offset.val carry
        (select flat side) =
      controlledCubeWord (by omega) b offset.val A (q ^ ((ell - L) + L))
        (control side) increment (fun vertex => (carry vertex).val) flat := by
    funext vertex
    change fixedLSDWord (by omega) b
      (carryTotal (data.base (select flat side)) (data.increment (select flat side))
        offset.val (carry vertex).val vertex) = _
    rw [htotal]
    simp only [controlledCubeWord, Nat.sub_add_cancel hL]
  change (Ff.wordChoice incoming (geometry.imageInputWords hq b m L delta geometry.middleBudget
      hblock offset.val carry (select false true)) *
    (Ff.wordChoice incoming (geometry.imageInputWords hq b m L delta geometry.middleBudget
      hblock offset.val carry (select false false)))⁻¹) *
    (Ff.wordChoice incoming (geometry.imageInputWords hq b m L delta geometry.middleBudget
      hblock offset.val carry (select true true)) *
      (Ff.wordChoice incoming (geometry.imageInputWords hq b m L delta geometry.middleBudget
        hblock offset.val carry (select true false)))⁻¹)⁻¹ = 1
  rw [hword, hword, hword, hword]
  exact hcomparison

/-- The actual canonical words read by a foreign machine on a carry choice. -/
def carryInputWords (hq : 2 ≤ q) (ha : 1 ≤ a) (b m L : ℕ) (delta target : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta target b)
    (offset : ℕ) (carry : CubeVertex a → Fin (a + 2))
    (c : geometry.CarryChoice) (vertex : CubeVertex a) : List (Fin q) :=
  let data := geometry.canonicalCarryFamily hq ha b m L delta target hblock
  fixedLSDWord (by omega) b
    (carryTotal (data.base c) (data.increment c) offset (carry vertex).val vertex)

/-- Paper: b:finite-window. The original simultaneous tests also
cancel the actual carry-control comparison at every foreign machine.
The carry that distinguishes the full main vertex is still present in
the literal numerical inputs. -/
theorem carry_foreign_flat_one {Sf : Type*} [Fintype Sf] [DecidableEq Sf]
    {Mf : Automaton q Sf} (Ff : ResetFrame Mf)
    (hq : 2 ≤ q) (ha : 1 ≤ a) (b m L : ℕ) (hLm : L ≤ m)
    (delta : ℝ) (hdelta : 0 < delta)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (incoming : CubeVertex a → Image (M := Mf))
    (offset : Fin (q ^ b)) (carry : CubeVertex a → Fin (a + 2))
    (hgood : ∀ test,
      (geometry.originalTests hq b m L delta geometry.middleBudget hblock test).Good
        (by omega) Ff.resetDigits offset)
    (digit : Fin q) (sigma : F.transitionGroup) :
    let select := geometry.carryChoice digit sigma
    let words := geometry.carryInputWords hq ha b m L delta geometry.middleBudget hblock offset.val carry
    (Ff.wordChoice incoming (words (select false true)) *
      (Ff.wordChoice incoming (words (select false false)))⁻¹) *
      (Ff.wordChoice incoming (words (select true true)) *
        (Ff.wordChoice incoming (words (select true false)))⁻¹)⁻¹ = 1 := by
  let ell := b - m - geometry.carryUpperLength sigma
  let A := q ^ ell - a * (a + 2)
  let control : Bool → ℕ := fun side => lsdWordValue
    (F.carryControlWord hq (if side then digit.val else 0) (geometry.loop sigma))
  let increment : Fin a → ℕ := fun _ => a + 2
  let select := geometry.carryChoice digit sigma
  let data := geometry.canonicalCarryFamily hq ha b m L delta geometry.middleBudget hblock
  have hL : L ≤ ell := (hblock.1 sigma).1
  have hlength : ell + geometry.carryUpperLength sigma + m = b := (hblock.1 sigma).2.1
  have hmb : m ≤ b := by omega
  have htotal (flat side : Bool) (d r : ℕ) (vertex : CubeVertex a) :
      carryTotal (data.base (select flat side)) (data.increment (select flat side)) d r vertex =
        d + (controlledCubeValue A (q ^ ell) (control side) increment flat vertex + r) := by
    exact geometry.canonicalCarryFamily_total hq ha b m L delta geometry.middleBudget hblock
      (select flat side) d r vertex
  have hhighGood :
      (powerOriginalResetTest q b L (b - L) (by omega) (by omega) 0 delta).Good
        (by omega) Ff.resetDigits offset := hgood none
  have hmiddleGood :
      (powerOriginalResetTest q b L (ell - L) (by omega) (by omega) A (2 * delta)).Good
        (by omega) Ff.resetDigits offset := hgood (some (none, digit, sigma))
  have hband (flat : Bool) (vertex : CubeVertex a) :
      ((A - A + cubeLowerSum increment flat vertex + (carry vertex).val : ℕ) : ℝ) <
        2 * delta * (q ^ (ell - L) : ℕ) := by
    have h := geometry.carry_middle_band hq b m L delta hdelta hblock sigma vertex flat
      (carry vertex).val (by have h := (carry vertex).isLt; omega)
    cases flat <;>
      simpa [increment, cubeLowerSum, Finset.sum_const, nsmul_eq_mul] using h
  have hmiddle (flat : Bool) (vertex : CubeVertex a) :
      (offset.val + A) % q ^ (ell - L) +
        (A - A + cubeLowerSum increment flat vertex + (carry vertex).val) < q ^ (ell - L) :=
    powerOriginalResetTest_protects (by omega) (by omega) A (2 * delta) Ff.resetDigits offset
      hmiddleGood _ (hband flat vertex)
  have hhigh (flat side : Bool) (vertex : CubeVertex a) :
      offset.val % q ^ (b - L) +
        (controlledCubeValue A (q ^ ((ell - L) + L)) (control side) increment flat vertex +
          (carry vertex).val) < q ^ (b - L) := by
    have h := data.original_high_margin Ff L hLm hmb delta hpadding offset hhighGood
      (select flat side) vertex (carry vertex)
    rw [htotal, Nat.zero_add] at h
    simpa only [Nat.sub_add_cancel hL] using h
  have hreset : ¬ AvoidsReset Ff.resetDigits (finFunctionFinEquiv.symm
      (integerSegment (q ^ (ell - L)) (q ^ L) (pow_pos (by omega) L) (offset.val + A))) := by
    simpa only [OriginalResetTest.word, powerOriginalResetTest] using hmiddleGood.1
  have hcomparison := Ff.controlledCubeWord_flat_one hq incoming b (b - L) offset.val
    A A (ell - L) L control increment (fun vertex => (carry vertex).val)
    (by omega) (by omega) offset.isLt le_rfl hhigh hmiddle hreset
  have hword (flat side : Bool) :
      geometry.carryInputWords hq ha b m L delta geometry.middleBudget hblock offset.val carry
        (select flat side) =
      controlledCubeWord (by omega) b offset.val A (q ^ ((ell - L) + L))
        (control side) increment (fun vertex => (carry vertex).val) flat := by
    funext vertex
    change fixedLSDWord (by omega) b
      (carryTotal (data.base (select flat side)) (data.increment (select flat side))
        offset.val (carry vertex).val vertex) = _
    rw [htotal]
    simp only [controlledCubeWord, Nat.sub_add_cancel hL]
  change (Ff.wordChoice incoming (geometry.carryInputWords hq ha b m L delta geometry.middleBudget
      hblock offset.val carry (select false true)) *
    (Ff.wordChoice incoming (geometry.carryInputWords hq ha b m L delta geometry.middleBudget
      hblock offset.val carry (select false false)))⁻¹) *
    (Ff.wordChoice incoming (geometry.carryInputWords hq ha b m L delta geometry.middleBudget
      hblock offset.val carry (select true true)) *
      (Ff.wordChoice incoming (geometry.carryInputWords hq ha b m L delta geometry.middleBudget
        hblock offset.val carry (select true false)))⁻¹)⁻¹ = 1
  rw [hword, hword, hword, hword]
  exact hcomparison

end
end GelfondSarnak.Automata.ResetFrame.ControlGeometry
