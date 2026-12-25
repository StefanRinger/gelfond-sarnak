import GelfondSarnak.Automata.CanonicalBlockFamily

/-!
# Actual image controls as a canonical common-block family

The lower numbers are not symbolic image labels: their bounded natural
values determine the canonical words. Appending either of the paper's
literal image controls gives the exact common padded family.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:finite-window. For nonnegative progression data the
natural lower input and the original signed-floor expression agree
exactly, including every incoming carry. -/
theorem naturalFloor_cubeInput_eq (Z k carry : ℕ) (x t : ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (((⌊(Z : ℝ) * x⌋).toNat + k * (⌊(Z : ℝ) * t⌋).toNat + carry : ℕ) : ℤ) =
      roundedCubeInput Z x t k carry := by
  have hZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have hA : ((⌊(Z : ℝ) * x⌋).toNat : ℤ) = ⌊(Z : ℝ) * x⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hZ hx))
  have hP : ((⌊(Z : ℝ) * t⌋).toNat : ℤ) = ⌊(Z : ℝ) * t⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hZ ht))
  simp only [Nat.cast_add, Nat.cast_mul, hA, hP, roundedCubeInput]

/-- The selected active or flat natural increments of one image family. -/
def imageFamilyIncrement {a : ℕ} (selection : CubeVertex a) (step : ℕ)
    (flat : Bool) (i : Fin a) : ℕ :=
  if flat then 0 else if i ∈ selection then step else 0

/-- Paper: b:aut-vertex-tuples. Every actual active or flat
vertex has the exact selected intersection-cardinality increment. -/
theorem imageFamilyIncrement_sum {a : ℕ} (selection vertex : CubeVertex a)
    (step : ℕ) (flat : Bool) :
    (∑ i ∈ vertex, imageFamilyIncrement selection step flat i) =
      (if flat then 0 else (selection ∩ vertex).card) * step := by
  cases flat with
  | false =>
      simpa only [imageFamilyIncrement, cubeLowerSum, Bool.false_eq_true, ↓reduceIte]
        using cubeLowerSum_selected selection vertex step
  | true => simp [imageFamilyIncrement]

/-- Paper: b:finite-window. The full selected natural cube lies
below the cut whenever the corresponding actual rounded cube point does.
This is the numerical input provided by the common-cylinder theorem. -/
theorem imageFamily_full_bound_of_rounded {a : ℕ} (Z : ℕ) (x t : ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (selection : CubeVertex a) (flat : Bool)
    (hrounded : (roundedCubeInput Z x t
      (if flat then 0 else selection.card) (a + 1)).toNat < Z) :
    (⌊(Z : ℝ) * x⌋).toNat +
      (∑ i, imageFamilyIncrement selection (⌊(Z : ℝ) * t⌋).toNat flat i) + (a + 1) < Z := by
  have hsum := imageFamilyIncrement_sum selection Finset.univ (⌊(Z : ℝ) * t⌋).toNat flat
  simp only [Finset.inter_univ] at hsum
  rw [hsum]
  have heq := naturalFloor_cubeInput_eq Z (if flat then 0 else selection.card) (a + 1) x t hx ht
  have hnat := congrArg Int.toNat heq
  simp only [Int.toNat_natCast] at hnat
  rw [hnat]
  exact hrounded

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- The actual image control selected by a comparison side. -/
def imageFamilyTag (_F : ResetFrame M) (digit : Fin q) (side : Bool) : UpperControlTag q :=
  if side then .imageRight digit else .imageLeft

/-- Paper: b:finite-window. Bounded actual lower integers and the
literal equal-length image controls construct a canonical family with
one common high padding. All exact numerical word identities are proved.
-/
def imageBlockFamily {C : Type*} (hq : 2 ≤ q) (a b m : ℕ)
    (length A : C → ℕ) (increment : C → Fin a → ℕ)
    (digit : C → Fin q) (side : C → Bool)
    (loop : C → List (Fin q)) (hloop : ∀ c, F.act F.baseImage (loop c) = F.baseImage)
    (hbound : ∀ c, A c + (∑ i, increment c i) + (a + 1) < q ^ length c)
    (hlength : ∀ c, length c + (F.imageControlLeft ⟨0, by omega⟩ (loop c)).length + m = b) :
    CanonicalBlockFamily F hq C a b m where
  base c := A c + q ^ length c *
    lsdWordValue (F.upperControlWord hq (loop c) (F.imageFamilyTag (digit c) (side c)))
  increment := increment
  loop := loop
  loop_returns := hloop
  low c vertex carry := fixedLSDWord (by omega) (length c)
    (carryTotal (A c) (increment c) 0 carry.val vertex)
  tag c _ _ := F.imageFamilyTag (digit c) (side c)
  length := by
    intro c vertex carry
    rw [fixedLSDWord_length]
    have h := hlength c
    cases hs : side c with
    | false => simpa only [imageFamilyTag, hs, Bool.false_eq_true, ↓reduceIte, upperControlWord] using h
    | true =>
        rw [F.imageControl_lengths ⟨0, by omega⟩ (digit c) (loop c)] at h
        simpa only [imageFamilyTag, hs, ↓reduceIte, upperControlWord] using h
  value := by
    intro c vertex carry
    have hsum : (∑ i ∈ vertex, increment c i) ≤ ∑ i, increment c i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ vertex)
        (by intros; exact Nat.zero_le _)
    have hlower : carryTotal (A c) (increment c) 0 carry.val vertex < q ^ length c := by
      have h := hbound c
      have hr := carry.isLt
      unfold carryTotal
      omega
    rw [fixedLSDWord_length, fixedLSDWord_value_of_lt (by omega) (length c) _ hlower]
    simp only [carryTotal]
    ring

/-- Paper: b:finite-window, b:aut-vertex-tuples. The actual natural
rounded progression choices, including the flat choice, give a canonical
image-control family. The sole geometric bound is the actual full rounded
point at the largest incoming carry, supplied by the common cylinder
construction. -/
def roundedImageBlockFamily {C : Type*} (hq : 2 ≤ q) (a b m : ℕ)
    (length : C → ℕ) (x t : C → ℝ) (hx : ∀ c, 0 ≤ x c) (ht : ∀ c, 0 ≤ t c)
    (selection : C → CubeVertex a) (flat : C → Bool)
    (digit : C → Fin q) (side : C → Bool)
    (loop : C → List (Fin q)) (hloop : ∀ c, F.act F.baseImage (loop c) = F.baseImage)
    (hrounded : ∀ c, (roundedCubeInput (q ^ length c) (x c) (t c)
      (if flat c then 0 else (selection c).card) (a + 1)).toNat < q ^ length c)
    (hlength : ∀ c, length c + (F.imageControlLeft ⟨0, by omega⟩ (loop c)).length + m = b) :
    CanonicalBlockFamily F hq C a b m :=
  F.imageBlockFamily hq a b m length (fun c => (⌊((q ^ length c : ℕ) : ℝ) * x c⌋).toNat)
    (fun c => imageFamilyIncrement (selection c)
      (⌊((q ^ length c : ℕ) : ℝ) * t c⌋).toNat (flat c))
    digit side loop hloop
    (fun c => imageFamily_full_bound_of_rounded (q ^ length c) (x c) (t c)
      (hx c) (ht c) (selection c) (flat c) (hrounded c)) hlength

end ResetFrame
end
end GelfondSarnak.Automata
