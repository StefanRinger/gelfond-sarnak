import GelfondSarnak.Automata.CubeApproximation

/-!
# One original lower band for all progression cubes

The entire rounded progression family lies above its original base
floor. Its width is bounded by the real progression span plus the
explicit incoming-carry error. This supplies one boundary test for all
subsets, progression positions, and flat choices of a family.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

/-- Paper: b:finite-window. Every rounded subprogression vertex lies
in one original lower band. The width uses the full progression span,
not the number of choices or any conditional distribution. -/
theorem roundedCubeInput_progression_band (Z n j k carry : ℕ) (x₀ t : ℝ)
    (ht : 0 ≤ t) (hjk : j + k ≤ n) :
    ⌊(Z : ℝ) * x₀⌋ ≤ roundedCubeInput Z (x₀ + (j : ℝ) * t) t k carry ∧
      (roundedCubeInput Z (x₀ + (j : ℝ) * t) t k carry : ℝ) -
        (⌊(Z : ℝ) * x₀⌋ : ℝ) < (Z : ℝ) * ((n : ℝ) * t) + carry + 1 := by
  have hZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hbase : ⌊(Z : ℝ) * x₀⌋ ≤ ⌊(Z : ℝ) * (x₀ + (j : ℝ) * t)⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hj ht)) hZ)
  have hstep : 0 ≤ ⌊(Z : ℝ) * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hZ ht)
  have hkj : (j : ℝ) + k ≤ n := by exact_mod_cast hjk
  have hspan : (Z : ℝ) * (((j : ℝ) + k) * t) ≤ (Z : ℝ) * ((n : ℝ) * t) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkj ht) hZ
  have hstart := Int.floor_le ((Z : ℝ) * (x₀ + (j : ℝ) * t))
  have hsteps := mul_le_mul_of_nonneg_left (Int.floor_le ((Z : ℝ) * t)) hk
  have hbottom := Int.lt_floor_add_one ((Z : ℝ) * x₀)
  constructor
  · unfold roundedCubeInput
    have hprod : 0 ≤ (k : ℤ) * ⌊(Z : ℝ) * t⌋ := mul_nonneg (Int.natCast_nonneg k) hstep
    have hc : (0 : ℤ) ≤ carry := Int.natCast_nonneg carry
    omega
  · simp only [roundedCubeInput, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    nlinarith

/-- Paper: b:finite-window. The actual natural floors satisfy the
same common-band estimate, in exactly the form of the protected lower
perturbation A-B plus selected increments and incoming carry. -/
theorem naturalFloor_progression_band (Z n j k carry : ℕ) (x₀ t : ℝ)
    (hx : 0 ≤ x₀) (ht : 0 ≤ t) (hjk : j + k ≤ n) :
    let A := (⌊(Z : ℝ) * (x₀ + (j : ℝ) * t)⌋).toNat
    let B := (⌊(Z : ℝ) * x₀⌋).toNat
    let P := (⌊(Z : ℝ) * t⌋).toNat
    B ≤ A ∧ ((A - B + k * P + carry : ℕ) : ℝ) <
      (Z : ℝ) * ((n : ℝ) * t) + carry + 1 := by
  have hZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hA0 : 0 ≤ ⌊(Z : ℝ) * (x₀ + (j : ℝ) * t)⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hZ (add_nonneg hx (mul_nonneg hj ht)))
  have hB0 : 0 ≤ ⌊(Z : ℝ) * x₀⌋ := Int.floor_nonneg.mpr (mul_nonneg hZ hx)
  have hP0 : 0 ≤ ⌊(Z : ℝ) * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hZ ht)
  have hAB : ⌊(Z : ℝ) * x₀⌋ ≤ ⌊(Z : ℝ) * (x₀ + (j : ℝ) * t)⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hj ht)) hZ)
  have hABnat := Int.toNat_le_toNat hAB
  dsimp only
  refine ⟨hABnat, ?_⟩
  have h := (roundedCubeInput_progression_band Z n j k carry x₀ t ht hjk).2
  have hAc : ((⌊(Z : ℝ) * (x₀ + (j : ℝ) * t)⌋).toNat : ℝ) =
      (⌊(Z : ℝ) * (x₀ + (j : ℝ) * t)⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hA0
  have hBc : ((⌊(Z : ℝ) * x₀⌋).toNat : ℝ) = (⌊(Z : ℝ) * x₀⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hB0
  have hPc : ((⌊(Z : ℝ) * t⌋).toNat : ℝ) = (⌊(Z : ℝ) * t⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hP0
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hABnat, Nat.cast_mul, hAc, hBc, hPc]
  simp only [roundedCubeInput, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
  linarith

end
end GelfondSarnak.Automata
