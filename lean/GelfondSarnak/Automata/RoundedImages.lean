import GelfondSarnak.Automata.CylinderSuffix
import GelfondSarnak.Automata.CubeApproximation

/-!
# Rounded progression cubes have the prescribed actual output images

The common real interval stability is connected to exact finite words.
Cylinder membership forces nonnegative inputs below the base power;
their actual high suffix then forces the prescribed minimum-rank image.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Set

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper: b:finite-window. An actual integer point in a witnessed
minimal cylinder has a length-L input word with exactly the prescribed
minimum-rank output image. Its word value is the given integer itself. -/
theorem integer_image_of_mem_minimal_cylinder (hq : 2 ≤ q)
    (w : List (Fin q)) (L : ℕ) (n : ℤ) (hlen : w.length ≤ L)
    (hw : M.MinimalImage (M.image Finset.univ w))
    (hx : (n : ℝ) / (q : ℝ) ^ L ∈ lsdWordCylinder w) :
    ∃ v : List (Fin q), v.length = L ∧ (lsdWordValue v : ℤ) = n ∧
      M.image Finset.univ v = M.image Finset.univ w := by
  have hp : 0 < (q : ℝ) ^ L := pow_pos (by exact_mod_cast (show 0 < q by omega)) _
  have hunit := lsdWordCylinder_subset_unit hq w hx
  have hnR : 0 < (n : ℝ) := by
    have h := (lt_div_iff₀ hp).mp hunit.1
    simpa using h
  have hn0 : 0 ≤ n := by exact_mod_cast hnR.le
  have hcast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
  have hnlt : (n.toNat : ℝ) < (q : ℝ) ^ L := by
    rw [hcast]
    exact (div_lt_one hp).mp hunit.2
  have hn : n.toNat < q ^ L := by exact_mod_cast hnlt
  obtain ⟨v, hvlen, hvval⟩ := exists_lsdWord_length_value hq L n.toNat hn
  refine ⟨v, hvlen, ?_, ?_⟩
  · rw [hvval, Int.toNat_of_nonneg hn0]
  · apply M.image_eq_of_mem_minimal_cylinder hq v w
      (by simpa only [hvlen] using hlen) hw
    simpa only [hvlen, hvval, hcast] using hx

/-- Paper: b:finite-window. One sufficiently large block length
realizes every member of a finite collection of prescribed minimal-image
cylinders at all rounded cube points and all allowed incoming carries.
The real approximation and the exact digit transition are both proved. -/
theorem roundedCubeInput_common_images {I : Type*} [Fintype I]
    (hq : 2 ≤ q) (a : ℕ) (k : I → ℕ) (x t : I → ℝ)
    (w : I → List (Fin q)) (hk : ∀ i, k i ≤ a)
    (hword : ∀ i, M.MinimalImage (M.image Finset.univ (w i)))
    (hpoint : ∀ i, x i + (k i : ℝ) * t i ∈ lsdWordCylinder (w i)) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ i : I,
      ∀ carry : ℕ, carry ≤ a + 1 →
        ∃ v : List (Fin q), v.length = L ∧
          (lsdWordValue v : ℤ) = roundedCubeInput (q ^ L) (x i) (t i) (k i) carry ∧
          M.image Finset.univ v = M.image Finset.univ (w i) := by
  classical
  obtain ⟨Z₀, _, hcommon⟩ := roundedCubeInput_common_scale a k x t
    (fun i => (lsdWordValue (w i) : ℝ) / (q : ℝ) ^ (w i).length)
    (fun i => ((lsdWordValue (w i) : ℝ) + 1) / (q : ℝ) ^ (w i).length) hk hpoint
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt Z₀ (show 1 < q by omega)
  let lengthBound := Finset.univ.sup fun i => (w i).length
  refine ⟨max K lengthBound, ?_⟩
  intro L hL i carry hc
  have hKL : K ≤ L := (le_max_left _ _).trans hL
  have hZ : Z₀ ≤ q ^ L := hK.le.trans (Nat.pow_le_pow_right (by omega) hKL)
  have hlen : (w i).length ≤ L :=
    (Finset.le_sup (f := fun j => (w j).length) (Finset.mem_univ i)).trans
      ((le_max_right K lengthBound).trans hL)
  apply M.integer_image_of_mem_minimal_cylinder hq (w i) L _ hlen (hword i)
  simpa only [Nat.cast_pow, lsdWordCylinder] using hcommon (q ^ L) hZ i carry hc

end Automaton
end
end GelfondSarnak.Automata
