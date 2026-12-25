import GelfondSarnak.Automata.RoundedImages
import GelfondSarnak.Automata.ProgressionBand
import GelfondSarnak.Automata.FixedLSDWords
import GelfondSarnak.Automata.ResetProbability

/-!
# One common block length for the actual control families

The upper controls may have different lengths. Their lower cuts are all
derived from the same total length, and every large enough total length
works simultaneously. The exact rounded words, their prescribed minimal
images, the reset length, and the protection budget retain this ordering
of quantifiers.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open scoped Topology

/-- Paper: b:finite-window. One reset length works for every fixed
machine, and continues to work for every larger reset length. -/
theorem exists_common_reset_length {O : Type*} [Fintype O]
    {q : ℕ} (hq : 1 ≤ q) (length : O → ℕ) (hlength : ∀ o, 0 < length o)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ o, resetProbability q (length o) L < delta := by
  have hevent (o : O) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      resetProbability q (length o) L < delta :=
    eventually_atTop.1 ((tendsto_order.1
      (resetProbability_tendsto_zero hq (hlength o))).2 delta hdelta)
  choose threshold hthreshold using hevent
  refine ⟨Finset.univ.sup threshold + 1, by omega, ?_⟩
  intro L hL o
  apply hthreshold o L
  have h := Finset.le_sup (f := threshold) (Finset.mem_univ o)
  omega

/-- Paper: b:finite-window. After fixing the reset length, a common
high-zero padding makes every permitted addition smaller than the high
test margin. The exponent is natural and never uses truncated negative
subtraction to represent a negative real exponent. -/
theorem exists_common_high_padding {q : ℕ} (hq : 2 ≤ q)
    (L : ℕ) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ m : ℕ, L < m ∧ 4 < delta * (q ^ (m - L) : ℕ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (4 / delta) hqR
  have hpow : (q : ℝ) ^ K ≤ (q : ℝ) ^ (K + 1) :=
    pow_le_pow_right₀ hqR.le (by omega)
  refine ⟨L + (K + 1), by omega, ?_⟩
  have hbudget : 4 < delta * (q : ℝ) ^ (K + 1) := by
    have h := (div_lt_iff₀ hdelta).mp (hK.trans_le hpow)
    simpa only [mul_comm] using h
  simpa only [Nat.add_sub_cancel_left, Nat.cast_pow] using hbudget

/-- Paper: b:finite-window. The same high padding protects every
larger total block length. This is the original high margin at that
block length, not an asymptotically substituted margin. -/
theorem common_high_padding_bound {q : ℕ} (hq : 0 < q)
    {L m b : ℕ} (hLm : L ≤ m) (hmb : m ≤ b) (delta : ℝ)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ)) :
    4 * (q ^ (b - m) : ℕ) < delta * (q ^ (b - L) : ℕ) := by
  have hpositive : (0 : ℝ) < (q ^ (b - m) : ℕ) := by
    exact_mod_cast (pow_pos hq (b - m))
  have h := mul_lt_mul_of_pos_left hpadding hpositive
  have hexponents : (b - m) + (m - L) = b - L := by omega
  rw [← hexponents, pow_add, Nat.cast_mul]
  nlinarith

/-- Paper: b:finite-window. One sufficiently large total length
accommodates every upper word and every local threshold, with a uniform
positive protection budget below all middle buffers. -/
theorem exists_common_control_block_length {C : Type*} [Fintype C]
    {q : ℕ} (hq : 2 ≤ q) (m L : ℕ) (upperLength threshold : C → ℕ)
    (delta target : ℝ) (hdelta : 0 < delta) :
    ∃ b₀ : ℕ, m + L ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∀ c : C,
      m + upperLength c + L ≤ b ∧
      threshold c ≤ b - m - upperLength c ∧
      target < delta * (q ^ (b - m - upperLength c - L) : ℕ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (target / delta) hqR
  let U := Finset.univ.sup upperLength
  let T := Finset.univ.sup threshold
  refine ⟨m + U + L + K + T, by omega, ?_⟩
  intro b hb c
  have hu : upperLength c ≤ U := Finset.le_sup (Finset.mem_univ c)
  have ht : threshold c ≤ T := Finset.le_sup (Finset.mem_univ c)
  have hk : K ≤ b - m - upperLength c - L := by omega
  refine ⟨by omega, by omega, ?_⟩
  have hpow : (q : ℝ) ^ K ≤ (q : ℝ) ^ (b - m - upperLength c - L) :=
    pow_le_pow_right₀ hqR.le hk
  have h := (div_lt_iff₀ hdelta).mp (hK.trans_le hpow)
  simpa only [Nat.cast_pow, mul_comm] using h

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper: b:finite-window. The rounded input is represented by its
actual canonical LSD word, and not only by an existential word with a
compatible image. -/
theorem canonical_rounded_word_image {qLength : ℕ} (hq : 2 ≤ q)
    (n : ℤ) (w v : List (Fin q)) (hvlength : v.length = qLength)
    (hvvalue : (lsdWordValue v : ℤ) = n)
    (hvimage : M.image Finset.univ v = M.image Finset.univ w) :
    0 ≤ n ∧ n.toNat < q ^ qLength ∧
      M.image Finset.univ (fixedLSDWord (by omega) qLength n.toNat) =
        M.image Finset.univ w := by
  have hn : n.toNat = lsdWordValue v := by rw [← hvvalue]; rfl
  have hword : fixedLSDWord (by omega) qLength n.toNat = v :=
    fixedLSDWord_eq_of_exact_value hq qLength n.toNat v hvlength hn.symm
  refine ⟨by rw [← hvvalue]; exact Int.natCast_nonneg _, ?_, ?_⟩
  · rw [hn, ← hvlength]
    exact lsdWordValue_lt hq v
  · rw [hword]
    exact hvimage

/-- Paper: b:finite-window, b:aut-vertex-tuples. All control families
use a single total block length, while each keeps its actual upper-word
length and hence its own lower cut. The same length realizes every
rounded cube point and every admissible incoming carry by the canonical
word and preserves all prescribed minimal images. It also supplies the
common quantitative middle-buffer budget. -/
theorem roundedCubeInput_one_common_block {C I : Type*} [Fintype C] [Fintype I]
    (hq : 2 ≤ q) (a m L : ℕ) (family : I → C) (upperLength : C → ℕ)
    (k : I → ℕ) (x t : I → ℝ) (w : I → List (Fin q))
    (hk : ∀ i, k i ≤ a)
    (hword : ∀ i, M.MinimalImage (M.image Finset.univ (w i)))
    (hpoint : ∀ i, x i + (k i : ℝ) * t i ∈ lsdWordCylinder (w i))
    (delta target : ℝ) (hdelta : 0 < delta) :
    ∃ b₀ : ℕ, m + L ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      (∀ c : C, m + upperLength c + L ≤ b ∧
        target < delta * (q ^ (b - m - upperLength c - L) : ℕ)) ∧
      ∀ (i : I) (carry : ℕ), carry ≤ a + 1 →
        let lowerLength := b - m - upperLength (family i)
        let n := roundedCubeInput (q ^ lowerLength) (x i) (t i) (k i) carry
        0 ≤ n ∧ n.toNat < q ^ lowerLength ∧
          M.image Finset.univ (fixedLSDWord (by omega) lowerLength n.toNat) =
            M.image Finset.univ (w i) := by
  obtain ⟨threshold, hthreshold⟩ :=
    M.roundedCubeInput_common_images hq a k x t w hk hword hpoint
  obtain ⟨b₀, hb₀, hb⟩ := exists_common_control_block_length hq m L upperLength
    (fun _ => threshold) delta target hdelta
  refine ⟨b₀, hb₀, ?_⟩
  intro b hlarge
  refine ⟨fun c => ⟨(hb b hlarge c).1, (hb b hlarge c).2.2⟩, ?_⟩
  intro i carry hcarry
  obtain ⟨v, hlength, hvalue, himage⟩ :=
    hthreshold (b - m - upperLength (family i)) (hb b hlarge (family i)).2.1 i carry hcarry
  exact M.canonical_rounded_word_image hq _ (w i) v hlength hvalue himage

end Automaton

/-- Paper: b:finite-window. The shared progression band protects all
its subprogression vertices and flat choices after including the original
incoming carry. The two budgets are on the original band and do not
multiply by the number of progression indices or cube vertices. -/
theorem naturalFloor_progression_protected_band
    (Z Z₀ n j k carry : ℕ) (x₀ t delta : ℝ)
    (hx : 0 ≤ x₀) (ht : 0 ≤ t) (hjk : j + k ≤ n)
    (hspan : (Z : ℝ) * ((n : ℝ) * t) ≤ delta * (Z₀ : ℝ))
    (hcarry : (carry : ℝ) + 1 ≤ delta * (Z₀ : ℝ)) :
    let A := (⌊(Z : ℝ) * (x₀ + (j : ℝ) * t)⌋).toNat
    let B := (⌊(Z : ℝ) * x₀⌋).toNat
    let P := (⌊(Z : ℝ) * t⌋).toNat
    B ≤ A ∧ ((A - B + k * P + carry : ℕ) : ℝ) < 2 * delta * (Z₀ : ℝ) := by
  have h := naturalFloor_progression_band Z n j k carry x₀ t hx ht hjk
  dsimp only at h ⊢
  refine ⟨h.1, ?_⟩
  linarith [h.2]

end
end GelfondSarnak.Automata
