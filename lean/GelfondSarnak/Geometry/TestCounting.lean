module

public import GelfondSarnak.Geometry.UpperAsymptotic

@[expose] public section

/-! # Exact frequency-box sizes and finite unions of upper tests -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Classical
open scoped BigOperators

/-- Paper: b:mb-upper. The complete integer frequency window, including zero. -/
def frequencyWindow (B : ℝ) : Finset ℤ := Finset.Icc (-(⌊B⌋₊ : ℤ)) (⌊B⌋₊ : ℤ)

/-- Paper: b:mb-upper. The finite window retains exactly the prescribed real frequency inequality.
-/
theorem mem_frequencyWindow {B : ℝ} (hB : 0 ≤ B) (n : ℤ) :
    n ∈ frequencyWindow B ↔ |(n : ℝ)| ≤ B := by
  rw [frequencyWindow, Finset.mem_Icc, abs_le]
  have hfloor : (⌊B⌋₊ : ℤ) = ⌊B⌋ := Int.natCast_floor_eq_floor hB
  rw [hfloor]
  constructor
  · intro hn
    have hupper := Int.le_floor.mp hn.2
    have hneg : -n ≤ ⌊B⌋ := by omega
    have hlower := Int.le_floor.mp hneg
    push_cast at hlower
    exact ⟨by linarith, hupper⟩
  · intro hn
    have hupper := Int.le_floor.mpr hn.2
    have hneg : ((-n : ℤ) : ℝ) ≤ B := by push_cast; linarith
    have hlower := Int.le_floor.mpr hneg
    exact ⟨by omega, hupper⟩

/-- Paper: b:mb-upper. The complete signed frequency window has exactly `2 floor B + 1` entries. -/
theorem card_frequencyWindow (B : ℝ) : (frequencyWindow B).card = 2 * ⌊B⌋₊ + 1 := by
  unfold frequencyWindow
  rw [Int.card_Icc]
  omega

/-- Paper: b:mb-upper. The frequency-window size is at most three times its real cutoff. -/
theorem card_frequencyWindow_le {B : ℝ} (hB : 1 ≤ B) :
    ((frequencyWindow B).card : ℝ) ≤ 3 * B := by
  rw [card_frequencyWindow]
  push_cast
  have hfloor : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (zero_le_one.trans hB)
  linarith

/-- Paper: b:mb-upper. A pair of signed frequencies and finitely many structural tests costs at most
nine times the square cutoff. -/
theorem test_index_card_le {ι : Type*} [Fintype ι] {B : ℝ} (hB : 1 ≤ B) :
    (Fintype.card (ι × ↥(frequencyWindow B) × ↥(frequencyWindow B)) : ℝ) ≤
      9 * (Fintype.card ι : ℝ) * B ^ 2 := by
  have hcard := card_frequencyWindow_le hB
  have hcard0 : (0 : ℝ) ≤ (frequencyWindow B).card := Nat.cast_nonneg _
  have hsq := mul_self_le_mul_self hcard0 hcard
  have h := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ Fintype.card ι by positivity)
  simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  nlinarith only [h]

/-- Paper: b:mb-upper. A union of boundedly many frequency tests has the required `N^(-3ν)`
exceptional mass. -/
theorem uniform_test_union_count {κ : Type*} [Fintype κ] {L : ℕ} (hL : 0 < L)
    {N nu K : ℝ} (hN : 0 < N) (event : κ → Fin L → Prop)
    (hcard : (Fintype.card κ : ℝ) ≤ K * N ^ (2 * nu))
    (hevent : ∀ j, ((Finset.univ.filter (event j)).card : ℝ) / L ≤ 7 * N ^ (-5 * nu)) :
    ((Finset.univ.filter (fun i : Fin L => ∃ j, event j i)).card : ℝ) / L ≤ 7 * K * N ^ (-3 * nu) := by
  letI : NeZero L := ⟨hL.ne'⟩
  have h := finite_event_union_bound (FiniteLaw.uniform (Fin L)) event
    (fun _ => 7 * N ^ (-5 * nu)) (fun j => by
      rw [uniform_event_card, Fintype.card_fin]
      exact hevent j)
  rw [uniform_event_card, Fintype.card_fin] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply h.trans
  have hcard' := mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤ 7 * N ^ (-5 * nu))
  have heq : N ^ (2 * nu) * N ^ (-5 * nu) = N ^ (-3 * nu) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  calc
    (Fintype.card κ : ℝ) * (7 * N ^ (-5 * nu)) ≤ K * N ^ (2 * nu) * (7 * N ^ (-5 * nu)) := hcard'
    _ = _ := by rw [show K * N ^ (2 * nu) * (7 * N ^ (-5 * nu)) =
      7 * K * (N ^ (2 * nu) * N ^ (-5 * nu)) by ring, heq]

/-- Paper: b:mb-upper. Uniform control of each second-multiplier fiber also controls the original
pair law. -/
theorem paired_test_union_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    (outer : FiniteLaw ι) {L : ℕ} (hL : 0 < L) {N nu K : ℝ} (hN : 0 < N)
    (event : κ → ι → Fin L → Prop)
    (hcard : (Fintype.card κ : ℝ) ≤ K * N ^ (2 * nu))
    (hevent : ∀ a j, ((Finset.univ.filter (event j a)).card : ℝ) / L ≤ 7 * N ^ (-5 * nu)) :
    letI : NeZero L := ⟨hL.ne'⟩
    (outer.prod (FiniteLaw.uniform (Fin L))).real
      (fun z => if ∃ j, event j z.1 z.2 then 1 else 0) ≤ 7 * K * N ^ (-3 * nu) := by
  letI : NeZero L := ⟨hL.ne'⟩
  rw [FiniteLaw.prod_real]
  apply outer.real_le_const
  intro a
  rw [uniform_event_card, Fintype.card_fin]
  exact uniform_test_union_count hL hN (fun j => event j a) hcard (hevent a)

end GelfondSarnak.TestGeometry
