module

public import GelfondSarnak.Local.Partition
public import GelfondSarnak.Local.CircleWindow

@[expose] public section

/-! # The common partition of the actual shifted digit grids -/

set_option autoImplicit false
noncomputable section
open Classical Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The original Q shifted grid boundaries, represented in [0,1). -/
def shiftedWindowGrid (Q : ℕ) (offset : ℝ) : Finset ℝ :=
  Finset.univ.image (fun a : Fin Q => Int.fract ((a.val : ℝ) / Q - offset))

theorem shiftedWindowGrid_card (Q : ℕ) (offset : ℝ) :
    (shiftedWindowGrid Q offset).card ≤ Q := by
  exact Finset.card_image_le.trans_eq (by simp)

theorem shiftedWindowGrid_bounded (Q : ℕ) (offset : ℝ) {a : ℝ}
    (ha : a ∈ shiftedWindowGrid Q offset) : 0 ≤ a ∧ a < 1 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Every integer crossing in the fundamental interval is an original grid boundary. -/
theorem integral_crossing_mem_grid {Q : ℕ} (hQ : 0 < Q) (offset : ℝ) (z : ℤ)
    (ht : 0 ≤ (z : ℝ) / Q - offset) (htone : (z : ℝ) / Q - offset < 1) :
    (z : ℝ) / Q - offset ∈ shiftedWindowGrid Q offset := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hrem : 0 ≤ z % (Q : ℤ) := Int.emod_nonneg _ (by omega)
  have hremQ : z % (Q : ℤ) < Q := Int.emod_lt_of_pos _ hQz
  let a : Fin Q := ⟨(z % (Q : ℤ)).toNat, by omega⟩
  have ha : (a.val : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg hrem
  have hz : (z : ℝ) = (z / (Q : ℤ) : ℤ) * (Q : ℝ) + (a.val : ℝ) := by
    have h := Int.ediv_mul_add_emod z (Q : ℤ)
    rw [← ha] at h
    exact_mod_cast h.symm
  have heq : (z : ℝ) / Q - offset =
      ((a.val : ℝ) / Q - offset) + (z / (Q : ℤ) : ℤ) := by
    rw [hz]
    field_simp
    ring
  apply Finset.mem_image.mpr
  refine ⟨a, Finset.mem_univ _, ?_⟩
  have hfract := Int.fract_eq_self.mpr ⟨ht, htone⟩
  rw [heq, Int.fract_add_intCast] at hfract
  exact hfract.trans heq.symm

/-- A changed readout between ordered points crosses an original grid boundary. -/
theorem changed_readout_crosses_grid {Q : ℕ} (hQ : 0 < Q) (offset x y : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (hne : windowReadout Q (x + offset) ≠ windowReadout Q (y + offset)) :
    ∃ t ∈ shiftedWindowGrid Q offset, x < t ∧ t ≤ y := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hfloor : ⌊(Q : ℝ) * (x + offset)⌋ ≠ ⌊(Q : ℝ) * (y + offset)⌋ := by
    intro heq
    apply hne
    rw [windowReadout_eq_floor_emod hQ, windowReadout_eq_floor_emod hQ, heq]
  have hle : ⌊(Q : ℝ) * (x + offset)⌋ ≤ ⌊(Q : ℝ) * (y + offset)⌋ :=
    Int.floor_mono (by nlinarith)
  have hsucc : ⌊(Q : ℝ) * (x + offset)⌋ + 1 ≤ ⌊(Q : ℝ) * (y + offset)⌋ := by omega
  let z : ℤ := ⌊(Q : ℝ) * (x + offset)⌋ + 1
  let t : ℝ := (z : ℝ) / Q - offset
  have hzleft : (Q : ℝ) * (x + offset) < (z : ℝ) := by
    simpa only [z, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one ((Q : ℝ) * (x + offset))
  have hzright : (z : ℝ) ≤ (Q : ℝ) * (y + offset) := by
    exact le_trans (by exact_mod_cast hsucc) (Int.floor_le _)
  have htrel : (Q : ℝ) * (t + offset) = z := by
    dsimp [t]
    field_simp
    ring
  have hxt : x < t := by nlinarith
  have hty : t ≤ y := by nlinarith
  refine ⟨t, integral_crossing_mem_grid hQ offset z (hx.trans hxt.le) (hty.trans_lt hy), hxt, hty⟩

/-- The single common boundary set; its size is a sum of grid sizes. -/
def windowPartition {ι : Type*} (s : Finset ι) (Q : ι → ℕ) (offset : ι → ℝ) : CirclePartition where
  points := insert 0 (insert 1 (s.biUnion (fun i => shiftedWindowGrid (Q i) (offset i))))
  zero_mem := Finset.mem_insert_self _ _
  one_mem := by simp
  bounded := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_biUnion] at ha
    rcases ha with rfl | rfl | ⟨i, _, hi⟩
    · norm_num
    · norm_num
    · exact ⟨(shiftedWindowGrid_bounded _ _ hi).1, (shiftedWindowGrid_bounded _ _ hi).2.le⟩

theorem windowPartition_grid_subset {ι : Type*} (s : Finset ι) (Q : ι → ℕ)
    (offset : ι → ℝ) {i : ι} (hi : i ∈ s) :
    shiftedWindowGrid (Q i) (offset i) ⊆ (windowPartition s Q offset).points := by
  intro a ha
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hi, ha⟩))

/-- Paper: lower elimination in b:local-window.
The actual common partition has at most two plus the sum of all original grid sizes. -/
theorem windowPartition_card_le {ι : Type*} (s : Finset ι) (Q : ι → ℕ) (offset : ι → ℝ) :
    (windowPartition s Q offset).points.card ≤ 2 + ∑ i ∈ s, Q i := by
  have h₀ := Finset.card_insert_le (0 : ℝ)
    (insert 1 (s.biUnion (fun i => shiftedWindowGrid (Q i) (offset i))))
  have h₁ := Finset.card_insert_le (1 : ℝ) (s.biUnion (fun i => shiftedWindowGrid (Q i) (offset i)))
  have h₂ : (s.biUnion (fun i => shiftedWindowGrid (Q i) (offset i))).card ≤ ∑ i ∈ s, Q i :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => shiftedWindowGrid_card _ _))
  change (insert 0 (insert 1 (s.biUnion (fun i => shiftedWindowGrid (Q i) (offset i))))).card ≤ _
  omega

/-- Every actual shifted readout is constant on each cell of the common partition. -/
theorem windowReadout_cell_constant {ι : Type*} (s : Finset ι) (Q : ι → ℕ)
    (offset : ι → ℝ) {i : ι} (hi : i ∈ s) (hQ : 0 < Q i)
    (a : (windowPartition s Q offset).points) (x : ℝ) (hax : a.val ≤ x)
    (hxnext : x < (windowPartition s Q offset).next a.val) :
    windowReadout (Q i) (x + offset i) = windowReadout (Q i) (a.val + offset i) := by
  let P := windowPartition s Q offset
  have ha : 0 ≤ a.val := (P.bounded a.val a.property).1
  have hxone : x < 1 := hxnext.trans_le (P.next_le_one a.val)
  by_contra hn
  obtain ⟨t, ht, hat, htx⟩ := changed_readout_crosses_grid hQ (offset i) a.val x ha hax hxone (Ne.symm hn)
  have hmem : t ∈ P.points := windowPartition_grid_subset s Q offset hi ht
  have hnxt : P.next a.val ≤ t := P.next_le_of_mem hmem hat
  exact (not_lt_of_ge (hnxt.trans htx)) hxnext

end GelfondSarnak.Local
