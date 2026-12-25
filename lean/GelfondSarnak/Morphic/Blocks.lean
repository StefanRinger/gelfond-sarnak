import GelfondSarnak.Morphic.Statements
import Mathlib.Analysis.Complex.Basic

/-!
# Interval partitions and rotation tags (Appendix E, proof of `d:block`)

For the left endpoints `S` of a partition of `[1,N]` into intervals, `blockStart S n`
is the left endpoint of the block containing `n`. The blocks are exactly the
fibres of `blockStart`, so sums over `[1,N]` regroup into block sums. Each
complex number is rotated by one of the four tags `±1, ±i` to have real part at
least half its absolute value.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open scoped BigOperators

/-- The left endpoint of the block containing `n`: the largest element of `S`
not exceeding `n` (zero if there is none). -/
def blockStart (S : Finset ℕ) (n : ℕ) : ℕ := (S.filter (· ≤ n)).sup id

theorem blockStart_le (S : Finset ℕ) (n : ℕ) : blockStart S n ≤ n :=
  Finset.sup_le fun s hs => (Finset.mem_filter.mp hs).2

theorem blockStart_mem {S : Finset ℕ} {n : ℕ} (h1 : 1 ∈ S) (hn : 1 ≤ n) :
    blockStart S n ∈ S := by
  have hne : (S.filter (· ≤ n)).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1, hn⟩⟩
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [blockStart, heq]
  exact (Finset.mem_filter.mp hi).1

theorem le_blockStart {S : Finset ℕ} {n s : ℕ} (hs : s ∈ S) (hsn : s ≤ n) :
    s ≤ blockStart S n :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hs, hsn⟩)

theorem blockStart_succ {S : Finset ℕ} {n : ℕ} (h : n + 1 ∉ S) :
    blockStart S (n + 1) = blockStart S n := by
  unfold blockStart
  congr 1
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hs, hsn⟩
    refine ⟨hs, ?_⟩
    rcases Nat.lt_or_ge s (n + 1) with h' | h'
    · omega
    · exfalso
      have hs' : s = n + 1 := by omega
      exact h (hs' ▸ hs)
  · rintro ⟨hs, hsn⟩
    exact ⟨hs, by omega⟩

theorem nextStart_le {S : Finset ℕ} {N a : ℕ} (hS : IsIntervalPartitionStarts S N) :
    nextStart S N a ≤ N + 1 := by
  unfold nextStart
  split_ifs with hne
  · have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    have := Finset.mem_Icc.mp (hS.1 hm.1)
    omega
  · exact le_rfl

/-- The blocks are the fibres of `blockStart` over `[1,N]`. -/
theorem filter_blockStart_eq_block {S : Finset ℕ} {N a : ℕ} (hS : IsIntervalPartitionStarts S N)
    (hN : 1 ≤ N) (ha : a ∈ S) :
    (Finset.Icc 1 N).filter (fun n => blockStart S n = a) = block S N a := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, block, Finset.mem_Ico]
  have haI := Finset.mem_Icc.mp (hS.1 ha)
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hbs⟩
    refine ⟨by rw [← hbs]; exact blockStart_le S n, ?_⟩
    unfold nextStart
    split_ifs with hne
    · by_contra hcon
      push_neg at hcon
      have hm := Finset.min'_mem _ hne
      rw [Finset.mem_filter] at hm
      have := le_blockStart hm.1 hcon
      omega
    · omega
  · rintro ⟨han, hnn⟩
    have hnext := nextStart_le (a := a) hS
    refine ⟨⟨by omega, by omega⟩, le_antisymm ?_ (le_blockStart ha han)⟩
    apply Finset.sup_le
    intro s hs
    show s ≤ a
    rw [Finset.mem_filter] at hs
    by_contra hcon
    push_neg at hcon
    have hmem : s ∈ S.filter (fun s => a < s) := Finset.mem_filter.mpr ⟨hs.1, hcon⟩
    have : nextStart S N a ≤ s := by
      unfold nextStart
      rw [dif_pos ⟨s, hmem⟩]
      exact Finset.min'_le _ _ hmem
    have := hs.2
    omega

theorem blockStart_of_mem_block {S : Finset ℕ} {N a n : ℕ} (hS : IsIntervalPartitionStarts S N)
    (hN : 1 ≤ N) (ha : a ∈ S) (hn : n ∈ block S N a) : blockStart S n = a := by
  rw [← filter_blockStart_eq_block hS hN ha, Finset.mem_filter] at hn
  exact hn.2

theorem one_le_of_mem_block {S : Finset ℕ} {N a n : ℕ} (hS : IsIntervalPartitionStarts S N)
    (ha : a ∈ S) (hn : n ∈ block S N a) : 1 ≤ n := by
  have := (Finset.mem_Icc.mp (hS.1 ha)).1
  have := (Finset.mem_Ico.mp hn).1
  omega

/-- Sums over `[1,N]` regroup into block sums. -/
theorem sum_Icc_eq_sum_blocks {S : Finset ℕ} {N : ℕ} (hS : IsIntervalPartitionStarts S N)
    (hN : 1 ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ a ∈ S, ∑ n ∈ block S N a, f n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := blockStart S) (t := S)
    (fun n hn => blockStart_mem (hS.2 hN) (Finset.mem_Icc.mp hn).1)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [filter_blockStart_eq_block hS hN ha]

/-! ### Rotation tags -/

/-- The four rotation tags `{1, -1, i, -i}`. -/
def tagSet : Set ℂ := {1, -1, Complex.I, -Complex.I}

theorem tagSet_finite : tagSet.Finite :=
  (((Set.finite_singleton _).insert _).insert _).insert _

theorem norm_le_one_of_mem_tagSet {τ : ℂ} (h : τ ∈ tagSet) : ‖τ‖ ≤ 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem exists_tag (s : ℂ) : ∃ τ ∈ tagSet, ‖s‖ / 2 ≤ (τ * s).re := by
  have hn := Complex.norm_le_abs_re_add_abs_im s
  rcases le_total |s.im| |s.re| with h | h
  · rcases le_total 0 s.re with h0 | h0
    · refine ⟨1, by simp [tagSet], ?_⟩
      rw [abs_of_nonneg h0] at h hn
      rw [one_mul]
      linarith
    · refine ⟨-1, by simp [tagSet], ?_⟩
      rw [abs_of_nonpos h0] at h hn
      have : ((-1 : ℂ) * s).re = -s.re := by simp
      rw [this]
      linarith
  · rcases le_total 0 s.im with h0 | h0
    · refine ⟨-Complex.I, by simp [tagSet], ?_⟩
      rw [abs_of_nonneg h0] at h hn
      have : (-Complex.I * s).re = s.im := by simp [Complex.mul_re]
      rw [this]
      linarith
    · refine ⟨Complex.I, by simp [tagSet], ?_⟩
      rw [abs_of_nonpos h0] at h hn
      have : (Complex.I * s).re = -s.im := by simp [Complex.mul_re]
      rw [this]
      linarith

/-- A tag rotating `s` into the half plane `Re ≥ |s|/2`. -/
noncomputable def tagOf (s : ℂ) : ℂ := Classical.choose (exists_tag s)

theorem tagOf_mem (s : ℂ) : tagOf s ∈ tagSet := (Classical.choose_spec (exists_tag s)).1

theorem re_tagOf_mul (s : ℂ) : ‖s‖ / 2 ≤ (tagOf s * s).re :=
  (Classical.choose_spec (exists_tag s)).2

end GelfondSarnak.Morphic
