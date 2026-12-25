import GelfondSarnak.Power.OriginalRowCoordinates
import GelfondSarnak.Power.OriginalRowScales
import GelfondSarnak.Power.SeparatedColumnDominance

/-! # Exact grouping of actual original power-row columns

Every projected frequency comes from its genuine positive Taylor row.
Missing rows contribute zero, and a nonzero original frequency provides
an actual occupied column with an actual least occupied position order.
The final identity keeps the original modulus, multipliers and scales.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The frequency of the genuine row in one h+j column, or zero if that
row does not belong to the prescribed original family. -/
def originalPowerColumnFrequency {Group : Type*} {d s : ℕ}
    (order : Fin (d + 1) → ℕ)
    (frequency : OriginalPowerRowLabel Group order → ℤ)
    (column : Fin s) (h : Fin (d + 1)) (group : Group) : ℤ :=
  if valid : h.val ≤ column.val ∧ column.val - h.val < order h then
    frequency (group, ⟨h, ⟨column.val - h.val, valid.2⟩⟩)
  else 0

/-- Paper: b:sp-powerscales. The projected column frequency is
exactly the original frequency at its genuine positive Taylor row. -/
theorem originalPowerColumnFrequency_at_row {Group : Type*} {d s : ℕ}
    (order : Fin (d + 1) → ℕ)
    (frequency : OriginalPowerRowLabel Group order → ℤ)
    (column : Fin s) (h : Fin (d + 1)) (j : Fin (order h)) (group : Group)
    (hcolumn : column.val = h.val + j.val) :
    originalPowerColumnFrequency order frequency column h group = frequency (group, ⟨h, j⟩) := by
  have hvalid : h.val ≤ column.val ∧ column.val - h.val < order h := by
    have hj := j.isLt
    omega
  have hindex : (⟨column.val - h.val, hvalid.2⟩ : Fin (order h)) = j :=
    Fin.ext (show column.val - h.val = j.val by omega)
  simp only [originalPowerColumnFrequency, dif_pos hvalid, hindex]

/-- Paper: b:sp-powerscales. A nonzero projected frequency certifies
that its exact original positive Taylor row exists. -/
theorem originalPowerColumnFrequency_ne_zero_valid {Group : Type*} {d s : ℕ}
    (order : Fin (d + 1) → ℕ)
    (frequency : OriginalPowerRowLabel Group order → ℤ)
    (column : Fin s) (h : Fin (d + 1)) (group : Group)
    (hne : originalPowerColumnFrequency order frequency column h group ≠ 0) :
    h.val ≤ column.val ∧ column.val - h.val < order h := by
  by_contra hvalid
  apply hne
  exact dif_neg hvalid

/-- Paper: b:sp-powerscales. The projected nonzero frequency
comes from an actual original j, with its exact column and value. -/
theorem originalPowerColumnFrequency_ne_zero_row {Group : Type*} {d s : ℕ}
    (order : Fin (d + 1) → ℕ)
    (frequency : OriginalPowerRowLabel Group order → ℤ)
    (column : Fin s) (h : Fin (d + 1)) (group : Group)
    (hne : originalPowerColumnFrequency order frequency column h group ≠ 0) :
    ∃ j : Fin (order h), h.val + (j.val + 1) = column.val + 1 ∧
      originalPowerColumnFrequency order frequency column h group = frequency (group, ⟨h, j⟩) ∧
      frequency (group, ⟨h, j⟩) ≠ 0 := by
  have hvalid := originalPowerColumnFrequency_ne_zero_valid order frequency column h group hne
  let j : Fin (order h) := ⟨column.val - h.val, hvalid.2⟩
  have hcolumn : column.val = h.val + j.val := by dsimp only [j]; omega
  have hactual := originalPowerColumnFrequency_at_row order frequency column h j group hcolumn
  exact ⟨j, by omega, hactual, hactual ▸ hne⟩

/-- Paper: b:sp-powerscales. Projecting to an actual column
preserves the complete original real frequency cutoff, also for absent rows. -/
theorem originalPowerColumnFrequency_abs_le {Group : Type*} {d s : ℕ}
    (order : Fin (d + 1) → ℕ)
    (frequency : OriginalPowerRowLabel Group order → ℤ)
    {cutoff : ℝ} (hcutoff : 0 ≤ cutoff)
    (hfrequency : ∀ row, |(frequency row : ℝ)| ≤ cutoff)
    (column : Fin s) (h : Fin (d + 1)) (group : Group) :
    |(originalPowerColumnFrequency order frequency column h group : ℝ)| ≤ cutoff := by
  unfold originalPowerColumnFrequency
  split_ifs with hvalid
  · exact hfrequency _
  · simpa only [Int.cast_zero, abs_zero] using hcutoff

/-- Paper: b:sp-powerscales. A nonzero original frequency chooses
an actual occupied column and its actual least occupied h. All earlier
group frequencies vanish individually, before any weighted sum is formed. -/
theorem exists_originalPowerColumn_first {Group : Type*} [Fintype Group] {d s : ℕ}
    (order : Fin (d + 1) → ℕ) (horder : ∀ h, order h ≤ s - h.val)
    (frequency : OriginalPowerRowLabel Group order → ℤ) (hne : frequency ≠ 0) :
    ∃ (column : Fin s) (first : Fin (d + 1)),
      (∃ group, originalPowerColumnFrequency order frequency column first group ≠ 0) ∧
      (∀ h, h < first → ∀ group,
        originalPowerColumnFrequency order frequency column h group = 0) ∧
      first.val ≤ column.val ∧ column.val - first.val < order first := by
  have hexists : ∃ row, frequency row ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    exact hne (funext hnone)
  obtain ⟨⟨group, h, j⟩, hrow⟩ := hexists
  have hbound := horder h
  have hj := j.isLt
  let column : Fin s := ⟨h.val + j.val, by omega⟩
  have hactual := originalPowerColumnFrequency_at_row order frequency column h j group rfl
  have hprojected : originalPowerColumnFrequency order frequency column h group ≠ 0 :=
    hactual.symm ▸ hrow
  let occupied : Finset (Fin (d + 1)) := Finset.univ.filter
    (fun index => ∃ g, originalPowerColumnFrequency order frequency column index g ≠ 0)
  have hmem : h ∈ occupied :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, group, hprojected⟩
  have hnonempty : occupied.Nonempty := ⟨h, hmem⟩
  let first : Fin (d + 1) := occupied.min' hnonempty
  have hfirst : first ∈ occupied := Finset.min'_mem occupied hnonempty
  obtain ⟨firstGroup, hfirstGroup⟩ := (Finset.mem_filter.mp hfirst).2
  have hbefore (index : Fin (d + 1)) (hindex : index < first) (g : Group) :
      originalPowerColumnFrequency order frequency column index g = 0 := by
    by_contra hnonzero
    have hindexMem : index ∈ occupied :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hnonzero⟩
    have hminimal : first ≤ index := Finset.min'_le occupied index hindexMem
    exact (not_le_of_gt hindex) hminimal
  have hvalid := originalPowerColumnFrequency_ne_zero_valid order frequency column first
    firstGroup hfirstGroup
  exact ⟨column, first, ⟨firstGroup, hfirstGroup⟩, hbefore, hvalid⟩

/-- The original product of generalized binomial coefficients at h+j=l. -/
def originalPowerColumnBinomial (c : ℝ) (h l : ℕ) : ℝ :=
  powerBinomial c h * powerBinomial (c - (h : ℝ)) (l - h)

/-- The actual h coefficient in a column, using its projected original
integer frequencies and the supplied actual normalized group multipliers. -/
def originalPowerGroupedCoefficient {Group : Type*} [Fintype Group] {d s : ℕ}
    (order : Fin (d + 1) → ℕ) (c : ℝ) (ell : Group → ℝ)
    (frequency : OriginalPowerRowLabel Group order → ℤ)
    (column : Fin s) (h : Fin (d + 1)) : ℝ :=
  originalPowerColumnBinomial c h.val (column.val + 1) *
    ∑ group : Group, (originalPowerColumnFrequency order frequency column h group : ℝ) *
      (ell group) ^ (c - (h.val : ℝ))

/-- Paper: b:sp-powerscales. The actual finite positive-j sum
collapses to its unique genuine column row; an absent row contributes zero. -/
theorem originalPowerColumn_row_sum {Group : Type*} {d s : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale modulus Y : ℝ) (multiplier : Group → ℝ)
    (frequency : OriginalPowerRowLabel Group order → ℤ)
    (column : Fin s) (h : Fin (d + 1)) (group : Group) :
    (∑ j : Fin (order h), if h.val + (j.val + 1) = column.val + 1 then
      originalPowerRowAmplitude c scale modulus Y (multiplier group) h.val (j.val + 1)
        (frequency (group, ⟨h, j⟩)) else 0) =
      originalPowerRowAmplitude c scale modulus Y (multiplier group) h.val
        (column.val + 1 - h.val) (originalPowerColumnFrequency order frequency column h group) := by
  by_cases hvalid : h.val ≤ column.val ∧ column.val - h.val < order h
  · let actual : Fin (order h) := ⟨column.val - h.val, hvalid.2⟩
    have hcolumn : h.val + (actual.val + 1) = column.val + 1 := by
      dsimp only [actual]
      omega
    have horder : actual.val + 1 = column.val + 1 - h.val := by
      dsimp only [actual]
      omega
    rw [originalPowerColumnFrequency, dif_pos hvalid]
    change (∑ j : Fin (order h), if h.val + (j.val + 1) = column.val + 1 then
      originalPowerRowAmplitude c scale modulus Y (multiplier group) h.val (j.val + 1)
        (frequency (group, ⟨h, j⟩)) else 0) =
      originalPowerRowAmplitude c scale modulus Y (multiplier group) h.val
        (column.val + 1 - h.val) (frequency (group, ⟨h, actual⟩))
    rw [Finset.sum_eq_single actual]
    · rw [if_pos hcolumn, horder]
    · intro other _ hne
      have hnot : h.val + (other.val + 1) ≠ column.val + 1 := by
        intro heq
        apply hne
        apply Fin.ext
        dsimp only [actual]
        omega
      exact if_neg hnot
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · have hnot (j : Fin (order h)) : h.val + (j.val + 1) ≠ column.val + 1 := by
      intro heq
      apply hvalid
      have hj := j.isLt
      omega
    simp only [hnot, if_false, Finset.sum_const_zero, originalPowerColumnFrequency,
      dif_neg hvalid, originalPowerRowAmplitude, Int.cast_zero, zero_mul, zero_div]

/-- Paper: b:sp-powerscales. The surviving original row exposes
exactly its normalized group factor and its h-spaced original Y exponent.
The same formula remains true for absent rows because their frequency is zero. -/
theorem originalPowerColumn_row_scale_factor {Group : Type*} {d s : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale modulus : ℝ) (multiplier : Group → ℝ)
    (frequency : OriginalPowerRowLabel Group order → ℤ)
    (column : Fin s) (h : Fin (d + 1)) (group : Group)
    {X Y rho : ℝ} (hY : 0 < Y) (hmultiplier : 0 < multiplier group)
    (hscale : X = Y ^ rho) :
    originalPowerRowAmplitude c scale modulus Y (multiplier group) h.val
      (column.val + 1 - h.val) (originalPowerColumnFrequency order frequency column h group) =
      (scale / modulus) *
        (originalPowerColumnBinomial c h.val (column.val + 1) *
          (originalPowerColumnFrequency order frequency column h group : ℝ) *
            (normalizedPowerMultiplier X Y (multiplier group)) ^ (c - (h.val : ℝ))) *
        Y ^ ((c * rho - ((column.val + 1 : ℕ) : ℝ)) - (h.val : ℝ) * (rho - 1)) := by
  by_cases hvalid : h.val ≤ column.val ∧ column.val - h.val < order h
  · have htotal : h.val + (column.val + 1 - h.val) = column.val + 1 := by omega
    rw [originalPowerRowAmplitude_eq_scale_factors c scale modulus h.val
      (column.val + 1 - h.val) _ hY hmultiplier hscale,
      original_column_exponent, htotal]
    unfold originalPowerColumnBinomial
    ring
  · simp only [originalPowerColumnFrequency, dif_neg hvalid, originalPowerRowAmplitude,
      Int.cast_zero, zero_mul, mul_zero, zero_div]

/-- Paper: b:sp-powerscales. The actual original column amplitude
is exactly its grouped h sum with the original scale/modulus factor.
Only genuine positive-j rows are summed; no representation or amplitude
estimate is assumed and no missing row is added. -/
theorem originalPowerColumnAmplitude_eq_grouped {Group : Type*} [Fintype Group] {d s : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale modulus : ℝ) (multiplier : Group → ℝ)
    (frequency : OriginalPowerRowLabel Group order → ℤ)
    {X Y rho : ℝ} (hY : 0 < Y) (hmultiplier : ∀ group, 0 < multiplier group)
    (hscale : X = Y ^ rho) (column : Fin s) :
    originalPowerColumnAmplitude s c scale modulus Y
      (fun row : OriginalPowerRowLabel Group order => multiplier (originalPowerRowGroup row))
      originalPowerRowH originalPowerRowJ frequency column =
      (scale / modulus) * separatedPowerColumn
        (originalPowerGroupedCoefficient order c
          (fun group => normalizedPowerMultiplier X Y (multiplier group)) frequency column)
        Y (c * rho - ((column.val + 1 : ℕ) : ℝ)) (rho - 1) := by
  simp only [originalPowerColumnAmplitude, OriginalPowerRowLabel,
    Fintype.sum_prod_type, Fintype.sum_sigma, originalPowerRowGroup,
    originalPowerRowH, originalPowerRowJ]
  simp_rw [originalPowerColumn_row_sum]
  rw [Finset.sum_comm]
  simp only [separatedPowerColumn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [originalPowerGroupedCoefficient, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro group _
  simpa only [mul_assoc] using originalPowerColumn_row_scale_factor order c scale modulus
    multiplier frequency column h group hY (hmultiplier group) hscale

end GelfondSarnak.PowerTransfer
