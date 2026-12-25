import GelfondSarnak.AutomaticOrbits.DilationTwoStatements
import GelfondSarnak.Local.OriginalCellMeanSubstitution
import GelfondSarnak.Local.UpperCellPopulationElimination

/-!
# Two-readout window values

Paper, `appendices/integer-fixed.tex`, "A pure power plus a constant" and "Changes to local
elimination for two readouts": at each window `(a,h)` the two actual readouts of
the model `U` have arguments `c U(z)/Q_a^h + (C+b_a)/Q_a^h` and `d U(z)/Q_a^h + (C+b_a)/Q_a^h`.

* `twoReadoutWindow`: the product of the two readouts of one window, as a function of the
  integer argument, for an arbitrary index type of windows with an arbitrary phase per window.
* `twoReadoutTable`, `twoReadoutMultiplier`, `twoReadoutPhase`: the same value as a product of
  two ordinary cell windows indexed by `κ × Fin 2`; the phase of the readout `e ∈ {c,d}` is
  `e·φ + σ` ("For `e ∈ {c,d}` the true affine part has slope `ev`").
* `windowReadout_mul_eq_mod`, `windowReadout_div_refine`: `⌊Q{ey}⌋ = ⌊eQ{y}⌋ mod Q` and
  `⌊R{y}⌋ = ⌊RM{y}⌋ / M`. Hence a dilated readout is a cell function of the undilated argument
  at the radix `eQ`, and all retained readouts are cell functions at one common radix
  ("each cell pulls back to `c` arcs under multiplication by `c`").
* `dilTwoWindowProduct_eq_windows`: the two-readout product is the product of the
  two-readout window functions over the original full windows.
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Targets Parameters Local

/-! ## Readout identities -/

/-- Paper, `integer-fixed.tex`: a readout of a dilated argument is the reduction
modulo `Q` of the readout of the undilated argument at the radix `eQ`. -/
theorem windowReadout_mul_eq_mod {Q e : ℕ} (hQ : 0 < Q) (he : 0 < e) (y : ℝ) :
    windowReadout Q ((e : ℝ) * y) = windowReadout (e * Q) y % Q := by
  unfold windowReadout
  set f := Int.fract y with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg y
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have her : (0 : ℝ) < e := by exact_mod_cast he
  set k := ⌊((e * Q : ℕ) : ℝ) * f⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  have hey : Int.fract ((e : ℝ) * y) = Int.fract ((e : ℝ) * f) := by
    conv_lhs => rw [← Int.fract_add_floor y]
    rw [← hf, mul_add, show (e : ℝ) * (⌊y⌋ : ℝ) = (((e : ℤ) * ⌊y⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast]
  have hkle : (k : ℝ) ≤ (e : ℝ) * Q * f := by
    have := Int.floor_le (((e * Q : ℕ) : ℝ) * f)
    rw [← hk] at this
    push_cast at this
    linarith
  have hklt : (e : ℝ) * Q * f < k + 1 := by
    have := Int.lt_floor_add_one (((e * Q : ℕ) : ℝ) * f)
    rw [← hk] at this
    push_cast at this
    linarith
  have hdiv := Int.emod_add_mul_ediv k (Q : ℤ)
  have hmod0 : 0 ≤ k % (Q : ℤ) := Int.emod_nonneg k (by exact_mod_cast hQ.ne')
  have hmodlt : k % (Q : ℤ) < Q := Int.emod_lt_of_pos k (by exact_mod_cast hQ)
  have hfloor : ⌊(e : ℝ) * f⌋ = k / (Q : ℤ) := by
    rw [Int.floor_eq_iff]
    have hdivR : (k : ℝ) = ((k % (Q : ℤ) : ℤ) : ℝ) + (Q : ℝ) * ((k / (Q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hdiv.symm
    have hm0 : (0 : ℝ) ≤ ((k % (Q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmod0
    have hm1 : ((k % (Q : ℤ) : ℤ) : ℝ) + 1 ≤ Q := by
      have : k % (Q : ℤ) + 1 ≤ Q := hmodlt
      exact_mod_cast this
    constructor
    · by_contra hcon
      push Not at hcon
      have h1 : (Q : ℝ) * ((e : ℝ) * f) < (Q : ℝ) * ((k / (Q : ℤ) : ℤ) : ℝ) :=
        mul_lt_mul_of_pos_left hcon hQr
      nlinarith
    · by_contra hcon
      push Not at hcon
      have h1 : (Q : ℝ) * (((k / (Q : ℤ) : ℤ) : ℝ) + 1) ≤ (Q : ℝ) * ((e : ℝ) * f) :=
        mul_le_mul_of_nonneg_left hcon hQr.le
      nlinarith
  have hmain : ⌊(Q : ℝ) * Int.fract ((e : ℝ) * f)⌋ = k % (Q : ℤ) := by
    rw [Int.fract, mul_sub, hfloor,
      show (Q : ℝ) * ((k / (Q : ℤ) : ℤ) : ℝ) = (((Q : ℤ) * (k / (Q : ℤ)) : ℤ) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast,
      show (Q : ℝ) * ((e : ℝ) * f) = ((e * Q : ℕ) : ℝ) * f by push_cast; ring, ← hk]
    omega
  rw [hey, hmain]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk0
  rw [hn, Int.toNat_natCast, ← Int.natCast_mod, Int.toNat_natCast]

/-- A readout at the radix `R` is the quotient of the readout at the finer radix `RM`. -/
theorem windowReadout_div_refine {R M : ℕ} (hR : 0 < R) (hM : 0 < M) (y : ℝ) :
    windowReadout R y = windowReadout (R * M) y / M := by
  unfold windowReadout
  set f := Int.fract y
  have hf0 : 0 ≤ f := Int.fract_nonneg y
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set k := ⌊((R * M : ℕ) : ℝ) * f⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  have hkle : (k : ℝ) ≤ (R : ℝ) * M * f := by
    have := Int.floor_le (((R * M : ℕ) : ℝ) * f)
    rw [← hk] at this
    push_cast at this
    linarith
  have hklt : (R : ℝ) * M * f < k + 1 := by
    have := Int.lt_floor_add_one (((R * M : ℕ) : ℝ) * f)
    rw [← hk] at this
    push_cast at this
    linarith
  have hdiv := Int.emod_add_mul_ediv k (M : ℤ)
  have hmod0 : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (by exact_mod_cast hM.ne')
  have hmodlt : k % (M : ℤ) < M := Int.emod_lt_of_pos k (by exact_mod_cast hM)
  have hfloor : ⌊(R : ℝ) * f⌋ = k / (M : ℤ) := by
    rw [Int.floor_eq_iff]
    have hdivR : (k : ℝ) = ((k % (M : ℤ) : ℤ) : ℝ) + (M : ℝ) * ((k / (M : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hdiv.symm
    have hm0 : (0 : ℝ) ≤ ((k % (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmod0
    have hm1 : ((k % (M : ℤ) : ℤ) : ℝ) + 1 ≤ M := by
      have : k % (M : ℤ) + 1 ≤ M := hmodlt
      exact_mod_cast this
    constructor
    · by_contra hcon
      push Not at hcon
      have h1 : (M : ℝ) * ((R : ℝ) * f) < (M : ℝ) * ((k / (M : ℤ) : ℤ) : ℝ) :=
        mul_lt_mul_of_pos_left hcon hMr
      nlinarith
    · by_contra hcon
      push Not at hcon
      have h1 : (M : ℝ) * (((k / (M : ℤ) : ℤ) : ℝ) + 1) ≤ (M : ℝ) * ((R : ℝ) * f) :=
        mul_le_mul_of_nonneg_left hcon hMr.le
      nlinarith
  rw [hfloor]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk0
  rw [hn, Int.toNat_natCast, ← Int.natCast_div, Int.toNat_natCast]

/-! ## Two readouts of one window -/

/-- The multiplier of the readout `e : Fin 2`: `c` for `e = 0` (the reference factor) and `d`
for `e = 1`. -/
def twoReadoutMultiplier (c d : ℕ) (e : Fin 2) : ℕ := if e = 0 then c else d

theorem twoReadoutMultiplier_le {c d : ℕ} (hdc : d ≤ c) (e : Fin 2) :
    twoReadoutMultiplier c d e ≤ c := by
  unfold twoReadoutMultiplier
  split_ifs <;> omega

theorem twoReadoutMultiplier_pos {c d : ℕ} (hd : 1 ≤ d) (hdc : d ≤ c) (e : Fin 2) :
    1 ≤ twoReadoutMultiplier c d e := by
  unfold twoReadoutMultiplier
  split_ifs <;> omega

/-- The table of the readout `e : Fin 2` of a window. -/
def twoReadoutTable {κ : Type*} (tableC tableD : κ → ℕ → ℂ) (j : κ × Fin 2) : ℕ → ℂ :=
  if j.2 = 0 then tableC j.1 else tableD j.1

/-- The constant added before the digit extraction for the readout `e : Fin 2`. -/
def twoReadoutShift {κ : Type*} (shiftC shiftD : κ → ℝ) (j : κ × Fin 2) : ℝ :=
  if j.2 = 0 then shiftC j.1 else shiftD j.1

/-- The phase of the readout `e`: `e·φ + σ` ("For `e ∈ {c,d}` the true affine part has slope
`ev`"). -/
def twoReadoutPhase {κ : Type*} (c d : ℕ) (shiftC shiftD : κ → ℝ) (phase : κ → ℤ → ℝ)
    (j : κ × Fin 2) (z : ℤ) : ℝ :=
  (twoReadoutMultiplier c d j.2 : ℝ) * phase j.1 z + twoReadoutShift shiftC shiftD j

/-- Paper, `integer-fixed.tex`: the product of the `c`-readout and the `d`-readout of
one window at the integer argument `z`, the model phase being `phase j z`. -/
def twoReadoutWindow {κ : Type*} (Qa : κ → ℕ) (c d : ℕ) (tableC tableD : κ → ℕ → ℂ)
    (shiftC shiftD : κ → ℝ) (phase : κ → ℤ → ℝ) (j : κ) (z : ℤ) : ℂ :=
  tableC j (windowReadout (Qa j) ((c : ℝ) * phase j z + shiftC j)) *
    tableD j (windowReadout (Qa j) ((d : ℝ) * phase j z + shiftD j))

/-- A two-readout window is the product of the two ordinary cell windows of its readouts. -/
theorem twoReadoutWindow_eq_prod {κ : Type*} (Qa : κ → ℕ) (c d : ℕ)
    (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ) (phase : κ → ℤ → ℝ) (j : κ) (z : ℤ) :
    twoReadoutWindow Qa c d tableC tableD shiftC shiftD phase j z =
      ∏ e : Fin 2, upperOriginalCellWindow (fun i : κ × Fin 2 => Qa i.1)
        (twoReadoutTable tableC tableD) (twoReadoutPhase c d shiftC shiftD phase) (j, e) z := by
  rw [Fin.prod_univ_two]
  simp [twoReadoutWindow, upperOriginalCellWindow, twoReadoutTable, twoReadoutPhase,
    twoReadoutShift, twoReadoutMultiplier]

/-- The remaining two-readout windows of a stage are the remaining windows times both readouts. -/
theorem remainingUpperWindows_two {κ : Type*} (windows : Finset κ) (owner : κ → ℕ) (n : ℕ) :
    remainingUpperWindows (windows ×ˢ (Finset.univ : Finset (Fin 2))) (fun j => owner j.1) n =
      remainingUpperWindows windows owner n ×ˢ (Finset.univ : Finset (Fin 2)) := by
  ext ⟨j, e⟩
  simp [remainingUpperWindows]

/-- The assigned two-readout windows of a stage are the assigned windows times both readouts. -/
theorem assignedUpperWindows_two {κ : Type*} (windows : Finset κ) (owner : κ → ℕ) (n : ℕ) :
    assignedUpperWindows (windows ×ˢ (Finset.univ : Finset (Fin 2))) (fun j => owner j.1) n =
      assignedUpperWindows windows owner n ×ˢ (Finset.univ : Finset (Fin 2)) := by
  ext ⟨j, e⟩
  simp [assignedUpperWindows]

/-- The product of two-readout windows over a finite set of windows is the product of the
ordinary cell windows of all their readouts. -/
theorem prod_twoReadoutWindow {κ : Type*} (S : Finset κ) (Qa : κ → ℕ) (c d : ℕ)
    (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ) (phase : κ → ℤ → ℝ) (z : ℤ) :
    ∏ j ∈ S, twoReadoutWindow Qa c d tableC tableD shiftC shiftD phase j z =
      ∏ j ∈ S ×ˢ (Finset.univ : Finset (Fin 2)), upperOriginalCellWindow (fun i : κ × Fin 2 => Qa i.1)
        (twoReadoutTable tableC tableD) (twoReadoutPhase c d shiftC shiftD phase) j z := by
  rw [Finset.prod_product]
  exact Finset.prod_congr rfl (fun j _ => twoReadoutWindow_eq_prod Qa c d tableC tableD
    shiftC shiftD phase j z)

/-- Bounded readouts give a bounded two-readout window. -/
theorem norm_twoReadoutWindow_le_one {κ : Type*} (Qa : κ → ℕ) (c d : ℕ)
    (tableC tableD : κ → ℕ → ℂ) (shiftC shiftD : κ → ℝ) (phase : κ → ℤ → ℝ) (j : κ)
    (hQ : 0 < Qa j) (hbound : ∀ v, v < Qa j → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) (z : ℤ) :
    ‖twoReadoutWindow Qa c d tableC tableD shiftC shiftD phase j z‖ ≤ 1 := by
  unfold twoReadoutWindow
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (hbound _ (windowReadout_lt hQ _)).1
        (hbound _ (windowReadout_lt hQ _)).2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The table bound of both readouts is the table bound of the readout family. -/
theorem twoReadoutTable_bound {κ : Type*} (Qa : κ → ℕ) (tableC tableD : κ → ℕ → ℂ) (j : κ)
    (hbound : ∀ v, v < Qa j → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) (e : Fin 2) :
    ∀ v, v < Qa j → ‖twoReadoutTable tableC tableD (j, e) v‖ ≤ 1 := by
  intro v hv
  unfold twoReadoutTable
  split_ifs
  · exact (hbound v hv).1
  · exact (hbound v hv).2

/-- Unit tables of both readouts give unit tables of the readout family. -/
theorem twoReadoutTable_unit {κ : Type*} (Qa : κ → ℕ) (tableC tableD : κ → ℕ → ℂ) (j : κ)
    (hunit : ∀ v, v < Qa j → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) (e : Fin 2) :
    ∀ v, v < Qa j → ‖twoReadoutTable tableC tableD (j, e) v‖ = 1 := by
  intro v hv
  unfold twoReadoutTable
  split_ifs
  · exact (hunit v hv).1
  · exact (hunit v hv).2

/-- The phase of the readout `e` is integer affine with the slope multiplied by `e` and the
perturbation multiplied by `e` (`integer-fixed.tex`). -/
theorem twoReadoutPhase_affine {κ : Type*} (c d : ℕ) (shiftC shiftD : κ → ℝ)
    (phase : κ → ℤ → ℝ) (j : κ × Fin 2) (z : ℤ) (c₀ v y : ℝ) (g : Polynomial ℝ) (n : ℤ)
    (hform : phase j.1 z = c₀ + v * y + g.eval y + n) :
    twoReadoutPhase c d shiftC shiftD phase j z =
      ((twoReadoutMultiplier c d j.2 : ℝ) * c₀ + twoReadoutShift shiftC shiftD j) +
        ((twoReadoutMultiplier c d j.2 : ℝ) * v) * y +
        (Polynomial.C (twoReadoutMultiplier c d j.2 : ℝ) * g).eval y +
        (((twoReadoutMultiplier c d j.2 : ℤ) * n : ℤ) : ℝ) := by
  unfold twoReadoutPhase
  rw [hform]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Int.cast_mul, Int.cast_natCast]
  ring

/-! ## The two-readout window functions of a datum -/

/-- The two-readout window function of the original window `j = (label, h)` of a datum: the
model phase is `P_label(z)/Q_a^h`, the constants are `shift label / Q_a^h`. -/
def twoReadoutWindowFunction {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) (j : OriginalWindowIndex shape) (z : ℤ) : ℂ :=
  twoReadoutWindow (fun i : OriginalWindowIndex shape => localBaseRadix fixed epsilon N i.1.2.1)
    c d tableC tableD
    (fun i => shiftC i.1 / (localBaseRadix fixed epsilon N i.1.2.1 : ℝ) ^ i.2)
    (fun i => shiftD i.1 / (localBaseRadix fixed epsilon N i.1.2.1 : ℝ) ^ i.2)
    (fun i z => (datum.polynomial i.1).eval (z : ℝ) /
      (localBaseRadix fixed epsilon N i.1.2.1 : ℝ) ^ i.2) j z

/-- Paper, `integer-fixed.tex`: the two-readout product is the product of the
two-readout window functions over all original windows, at the integer argument `x + d t`. -/
theorem dilTwoWindowProduct_eq_windows {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) (x t : ℕ) :
    dilTwoWindowProduct fixed epsilon N c d tableC tableD datum shiftC shiftD x t =
      ∏ j ∈ originalFullWindows fixed epsilon N,
        twoReadoutWindowFunction fixed epsilon N c d tableC tableD datum shiftC shiftD j
          ((x : ℤ) + (datum.step : ℤ) * (t : ℤ)) := by
  rw [originalFullWindows, Finset.prod_sigma]
  unfold dilTwoWindowProduct
  apply Finset.prod_congr rfl
  intro label _
  apply Finset.prod_congr rfl
  intro h _
  simp only [twoReadoutWindowFunction, twoReadoutWindow, windowCellValue]
  congr 2 <;> · push_cast; ring_nf

end GelfondSarnak.AutomaticOrbits
