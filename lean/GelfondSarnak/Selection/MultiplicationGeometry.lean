module

public import GelfondSarnak.Stability.Crossings
public import GelfondSarnak.Differencing.FiniteLaw

@[expose] public section

/-!
# Arc intersections under multiplication on the circle

Lifting the first arc to the line gives a finite family of inverse-image
arcs. The family has at most `R * length + 2` members, including endpoint
and wrapping cases. This retains the exact accumulated discrepancy term.
-/

noncomputable section

namespace GelfondSarnak

open Classical
open scoped BigOperators

/-- Paper: `b:sp-lowerdraw`, one lifted inverse-image arc under multiplication by `R`. -/
def multiplicationPreimageArc {R : ℕ} (hR : 0 < R) (J : CircleArc) (k : ℤ) : CircleArc where
  start := (J.start + k) / R
  length := J.length / R
  length_nonneg := div_nonneg J.length_nonneg (Nat.cast_nonneg R)
  length_le_one := by
    have hRR : (0 : ℝ) < R := by exact_mod_cast hR
    apply (div_le_one hRR).2
    exact J.length_le_one.trans (by exact_mod_cast hR)

/-- Paper: `b:sp-lowerdraw`, the finite integer levels met by the lifted first arc. -/
def multiplicationArcLevels (R : ℕ) (I J : CircleArc) : Finset ℤ :=
  Finset.Icc ⌈(R : ℝ) * I.start - J.start - J.length⌉
    ⌊(R : ℝ) * (I.start + I.length) - J.start⌋

/-- Paper: `b:sp-lowerdraw`, the number of lifted pieces is at most `R |I| + 2`. -/
theorem card_multiplicationArcLevels_le (R : ℕ) (I J : CircleArc) :
    ((multiplicationArcLevels R I J).card : ℝ) ≤ (R : ℝ) * I.length + 2 := by
  have hlen : (R : ℝ) * I.start - J.start - J.length ≤
      (R : ℝ) * (I.start + I.length) - J.start := by
    nlinarith [I.length_nonneg, J.length_nonneg, (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hh := Stability.card_integerLevels_le hlen
  dsimp [multiplicationArcLevels]
  nlinarith [J.length_le_one]

/-- Paper: `b:sp-lowerdraw`, an arc intersection is covered by the counted inverse-image pieces. -/
theorem multiplication_arc_cover {R : ℕ} (hR : 0 < R) (I J : CircleArc) {x : ℝ}
    (hI : I.contains x) (hJ : J.contains ((R : ℝ) * x)) :
    ∃ k ∈ multiplicationArcLevels R I J, (multiplicationPreimageArc hR J k).contains x := by
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  let z : ℤ := ⌊x - I.start⌋
  let y := I.start + Int.fract (x - I.start)
  have hy : y = x - z := by dsimp only [y, z, Int.fract]; ring
  have hyI : I.start ≤ y ∧ y < I.start + I.length := by
    change I.start ≤ I.start + Int.fract (x - I.start) ∧
      I.start + Int.fract (x - I.start) < I.start + I.length
    exact ⟨le_add_of_nonneg_right (Int.fract_nonneg _), add_lt_add_right hI _⟩
  have hyJ : J.contains ((R : ℝ) * y) := by
    have heq : (R : ℝ) * x = (R : ℝ) * y + (((R : ℤ) * z : ℤ) : ℝ) := by
      rw [hy]
      push_cast
      ring
    simpa only [heq, CircleArc.contains_add_int] using hJ
  let k : ℤ := ⌊(R : ℝ) * y - J.start⌋
  have hklo : (k : ℝ) ≤ (R : ℝ) * y - J.start := Int.floor_le _
  have hkhi : (R : ℝ) * y - J.start < (k : ℝ) + J.length := by
    change Int.fract ((R : ℝ) * y - J.start) < J.length at hyJ
    dsimp only [Int.fract] at hyJ
    dsimp [k]
    linarith
  have hk : k ∈ multiplicationArcLevels R I J := by
    apply Finset.mem_Icc.2
    constructor
    · apply Int.ceil_le.2
      nlinarith [hyI.1]
    · apply Int.le_floor.2
      nlinarith [hyI.2]
  have hylo : (J.start + k) / (R : ℝ) ≤ y := (div_le_iff₀ hRR).2 (by linarith)
  have hyhi : y < (J.start + k) / (R : ℝ) + J.length / R := by
    have hbound : y * (R : ℝ) < J.start + k + J.length := by nlinarith
    have hbound' := (lt_div_iff₀ hRR).2 hbound
    simpa only [add_div] using hbound'
  have hyarc : (multiplicationPreimageArc hR J k).contains y := by
    change Int.fract (y - (J.start + k) / (R : ℝ)) < J.length / R
    rw [Int.fract_eq_self.2 ⟨by linarith, by
      have hh := (multiplicationPreimageArc hR J k).length_le_one
      change J.length / (R : ℝ) ≤ 1 at hh
      linarith⟩]
    linarith
  refine ⟨k, hk, ?_⟩
  have hx : x = y + z := by rw [hy]; ring
  simpa only [hx, CircleArc.contains_add_int] using hyarc

/-- Paper: `b:sp-lowerdraw`, a pointwise indicator bound with the exact piece family. -/
theorem multiplication_arc_indicator_le {R : ℕ} (hR : 0 < R) (I J : CircleArc) (x : ℝ) :
    (if I.contains x ∧ J.contains ((R : ℝ) * x) then (1 : ℝ) else 0) ≤
      ∑ k ∈ multiplicationArcLevels R I J,
        if (multiplicationPreimageArc hR J k).contains x then (1 : ℝ) else 0 := by
  by_cases h : I.contains x ∧ J.contains ((R : ℝ) * x)
  · rw [if_pos h]
    obtain ⟨k, hk, hcontains⟩ := multiplication_arc_cover hR I J h.1 h.2
    have hterm : (if (multiplicationPreimageArc hR J k).contains x then (1 : ℝ) else 0) = 1 := if_pos hcontains
    calc
      (1 : ℝ) = (if (multiplicationPreimageArc hR J k).contains x then (1 : ℝ) else 0) := hterm.symm
      _ ≤ _ := Finset.single_le_sum (f := fun l => if (multiplicationPreimageArc hR J l).contains x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hk
  · rw [if_neg h]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Paper: `b:sp-lowerdraw`, the intersection probability bound from an original one-dimensional arc
discrepancy bound. -/
theorem multiplication_arc_probability_le {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (x : ι → ℝ) {R : ℕ} (hR : 0 < R)
    (I J : CircleArc) {ε : ℝ} (hε : 0 ≤ ε)
    (hdisc : ∀ A : CircleArc, p.real (fun i => if A.contains (x i) then 1 else 0) ≤ A.length + ε) :
    p.real (fun i => if I.contains (x i) ∧ J.contains ((R : ℝ) * x i) then 1 else 0) ≤
      ((R : ℝ) * I.length + 2) * (J.length / R + ε) := by
  have hsum : p.real (fun i => ∑ k ∈ multiplicationArcLevels R I J,
      if (multiplicationPreimageArc hR J k).contains (x i) then (1 : ℝ) else 0) =
      ∑ k ∈ multiplicationArcLevels R I J,
        p.real (fun i => if (multiplicationPreimageArc hR J k).contains (x i) then 1 else 0) := by
    simp only [FiniteLaw.real, Finset.mul_sum]
    exact Finset.sum_comm
  calc
    _ ≤ p.real (fun i => ∑ k ∈ multiplicationArcLevels R I J,
        if (multiplicationPreimageArc hR J k).contains (x i) then (1 : ℝ) else 0) :=
      p.real_mono (fun i => multiplication_arc_indicator_le hR I J (x i))
    _ = _ := hsum
    _ ≤ ∑ _k ∈ multiplicationArcLevels R I J, (J.length / R + ε) :=
      Finset.sum_le_sum fun k _ => hdisc (multiplicationPreimageArc hR J k)
    _ = ((multiplicationArcLevels R I J).card : ℝ) * (J.length / R + ε) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_multiplicationArcLevels_le R I J)
      (add_nonneg (div_nonneg J.length_nonneg (Nat.cast_nonneg R)) hε)

end GelfondSarnak
