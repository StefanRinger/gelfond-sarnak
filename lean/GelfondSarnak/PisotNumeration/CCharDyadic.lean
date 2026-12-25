import GelfondSarnak.PisotNumeration.CCharTypes

/-!
# The dyadic summation

Paper, proof of Theorem `c:pisot-character`: "Work first on a dyadic interval … Summing the
dyadic intervals, reducing the exponent below `1/4` first, proves (c:pisot-character-bound)."

The range `n < X^{1/2}` is estimated trivially; the range above is cut into the blocks
`[X^{1/2} 2^i, X^{1/2} 2^{i+1})`, on each of which `cchar_scale_bound` applies; the block lengths
sum to at most `2X`, so no extra logarithm is lost. Small `X` are absorbed into the constant.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Targets Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The block `[Y₀2^i, Y₀2^{i+1}) ∩ [lower, upper]` as a summation interval at scale `Y₀2^i`. -/
def ccharBlock (Y0 : ℝ) (lower upper i : ℕ) : SummationInterval (Y0 * 2 ^ i) where
  indices := (Icc lower upper).filter fun n => Y0 * 2 ^ i ≤ (n : ℝ) ∧ (n : ℝ) < Y0 * 2 ^ (i + 1)
  orderConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at hx hy ⊢
    obtain ⟨hz1, hz2⟩ := hz
    have h1 : (x : ℝ) ≤ z := by exact_mod_cast hz1
    have h2 : (z : ℝ) ≤ y := by exact_mod_cast hz2
    exact ⟨⟨by omega, by omega⟩, by linarith [hx.2.1], by linarith [hy.2.2]⟩
  lower n hn := (mem_filter.1 hn).2.1
  upper n hn := by have := (mem_filter.1 hn).2.2; rw [pow_succ] at this; linarith

omit [Fact (IsIntegral ℤ β)] in
theorem cchar_block_fiber {Y0 : ℝ} (hY0 : 0 < Y0) (lower upper i : ℕ) :
    ((Icc lower upper).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
        (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i) = (ccharBlock Y0 lower upper i).indices := by
  ext n
  simp only [ccharBlock, mem_filter, not_lt]
  constructor
  · rintro ⟨⟨hn, hnY⟩, hlog⟩
    have hm : ⌊(n : ℝ) / Y0⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊(n : ℝ) / Y0⌋₊ :=
        Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hY0]; linarith)
      omega
    obtain ⟨h1, h2⟩ := (Nat.log_eq_iff (Or.inr ⟨by norm_num, hm⟩)).1 hlog
    refine ⟨hn, ?_, ?_⟩
    · have := (Nat.le_floor_iff (by positivity)).1 h1
      push_cast at this
      rw [le_div_iff₀ hY0] at this; linarith
    · have := (Nat.floor_lt (by positivity)).1 h2
      push_cast at this
      rw [div_lt_iff₀ hY0] at this; linarith
  · rintro ⟨hn, h1, h2⟩
    have hY : Y0 ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    have hm : ⌊(n : ℝ) / Y0⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊(n : ℝ) / Y0⌋₊ :=
        Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hY0]; linarith)
      omega
    refine ⟨⟨hn, hY⟩, (Nat.log_eq_iff (Or.inr ⟨by norm_num, hm⟩)).2 ⟨?_, ?_⟩⟩
    · refine (Nat.le_floor_iff (by positivity)).2 ?_
      push_cast
      rw [le_div_iff₀ hY0]; linarith
    · refine (Nat.floor_lt (by positivity)).2 ?_
      push_cast
      rw [div_lt_iff₀ hY0]; linarith

omit [Fact (IsIntegral ℤ β)] in
/-- The block lengths sum to at most `2X`. -/
theorem cchar_block_geom {X Y0 : ℝ} (hY0 : 0 < Y0) (hX : Y0 ≤ X) :
    ∑ i ∈ range (Nat.log 2 ⌊X / Y0⌋₊ + 1), Y0 * 2 ^ i ≤ 2 * X := by
  set L := Nat.log 2 ⌊X / Y0⌋₊ with hL
  have hm : ⌊X / Y0⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊X / Y0⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hY0]; linarith)
    omega
  have hpow := Nat.pow_log_le_self 2 hm
  have h1 : (2 : ℝ) ^ L ≤ X / Y0 := by
    have : ((2 ^ L : ℕ) : ℝ) ≤ ⌊X / Y0⌋₊ := by exact_mod_cast hpow
    push_cast at this
    exact this.trans (Nat.floor_le (div_nonneg (by linarith) hY0.le))
  have hgeom : ∑ i ∈ range (L + 1), (2 : ℝ) ^ i = 2 ^ (L + 1) - 1 := by
    have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (L + 1)
    rw [this]; norm_num
  rw [← Finset.mul_sum, hgeom, pow_succ]
  rw [le_div_iff₀ hY0] at h1
  nlinarith

omit [Fact (IsIntegral ℤ β)] in
theorem cchar_weight_norm_le {X : ℝ} (hX : 1 ≤ X) (weight : ArithmeticWeight)
    (n : ℕ) (hn : (n : ℝ) ≤ 2 * X) : ‖(weight.value n : ℂ)‖ ≤ 1 + Real.log (2 * X) := by
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  cases weight with
  | unit =>
    simp only [ArithmeticWeight.value]
    split_ifs <;> simp <;> linarith
  | prime =>
    simp only [ArithmeticWeight.value]
    split_ifs <;> simp <;> linarith
  | vonMangoldt =>
    have := coreWeight_norm_le hX .vonMangoldt (Or.inr (Or.inr rfl)) n hn
    rwa [complexWeightFunction_apply] at this
  | moebius =>
    have := coreWeight_norm_le hX .moebius (Or.inl rfl) n hn
    rwa [complexWeightFunction_apply] at this
  | liouville =>
    have := coreWeight_norm_le hX .liouville (Or.inr (Or.inl rfl)) n hn
    rwa [complexWeightFunction_apply] at this

omit [Fact (IsIntegral ℤ β)] in
/-- The progression cut as a residue filter of an integer interval. -/
theorem cchar_cut_indices (cut : ProgressionCut) {X : ℝ} (hl : 1 ≤ cut.lower)
    (hu : cut.upper ≤ X) :
    cut.indices ⌊X⌋₊ = (Icc ⌈cut.lower⌉₊ ⌊cut.upper⌋₊).filter
      (fun n : ℕ => (n : ZMod cut.modulus) = (cut.residue : ZMod cut.modulus)) := by
  classical
  ext n
  simp only [ProgressionCut.indices, mem_filter, mem_Icc]
  have hmod : Int.ModEq (cut.modulus : ℤ) (n : ℤ) cut.residue ↔
      (n : ZMod cut.modulus) = (cut.residue : ZMod cut.modulus) := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
  rw [hmod, Nat.ceil_le]
  constructor
  · rintro ⟨⟨_, _⟩, h1, h2, h3⟩
    exact ⟨⟨h1, Nat.le_floor h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hn1 : (1 : ℝ) ≤ n := hl.trans h1
    have hu0 : 0 ≤ cut.upper := by
      by_contra hneg
      push Not at hneg
      have : ⌊cut.upper⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have : (n : ℝ) ≤ 0 := by exact_mod_cast (this ▸ h2 : n ≤ 0)
      linarith
    have h2' : (n : ℝ) ≤ cut.upper := (Nat.le_floor_iff hu0).mp h2
    exact ⟨⟨by exact_mod_cast hn1, Nat.le_floor (h2'.trans hu)⟩, h1, h2', h3⟩

omit [Fact (IsIntegral ℤ β)] in
/-- Every block below the last one starts below `X`. -/
theorem cchar_block_le {X Y0 : ℝ} (hY0 : 0 < Y0) (hX : Y0 ≤ X) {i : ℕ}
    (hi : i ≤ Nat.log 2 ⌊X / Y0⌋₊) : Y0 * 2 ^ i ≤ X := by
  have hm : ⌊X / Y0⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊X / Y0⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hY0]; linarith)
    omega
  have h1 : 2 ^ i ≤ ⌊X / Y0⌋₊ :=
    (Nat.pow_le_pow_right (by norm_num) hi).trans (Nat.pow_log_le_self 2 hm)
  have h2 : ((2 ^ i : ℕ) : ℝ) ≤ X / Y0 :=
    (by exact_mod_cast h1 : ((2 ^ i : ℕ) : ℝ) ≤ ⌊X / Y0⌋₊).trans
      (Nat.floor_le (div_nonneg (by linarith) hY0.le))
  push_cast at h2
  rw [le_div_iff₀ hY0] at h2
  linarith

end GelfondSarnak.PisotNumeration
