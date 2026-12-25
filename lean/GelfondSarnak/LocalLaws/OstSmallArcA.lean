import GelfondSarnak.LocalLaws.OstMoments
import GelfondSarnak.LocalLaws.OstWordEven

/-!
# (cllt:o-small), the dropped digits

Paper, `cllt:o-llt`, proof, Paragraph "Completion of the local law": "Both samples have digits
zero from `L + O_{P,C₀}(1)` on, so this drops `O(w)` from the full sum. [...]
`E|z(U) − M_L|^{2r} ≤ 4(CL)^r r!` after increasing `C`. The same holds for `Y(U)` because
`w = o(√L)`."

* `ost_drop`: `0 ≤ z(v) − ∑_{i∈[w,L−w)} d_i(v) ≤ A(2w + h − L)` for `v < q_h`;
* `ost_poly_bound`, `ost_V_lt`: `V < q_{L+h₀}` on the sample;
* `ost_YU_moment`: the even moments of `Y(U)`;
* `ost_norm_eR_sub_one`: `|e(x) − 1| ≤ 2π|x|`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_norm_eR_sub_one (x : ℝ) : ‖eR x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  have he : eR x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold eR; congr 1; push_cast; ring
  rw [he]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- The digits outside `[w, L − w)` of `v < q_h` sum to at most `A(2w + h − L)`. -/
theorem ost_drop (hb : Bounded a A) {v h w L : ℕ} (hv : v < q a h) (hwL : 2 * w ≤ L)
    (hLh : L ≤ h) :
    0 ≤ (z a v : ℝ) - ∑ i ∈ Ico w (L - w), (digit a i v : ℝ) ∧
      (z a v : ℝ) - ∑ i ∈ Ico w (L - w), (digit a i v : ℝ) ≤ A * (2 * w + (h - L)) := by
  have hz := cost_z_eq hb hv
  have e1 := Finset.sum_range_add_sum_Ico (fun i => digit a i v) (show w ≤ L - w by omega)
  have e2 := Finset.sum_range_add_sum_Ico (fun i => digit a i v) (show L - w ≤ h by omega)
  have hS1 : ∑ i ∈ range w, digit a i v ≤ A * w := by
    calc ∑ i ∈ range w, digit a i v ≤ ∑ _i ∈ range w, A :=
          Finset.sum_le_sum fun i _ => ost_digit_le hb i v
      _ = A * w := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have hS3 : ∑ i ∈ Ico (L - w) h, digit a i v ≤ A * (w + (h - L)) := by
    calc ∑ i ∈ Ico (L - w) h, digit a i v ≤ ∑ _i ∈ Ico (L - w) h, A :=
          Finset.sum_le_sum fun i _ => ost_digit_le hb i v
      _ = A * (h - (L - w)) := by rw [sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
      _ = A * (w + (h - L)) := by congr 1; omega
  have hsplit : z a v = ∑ i ∈ range w, digit a i v + ∑ i ∈ Ico w (L - w), digit a i v +
      ∑ i ∈ Ico (L - w) h, digit a i v := by
    rw [hz, ← e2, ← e1]
  have hR : (z a v : ℝ) - ∑ i ∈ Ico w (L - w), (digit a i v : ℝ) =
      ((∑ i ∈ range w, digit a i v + ∑ i ∈ Ico (L - w) h, digit a i v : ℕ) : ℝ) := by
    rw [hsplit]; push_cast; ring
  rw [hR]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have : ∑ i ∈ range w, digit a i v + ∑ i ∈ Ico (L - w) h, digit a i v ≤
      A * (2 * w + (h - L)) := by
    have := Nat.add_le_add hS1 hS3
    calc _ ≤ A * w + A * (w + (h - L)) := this
      _ = A * (2 * w + (h - L)) := by ring
  have h' : ((∑ i ∈ range w, digit a i v + ∑ i ∈ Ico (L - w) h, digit a i v : ℕ) : ℝ) ≤
      ((A * (2 * w + (h - L)) : ℕ) : ℝ) := by exact_mod_cast this
  refine h'.trans (le_of_eq ?_)
  push_cast [Nat.cast_sub hLh]
  ring

/-- `|P(n)| ≤ C_P n^s` for `n ≥ 1`. -/
theorem ost_poly_bound {P : Polynomial ℚ} (hP : IntegerValued P) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ n : ℕ, 1 ≤ n → |(intEval P n : ℝ)| ≤ CP * (n : ℝ) ^ P.natDegree := by
  refine ⟨∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|, by positivity, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ := hP n
  have hI : intEval P n = m := by unfold intEval; rw [hm]; simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hev : ((P.eval (n : ℚ) : ℚ) : ℝ) =
      ∑ i ∈ range (P.natDegree + 1), (P.coeff i : ℝ) * (n : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
  have hval : (intEval P n : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) := by rw [hI, hm]; simp
  rw [hval, hev, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_right₀ hn1 (by have := Finset.mem_range.mp hi; omega)

/-- The inputs `V = P(n) + b` of the sample lie below `q_{L+h₀}`. -/
theorem ost_V_lt (hb : Bounded a A) {P : Polynomial ℚ} (hP : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (h₀ : ℕ) (X₀ : ℝ), 3 ≤ X₀ ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
      ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ n ∈ ostSample prime X,
        (ostV P b n).toNat < q a (ostCut a P.natDegree X + h₀) := by
  obtain ⟨CP, hCP, hPb⟩ := ost_poly_bound hP
  obtain ⟨c₁, C₁, X₁, hc₁, hcut⟩ := ostCutOrder_holds a A hb P.natDegree hP1
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (CP + C₀) (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 * m, max X₁ 3, le_max_right _ _, fun prime X hX b hbX n hn => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hqL, -, -, -⟩ := hcut X (le_trans (le_max_left _ _) hX)
  set L := ostCut a P.natDegree X
  have hn1 : 1 ≤ n ∧ n ≤ ⌊X⌋₊ := by
    unfold ostSample at hn
    split_ifs at hn
    · exact Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    · exact Finset.mem_Icc.mp hn
  have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hn1.2) (Nat.floor_le (by linarith))
  have hpow : (n : ℝ) ^ P.natDegree ≤ X ^ P.natDegree :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hnX _
  have hP' := hPb n hn1.1
  have hq0 : (0 : ℝ) < q a L := cost_q_pos_real hb L
  have hV : ((ostV P b n : ℤ) : ℝ) ≤ (CP + C₀) * q a L := by
    unfold ostV
    push_cast
    have h1 : (intEval P n : ℝ) ≤ CP * X ^ P.natDegree :=
      (le_abs_self _).trans (hP'.trans (mul_le_mul_of_nonneg_left hpow hCP))
    have h2 : (CP + C₀) * X ^ P.natDegree ≤ (CP + C₀) * q a L :=
      mul_le_mul_of_nonneg_left hqL (by linarith)
    linarith
  have hshift : (q a L : ℝ) * 2 ^ m ≤ q a (L + 2 * m) := by
    exact_mod_cast ost_q_shift hb L m
  have hlt : ((ostV P b n).toNat : ℝ) < q a (L + 2 * m) := by
    rcases le_or_gt 0 (ostV P b n) with h0 | h0
    · have : (((ostV P b n).toNat : ℤ) : ℝ) = ((ostV P b n : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h0]
      have h3 : ((ostV P b n).toNat : ℝ) = ((ostV P b n : ℤ) : ℝ) := by exact_mod_cast this
      rw [h3]
      calc ((ostV P b n : ℤ) : ℝ) ≤ (CP + C₀) * q a L := hV
        _ < 2 ^ m * q a L := mul_lt_mul_of_pos_right hm hq0
        _ ≤ q a (L + 2 * m) := by linarith
    · have : (ostV P b n).toNat = 0 := Int.toNat_eq_zero.mpr h0.le
      rw [this, Nat.cast_zero]
      exact cost_q_pos_real hb _
  exact_mod_cast hlt

/-- The even moments of `Y(U)`. -/
theorem ost_YU_moment (hb : Bounded a A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ c * L →
      (∑ v ∈ range (q a L), |ostYU a L v| ^ (2 * r)) / (q a L : ℝ) ≤
        4 * (C * L) ^ r * (r.factorial : ℝ) := by
  obtain ⟨c, C, hc, hEv⟩ := ostWordEvenMoment_holds a A hb
  set C' := max |C| 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  refine ⟨c, 4 * C', hc, by positivity, ?_⟩
  -- `4A²w² ≤ L` and `2w ≤ L` for large `L`
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      (2 * A * (ostW L : ℝ)) ^ 2 ≤ L ∧ 2 * ostW L ≤ L ∧ 2 ≤ L := by
    set F : ℝ := (Nat.factorial 17 : ℝ)
    set y₀ := max 1 (64 * ((A : ℝ) + 1) ^ 2 * F)
    refine ⟨⌈Real.exp y₀⌉₊ + 3, fun L hL => ?_⟩
    have hLe : Real.exp y₀ ≤ L := by
      have := Nat.le_ceil (Real.exp y₀)
      have h2 : ((⌈Real.exp y₀⌉₊ : ℕ) : ℝ) ≤ L := by
        exact_mod_cast (by omega : ⌈Real.exp y₀⌉₊ ≤ L)
      linarith
    have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hLe
    have hy : y₀ ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
    set y := Real.log L
    have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
    have hyF : 64 * ((A : ℝ) + 1) ^ 2 * F ≤ y := le_trans (le_max_right _ _) hy
    have hw : (ostW L : ℝ) ≤ 2 * y ^ 8 := by
      have := ost_w_le L
      have : 1 ≤ y ^ 8 := one_le_pow₀ hy1
      linarith
    have hexp := Real.pow_div_factorial_le_exp (x := y) (by linarith) 17
    have hLy : (L : ℝ) = Real.exp y := (Real.exp_log hL0).symm
    have hF : 0 < F := by positivity
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hw0 : (0 : ℝ) ≤ ostW L := Nat.cast_nonneg _
    have hy16 : 1 ≤ y ^ 16 := one_le_pow₀ hy1
    have hkey : 64 * ((A : ℝ) + 1) ^ 2 * y ^ 16 ≤ L := by
      rw [hLy]
      have h1 : 64 * ((A : ℝ) + 1) ^ 2 * y ^ 16 * F ≤ y ^ 17 := by
        have : y ^ 17 = y * y ^ 16 := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right hyF (by positivity : (0 : ℝ) ≤ y ^ 16)
        linarith
      have h2 : y ^ 17 / F ≤ Real.exp y := hexp
      rw [div_le_iff₀ hF] at h2
      nlinarith
    have hA1 : (A : ℝ) ≤ (A : ℝ) + 1 := by linarith
    refine ⟨?_, ?_, by omega⟩
    · calc (2 * A * (ostW L : ℝ)) ^ 2 = 4 * A ^ 2 * (ostW L : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((A : ℝ) + 1) ^ 2 * (2 * y ^ 8) ^ 2 := by gcongr
        _ = 16 * ((A : ℝ) + 1) ^ 2 * y ^ 16 := by ring
        _ ≤ L := by nlinarith
    · have : (2 * ostW L : ℝ) ≤ L := by
        have : 2 * (ostW L : ℝ) ≤ 4 * y ^ 8 := by linarith
        have h8 : 4 * y ^ 8 ≤ 64 * ((A : ℝ) + 1) ^ 2 * y ^ 16 := by
          have : y ^ 8 ≤ y ^ 16 := pow_le_pow_right₀ hy1 (by norm_num)
          have : 1 ≤ ((A : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
          nlinarith
        linarith
      exact_mod_cast this
  refine ⟨L₁, fun L hL r hr1 hrc => ?_⟩
  obtain ⟨hwA, hwL, hL2⟩ := hL₁ L hL
  have hq0 : (0 : ℝ) < q a L := cost_q_pos_real hb L
  have hev := hEv L hL2 r hr1 hrc
  set w := ostW L
  set M := ostWordMean a L
  -- `|Y(U)| ≤ |z(U) − M| + 2Aw`
  have hY : ∀ v ∈ range (q a L), |ostYU a L v| ≤ |(z a v : ℝ) - M| + 2 * A * w := by
    intro v hv
    have hd := ost_drop hb (Finset.mem_range.mp hv) hwL le_rfl
    simp only [sub_self, add_zero] at hd
    unfold ostYU
    rw [show ostI L = Ico w (L - w) from rfl]
    have : ∑ i ∈ Ico w (L - w), (digit a i v : ℝ) - M =
        ((z a v : ℝ) - M) - ((z a v : ℝ) - ∑ i ∈ Ico w (L - w), (digit a i v : ℝ)) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hd.1]
    linarith [hd.2]
  have hpt : ∀ v ∈ range (q a L), |ostYU a L v| ^ (2 * r) ≤
      2 ^ (2 * r - 1) * (((z a v : ℝ) - M) ^ (2 * r) + (2 * A * w) ^ (2 * r)) := by
    intro v hv
    have h1 : |ostYU a L v| ^ (2 * r) ≤ (|(z a v : ℝ) - M| + 2 * A * w) ^ (2 * r) :=
      pow_le_pow_left₀ (abs_nonneg _) (hY v hv) _
    have h2 := add_pow_le (abs_nonneg ((z a v : ℝ) - M)) (by positivity : (0 : ℝ) ≤ 2 * A * w)
      (2 * r)
    have h3 : |(z a v : ℝ) - M| ^ (2 * r) = ((z a v : ℝ) - M) ^ (2 * r) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [h3] at h2
    exact h1.trans h2
  have hsum : (∑ v ∈ range (q a L), |ostYU a L v| ^ (2 * r)) / (q a L : ℝ) ≤
      2 ^ (2 * r - 1) * ((∑ v ∈ range (q a L), ((z a v : ℝ) - M) ^ (2 * r)) / (q a L : ℝ) +
        (2 * A * w) ^ (2 * r)) := by
    rw [div_le_iff₀ hq0]
    calc ∑ v ∈ range (q a L), |ostYU a L v| ^ (2 * r)
        ≤ ∑ v ∈ range (q a L),
            2 ^ (2 * r - 1) * (((z a v : ℝ) - M) ^ (2 * r) + (2 * A * w) ^ (2 * r)) :=
          Finset.sum_le_sum hpt
      _ = 2 ^ (2 * r - 1) * ((∑ v ∈ range (q a L), ((z a v : ℝ) - M) ^ (2 * r)) / (q a L : ℝ) +
            (2 * A * w) ^ (2 * r)) * (q a L : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          field_simp
  refine hsum.trans ?_
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hw2 : (2 * A * (w : ℝ)) ^ (2 * r) ≤ (C' * L) ^ r * (r.factorial : ℝ) := by
    rw [pow_mul]
    have h1 : ((2 * A * (w : ℝ)) ^ 2) ^ r ≤ (L : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hwA r
    have h2 : (L : ℝ) ^ r ≤ (C' * L) ^ r :=
      pow_le_pow_left₀ hL0 (le_mul_of_one_le_left hL0 hC'1) r
    have h3 : (C' * L) ^ r ≤ (C' * L) ^ r * (r.factorial : ℝ) :=
      le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos r))
    exact h1.trans (h2.trans h3)
  have hev' : (∑ v ∈ range (q a L), ((z a v : ℝ) - M) ^ (2 * r)) / (q a L : ℝ) ≤
      4 * (C' * L) ^ r * (r.factorial : ℝ) := by
    refine hev.trans ?_
    have hCL : (C * L) ^ r ≤ (C' * L) ^ r := by
      refine (le_abs_self _).trans ?_
      rw [abs_pow, abs_mul, abs_of_nonneg hL0]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0) r
    have hf : (0 : ℝ) ≤ (r.factorial : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2r : (2 : ℝ) ^ (2 * r - 1) * 2 = 4 ^ r := by
    rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega, pow_mul]; norm_num
  have hfin : (2 : ℝ) ^ (2 * r - 1) * (4 * (C' * L) ^ r * (r.factorial : ℝ) +
      (C' * L) ^ r * (r.factorial : ℝ)) ≤ 4 * (4 * C' * L) ^ r * (r.factorial : ℝ) := by
    have e : (2 : ℝ) ^ (2 * r - 1) * (4 * (C' * L) ^ r * (r.factorial : ℝ) +
        (C' * L) ^ r * (r.factorial : ℝ)) =
        5 / 2 * ((2 : ℝ) ^ (2 * r - 1) * 2) * (C' * L) ^ r * (r.factorial : ℝ) := by ring
    have h4 : (4 * C' * L : ℝ) ^ r = 4 ^ r * (C' * L) ^ r := by rw [mul_assoc, mul_pow]
    rw [e, h2r, h4]
    have : (0 : ℝ) ≤ 4 ^ r * (C' * L) ^ r * (r.factorial : ℝ) := by positivity
    linarith
  calc 2 ^ (2 * r - 1) * ((∑ v ∈ range (q a L), ((z a v : ℝ) - M) ^ (2 * r)) / (q a L : ℝ) +
        (2 * A * w) ^ (2 * r))
      ≤ (2 : ℝ) ^ (2 * r - 1) * (4 * (C' * L) ^ r * (r.factorial : ℝ) +
          (C' * L) ^ r * (r.factorial : ℝ)) := by gcongr
    _ ≤ 4 * (4 * C' * L) ^ r * (r.factorial : ℝ) := hfin

end GelfondSarnak.LocalLaws
