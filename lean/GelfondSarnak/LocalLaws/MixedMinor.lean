import GelfondSarnak.LocalLaws.MixedOffCentre
import GelfondSarnak.LocalLaws.MixedAsymp
import GelfondSarnak.LocalLaws.OstDyadic
import GelfondSarnak.LocalLaws.BlockModes

/-!
# Mixed laws: Lemma `cllt:jointminor` (Arithmetic modes)

"If `e^{-L+w/2} ≤ |α| ≤ e^{-w/2}` then `|𝔼_X 1_{E_b} e(αP(n))| ≪ exp(−c w)`. This also holds
with the indicator omitted."

The indicator of `E_b = {P(n) ≡ b (mod q − 1)}` is expanded into the `q − 1` characters
`e(k(P(n) − b)/(q − 1))`; each twisted phase `(α + k/(q−1)) P(n)` has leading coefficient
within `|α A|` of the rational `kA/(q−1)` and at distance `≥ 1/(2(q−1)b₀R)` from every other
rational of denominator at most `R = e^{w/16}`. The dyadic minor arc bound of `ost_dyadic_minor`,
from `cterm_minor_five`, i.e. Lemmas `a:classical-prime-minor-leading` and `a:linear-minor` applies
on `[X e^{-w/(16s)}, X]`; the numerical conclusion is the one of `block_final`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets Filter Polynomial
open scoped BigOperators

/-- The twisted phase polynomial `α P(x) + (k/d)(P(x) − b)`. -/
def mixedMinorPoly (P : Polynomial ℚ) (α : ℝ) (d k : ℕ) (b : ℤ) : Polynomial ℝ :=
  Polynomial.C α * mixedRealPoly P + mixedResidueTwist P d k b

theorem mixedMinorPoly_natDegree (P : Polynomial ℚ) (α : ℝ) (d k : ℕ) (b : ℤ) :
    (mixedMinorPoly P α d k b).natDegree ≤ P.natDegree := by
  unfold mixedMinorPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (mixedResidueTwist_natDegree _ _ _ _))
  exact (Polynomial.natDegree_C_mul_le _ _).trans (mixedRealPoly_natDegree P).le

theorem mixedMinorPoly_coeff {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree) (α : ℝ) (d k : ℕ)
    (b : ℤ) :
    (mixedMinorPoly P α d k b).coeff P.natDegree =
      (α + (k : ℝ) / d) * (P.leadingCoeff : ℝ) := by
  unfold mixedMinorPoly mixedResidueTwist mixedRealPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C, if_neg (by omega), Polynomial.coeff_map, Polynomial.leadingCoeff]
  simp only [eq_ratCast, sub_zero]
  ring

theorem mixedMinorPoly_eval {P : Polynomial ℚ} (hP : IntValuedPos P) (α : ℝ) (d k : ℕ) (b : ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    (mixedMinorPoly P α d k b).eval (n : ℝ) =
      α * (intEval P n : ℝ) + (k : ℝ) * (((intEval P n - b : ℤ) : ℝ) / d) := by
  unfold mixedMinorPoly
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ← mixed_intEval_cast_real hP hn,
    mixedResidueTwist_eval hP d k b hn]

/-- The residue expansion of the selected sample mean of `e(αP(n))`. -/
theorem mixed_minor_expand {P : Polynomial ℚ} (hP : IntValuedPos P) {q : ℕ} (hq : 2 ≤ q)
    (b : Bool) (X : ℝ) (r : ℤ) (α : ℝ) :
    sampleMean b X (fun n => if intEval P n ≡ r [ZMOD ((q : ℤ) - 1)] then
        eR (α * (intEval P n : ℝ)) else 0) =
      (((q - 1 : ℕ) : ℂ))⁻¹ * ∑ k ∈ Finset.range (q - 1),
        ((sampleSize b X : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ((sampleWeight b).value n : ℂ) *
            GelfondSarnak.e ((mixedMinorPoly P α (q - 1) k r).eval (n : ℝ)) := by
  have hd : 1 ≤ q - 1 := by omega
  have hqz : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  unfold sampleMean
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hind := mixed_residue_indicator (q - 1) hd (intEval P n) r
  rw [hqz] at hind
  have hexp : (if intEval P n ≡ r [ZMOD ((q : ℤ) - 1)] then eR (α * (intEval P n : ℝ)) else 0) =
      (if intEval P n ≡ r [ZMOD ((q : ℤ) - 1)] then (1 : ℂ) else 0) *
        eR (α * (intEval P n : ℝ)) := by
    split_ifs <;> simp
  rw [hexp, hind]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mixedMinorPoly_eval hP α (q - 1) k r hn1, ← mixed_eR_eq_e, mixed_eR_add]
  ring

/-- The unselected sample mean of `e(αP(n))`. -/
theorem mixed_minor_expand_all {P : Polynomial ℚ} (hP : IntValuedPos P) (d : ℕ) (b : Bool)
    (X : ℝ) (r : ℤ) (α : ℝ) :
    sampleMean b X (fun n => eR (α * (intEval P n : ℝ))) =
      ((sampleSize b X : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ((sampleWeight b).value n : ℂ) *
          GelfondSarnak.e ((mixedMinorPoly P α d 0 r).eval (n : ℝ)) := by
  unfold sampleMean
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [mixedMinorPoly_eval hP α d 0 r hn1, ← mixed_eR_eq_e]
  simp

/-- The gap condition: every rational of denominator at most `R` other than `kA/d` is at
distance at least `1/(d b₀ R) − |αA| ≥ |αA|` from the coefficient `(α + k/d)A`. -/
theorem mixed_minor_gap {a0 b0 d k : ℕ} (ha0 : 1 ≤ a0) (hb0 : 1 ≤ b0) (hd : 1 ≤ d) {α R : ℝ}
    (hR : 0 < R) (hsmall : 2 * |α| * ((a0 : ℝ) / b0) * d * b0 * R ≤ 1) (num : ℤ) (q' : ℕ)
    (hq1 : 1 ≤ q') (hqR : (q' : ℝ) ≤ R) :
    |α| * ((a0 : ℝ) / b0) ≤ |(α + (k : ℝ) / d) * ((a0 : ℝ) / b0) - (num : ℝ) / q'| := by
  have hb0r : (0 : ℝ) < b0 := by exact_mod_cast hb0
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hqr : (0 : ℝ) < q' := by exact_mod_cast hq1
  have ha0r : (0 : ℝ) < a0 := by exact_mod_cast ha0
  set N : ℤ := (k : ℤ) * a0 * q' - num * d * b0 with hN
  have hkey : (k : ℝ) / d * ((a0 : ℝ) / b0) - (num : ℝ) / q' = (N : ℝ) / (d * b0 * q') := by
    rw [hN]; push_cast; field_simp
  have hsplit : (α + (k : ℝ) / d) * ((a0 : ℝ) / b0) - (num : ℝ) / q' =
      α * ((a0 : ℝ) / b0) + (N : ℝ) / (d * b0 * q') := by
    rw [← hkey]; ring
  rw [hsplit]
  have hA : 0 < (a0 : ℝ) / b0 := div_pos ha0r hb0r
  by_cases hN0 : N = 0
  · rw [hN0]; simp [abs_mul, abs_of_pos hA]
  · have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
    have hden : 0 < (d : ℝ) * b0 * q' := by positivity
    have h1 : 1 / ((d : ℝ) * b0 * R) ≤ |(N : ℝ) / (d * b0 * q')| := by
      rw [abs_div, abs_of_pos hden, div_le_div_iff₀ (by positivity) hden]
      have : (d : ℝ) * b0 * q' ≤ d * b0 * R := by gcongr
      nlinarith
    have h2 : 2 * (|α| * ((a0 : ℝ) / b0)) ≤ 1 / ((d : ℝ) * b0 * R) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 := abs_sub_abs_le_abs_sub ((N : ℝ) / (d * b0 * q')) (-(α * ((a0 : ℝ) / b0)))
    rw [abs_neg, abs_mul, abs_of_pos hA, sub_neg_eq_add, add_comm] at h3
    linarith

set_option maxHeartbeats 1000000 in
/-- The dyadic minor-arc estimate for one twisted phase, in the scales of `cllt:jointminor`:
`R = e^{w/16}`, `Y₀ = X e^{-w/(16s)}`. -/
theorem mixed_minor_sum {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {d : ℕ} (hd : 1 ≤ d) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Cm W₀ M : ℝ, 0 ≤ M ∧ ∀ (X w : ℝ), 16 ≤ X → W₀ ≤ w →
      w ≤ Real.log X / 2 → M * Real.log (Real.log X) ≤ w →
      ∀ (b : Bool) (k : ℕ) (r : ℤ) (α : ℝ),
      Real.exp (-((P.natDegree : ℝ) * Real.log X) + w / 2) ≤ |α| → |α| ≤ Real.exp (-(w / 2)) →
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sampleWeight b).value n : ℂ) *
          GelfondSarnak.e ((mixedMinorPoly P α d k r).eval (n : ℝ))‖ ≤
        sampleSize b X * (Cm * Real.exp (-(κ / 2 * w))) := by
  obtain ⟨K, c, A, hK, hc, hdy⟩ := ost_dyadic_minor P.natDegree hdeg
  set s := P.natDegree with hs
  have hnum : 0 < P.leadingCoeff.num := Rat.num_pos.2 hlead
  obtain ⟨a0, ha0def⟩ : ∃ a0, a0 = P.leadingCoeff.num.toNat := ⟨_, rfl⟩
  obtain ⟨b0, hb0def⟩ : ∃ b0, b0 = P.leadingCoeff.den := ⟨_, rfl⟩
  have ha0z : (a0 : ℤ) = P.leadingCoeff.num := by rw [ha0def]; exact Int.toNat_of_nonneg hnum.le
  have ha0 : 1 ≤ a0 := by omega
  have hb0 : 1 ≤ b0 := by rw [hb0def]; exact P.leadingCoeff.den_pos
  have hlcr : (P.leadingCoeff : ℝ) = (a0 : ℝ) / b0 := by
    rw [show ((a0 : ℕ) : ℝ) = ((a0 : ℤ) : ℝ) by norm_cast, ha0z, Rat.cast_def, hb0def]
  have hb0r : (1 : ℝ) ≤ b0 := by exact_mod_cast hb0
  have ha0r : (1 : ℝ) ≤ a0 := by exact_mod_cast ha0
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hdeg
  have hA : 0 < (a0 : ℝ) / b0 := by positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (1 / (16 * (s : ℝ))) (c / 16) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact lt_min (by positivity) (by positivity)
  have hκs : κ ≤ 1 / (16 * (s : ℝ)) := by rw [hκ]; exact min_le_left _ _
  have hκc : κ ≤ c / 16 := by rw [hκ]; exact min_le_right _ _
  have hκ16 : κ ≤ 1 / 16 := hκs.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Cm, hCm⟩ : ∃ Cm : ℝ, Cm = (6 / Real.log 2) * (2 + 4 * K) * 2 ^ (A + 1) := ⟨_, rfl⟩
  refine ⟨κ, hκ0, Cm, 16 * Real.log 2 + 8 / 3 * |Real.log ((a0 : ℝ) / b0)| +
    16 / 7 * |Real.log (2 * ((a0 : ℝ) / b0) * d * b0)| + 1, 2 * ((A : ℝ) + 2) / κ,
    by positivity, ?_⟩
  intro X w hX hW hwX hMw b k r α hα1 hα2
  have hab1 : 0 ≤ 8 / 3 * |Real.log ((a0 : ℝ) / b0)| := by positivity
  have hab2 : 0 ≤ 16 / 7 * |Real.log (2 * ((a0 : ℝ) / b0) * d * b0)| := by positivity
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hw0 : 0 < w := by
    have : 0 ≤ 8 / 3 * |Real.log ((a0 : ℝ) / b0)| := by positivity
    have : 0 ≤ 16 / 7 * |Real.log (2 * ((a0 : ℝ) / b0) * d * b0)| := by positivity
    linarith
  have hwlog : w ≤ Real.log X := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (w / 16) := ⟨_, rfl⟩
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = Real.exp (Real.log X - w / (16 * s)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hws : w / (16 * s) ≤ w / 16 := div_le_div_of_nonneg_left hw0.le (by norm_num)
    (by linarith)
  have hY0half : Real.log X / 2 ≤ Real.log X - w / (16 * s) := by
    have : w / 16 ≤ w := by linarith
    linarith
  have hsqrt : Real.exp (Real.log X / 2) ≤ Y0 := by rw [hY0]; exact Real.exp_le_exp.2 hY0half
  have hsq2 : Real.exp (Real.log X / 2) ^ 2 = X := by
    rw [← Real.exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * (Real.log X / 2) = Real.log X by ring, Real.exp_log hX0]
  have h4 : 4 ≤ Real.exp (Real.log X / 2) := by
    by_contra hc'
    push_neg at hc'
    have := mul_self_lt_mul_self (Real.exp_pos _).le hc'
    rw [← sq, hsq2] at this; linarith
  have hY03 : 3 ≤ Y0 := by linarith
  have hY0X : Y0 ≤ X := by
    have : 0 ≤ w / (16 * s) := by positivity
    rw [hY0]
    calc Real.exp (Real.log X - w / (16 * s)) ≤ Real.exp (Real.log X) :=
          Real.exp_le_exp.2 (by linarith)
      _ = X := Real.exp_log hX0
  have hE2 : 2 ≤ E := by
    rw [hE, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    exact Real.exp_le_exp.2 (by linarith)
  have hEY0 : E ≤ Y0 := by
    rw [hE, hY0]; exact Real.exp_le_exp.2 (by linarith)
  -- the gap
  have hγ0 : 0 < |α| * ((a0 : ℝ) / b0) := by
    have : 0 < |α| := lt_of_lt_of_le (Real.exp_pos _) hα1
    positivity
  have hY0s : Y0 ^ s = Real.exp ((s : ℝ) * Real.log X - w / 16) := by
    rw [hY0, ← Real.exp_nat_mul]
    congr 1
    field_simp
  have hRγ : E ^ (0 + 1) < |α| * ((a0 : ℝ) / b0) * Y0 ^ s := by
    rw [zero_add, pow_one, hY0s]
    have hlow : Real.exp (-((s : ℝ) * Real.log X) + w / 2) * ((a0 : ℝ) / b0) *
        Real.exp ((s : ℝ) * Real.log X - w / 16) ≤
        |α| * ((a0 : ℝ) / b0) * Real.exp ((s : ℝ) * Real.log X - w / 16) := by
      gcongr
    refine lt_of_lt_of_le ?_ hlow
    have e1 : Real.exp (-((s : ℝ) * Real.log X) + w / 2) * ((a0 : ℝ) / b0) *
        Real.exp ((s : ℝ) * Real.log X - w / 16) = ((a0 : ℝ) / b0) * Real.exp (7 * w / 16) := by
      rw [mul_comm (Real.exp _) ((a0 : ℝ) / b0), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have e2 : ((a0 : ℝ) / b0) * Real.exp (7 * w / 16) =
        Real.exp (Real.log ((a0 : ℝ) / b0) + 7 * w / 16) := by
      rw [Real.exp_add, Real.exp_log hA]
    rw [hE, e1, e2]
    refine Real.exp_lt_exp.2 ?_
    have := neg_abs_le (Real.log ((a0 : ℝ) / b0))
    have : 0 ≤ 16 / 7 * |Real.log (2 * ((a0 : ℝ) / b0) * d * b0)| := by positivity
    linarith
  have hsmall : 2 * |α| * ((a0 : ℝ) / b0) * d * b0 * E ≤ 1 := by
    have hpos : 0 < 2 * ((a0 : ℝ) / b0) * d * b0 := by positivity
    calc 2 * |α| * ((a0 : ℝ) / b0) * d * b0 * E
        = (2 * ((a0 : ℝ) / b0) * d * b0) * (|α| * E) := by ring
      _ ≤ (2 * ((a0 : ℝ) / b0) * d * b0) * (Real.exp (-(w / 2)) * Real.exp (w / 16)) := by
          rw [hE]; gcongr
      _ = Real.exp (Real.log (2 * ((a0 : ℝ) / b0) * d * b0) - 7 * w / 16) := by
          rw [Real.exp_sub, Real.exp_log hpos, ← Real.exp_add]
          rw [eq_div_iff (Real.exp_pos _).ne', mul_assoc, ← Real.exp_add]
          rw [show -(w / 2) + w / 16 + 7 * w / 16 = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := le_abs_self (Real.log (2 * ((a0 : ℝ) / b0) * d * b0))
          have : 0 ≤ 8 / 3 * |Real.log ((a0 : ℝ) / b0)| := by positivity
          linarith
  have hgap : ∀ (num : ℤ) (q' : ℕ), 1 ≤ q' → (q' : ℝ) ≤ E →
      |α| * ((a0 : ℝ) / b0) / (q' : ℝ) ^ 0 ≤
        |(mixedMinorPoly P α d k r).coeff s - (num : ℝ) / (q' : ℝ)| := by
    intro num q' hq1 hqE
    rw [pow_zero, div_one, hs, mixedMinorPoly_coeff hdeg, hlcr]
    exact mixed_minor_gap ha0 hb0 hd hE0 hsmall num q' hq1 hqE
  have hbound := hdy (X := X) (Y0 := Y0) (R := E) (γ := |α| * ((a0 : ℝ) / b0)) 0 hY03 hY0X
    hE2 hEY0 hγ0 hRγ (mixedMinorPoly P α d k r) (mixedMinorPoly_natDegree P α d k r) hgap
    (sampleWeight b) 1 ⌊X⌋₊ (Nat.floor_le hX0.le)
  refine hbound.trans ?_
  -- the numerical conclusion (`block_final`)
  have hL1 : 1 ≤ 1 + Real.log (2 * X) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); linarith
  have hL2 : 1 + Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have h16 : Real.log 16 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hee : 0 < Real.exp (-(κ * w)) := Real.exp_pos _
  have hY0e : Y0 ≤ X * Real.exp (-(κ * w)) := by
    rw [hY0, Real.exp_sub, Real.exp_log hX0, div_eq_mul_inv, ← Real.exp_neg]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    calc κ * w * (16 * s) ≤ 1 / (16 * (s : ℝ)) * w * (16 * s) := by gcongr
      _ = w := by field_simp
  have hEc : E ^ (-c) ≤ Real.exp (-(κ * w)) := by
    rw [hE, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hκc hw0.le
    linarith
  have hY0q : Y0 ^ (-1 / 4 : ℝ) ≤ Real.exp (-(κ * w)) := by
    rw [hY0, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hκ16 hw0.le
    nlinarith
  have hpow : Real.log X ^ (A + 2) * Real.exp (-(κ * w)) ≤ Real.exp (-(κ / 2 * w)) := by
    have hlX : Real.log X ^ (A + 2) = Real.exp (((A + 2 : ℕ) : ℝ) * Real.log (Real.log X)) := by
      rw [Real.exp_nat_mul, Real.exp_log hlogX]
    rw [hlX, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : ((A + 2 : ℕ) : ℝ) * Real.log (Real.log X) =
        κ / 2 * (2 * ((A : ℝ) + 2) / κ * Real.log (Real.log X)) := by
      push_cast; field_simp
    have h2 := mul_le_mul_of_nonneg_left hMw (show 0 ≤ κ / 2 by positivity)
    linarith
  have hcard := mixed_sampleSize_lower b (show (2 : ℝ) ≤ X by linarith)
  have hfin := block_final (L := 1 + Real.log (2 * X)) (lgX := Real.log X) (Y0 := Y0) (E := E)
    (card := sampleSize b X) (Cm := Cm) A hX0 hK hL1 hL2 hlogX (by linarith) hY0e hEc hY0q hee
    hpow (Real.exp_pos _) hcard (le_of_eq hCm.symm)
  exact hfin

theorem mixed_norm_avg_le {d : ℕ} (hd : 1 ≤ d) {B E : ℝ} (hB : 0 < B) (S : ℕ → ℂ)
    (hS : ∀ k ∈ Finset.range d, ‖S k‖ ≤ B * E) :
    ‖((d : ℂ))⁻¹ * ∑ k ∈ Finset.range d, ((B : ℝ) : ℂ)⁻¹ * S k‖ ≤ E := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hdr]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range d, ‖((B : ℝ) : ℂ)⁻¹ * S k‖ ≤ ∑ _k ∈ Finset.range d, E := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB,
          inv_mul_le_iff₀ hB]
        exact hS k hk
    _ = d * E := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Paper: Lemma `cllt:jointminor` (Arithmetic modes). -/
theorem mixedArithmeticModes_holds : MixedArithmeticModesStatement := by
  intro P hP hdeg hlead q hq primeStarts η hη hη4
  have hd : 1 ≤ q - 1 := by omega
  obtain ⟨κ, hκ, Cm, W₀, M, hM, hsum⟩ := mixed_minor_sum hdeg hlead hd
  have hs1 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hdeg
  have hs0 : (0 : ℝ) < P.natDegree := by linarith
  have hLt := mixed_tendsto_L hdeg
  have hw_tend : Tendsto (fun L : ℝ => mixedW η L) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  have hwL_tend : Tendsto (fun L : ℝ => L ^ (η / 3 - 1)) atTop (nhds 0) := by
    have := tendsto_rpow_neg_atTop (show 0 < 1 - η / 3 by linarith)
    convert this using 2; ring
  have hlogo := (isLittleO_log_rpow_atTop (show 0 < η / 3 by linarith)).bound
    (show (0 : ℝ) < 1 / (M + 1) by positivity)
  have hevL : ∀ᶠ L : ℝ in atTop, W₀ ≤ mixedW η L ∧
      L ^ (η / 3 - 1) ≤ 1 / (2 * (P.natDegree : ℝ)) ∧
      ‖Real.log L‖ ≤ 1 / (M + 1) * ‖L ^ (η / 3)‖ ∧ 1 ≤ L := by
    filter_upwards [hw_tend.eventually (eventually_ge_atTop W₀),
      hwL_tend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (P.natDegree : ℝ)))),
      hlogo, eventually_ge_atTop 1] with L e1 e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (16 : ℝ)).and
    (hLt.eventually hevL))
  refine ⟨κ / 2, by positivity, Cm, X₀, fun X hX b α hα1 hα2 => ?_⟩
  obtain ⟨hX16, hW, hwL, hlog, hL1⟩ := hX₀ X hX
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hLdef : mixedL P.natDegree X = (P.natDegree : ℝ) * Real.log X := rfl
  have hLpos : 0 < mixedL P.natDegree X := by rw [hLdef]; positivity
  have hwX : mixedW η (mixedL P.natDegree X) ≤ Real.log X / 2 := by
    have e : mixedW η (mixedL P.natDegree X) =
        mixedL P.natDegree X ^ (η / 3 - 1) * mixedL P.natDegree X := by
      rw [Real.rpow_sub_one hLpos.ne', div_mul_cancel₀ _ hLpos.ne']; rfl
    rw [e]
    calc mixedL P.natDegree X ^ (η / 3 - 1) * mixedL P.natDegree X ≤
          1 / (2 * (P.natDegree : ℝ)) * mixedL P.natDegree X :=
          mul_le_mul_of_nonneg_right hwL hLpos.le
      _ = Real.log X / 2 := by rw [hLdef]; field_simp
  have hMw : M * Real.log (Real.log X) ≤ mixedW η (mixedL P.natDegree X) := by
    have h1 : Real.log X ≤ mixedL P.natDegree X := by
      rw [hLdef]; exact le_mul_of_one_le_left hlogX.le hs1
    have h2 : Real.log (Real.log X) ≤ Real.log (mixedL P.natDegree X) :=
      Real.log_le_log hlogX h1
    have hw0 : 0 ≤ mixedW η (mixedL P.natDegree X) := Real.rpow_nonneg hLpos.le _
    have h3 : Real.log (mixedL P.natDegree X) ≤ 1 / (M + 1) * mixedW η (mixedL P.natDegree X) := by
      have := hlog
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hLpos.le (η / 3))] at this
      exact (le_abs_self _).trans this
    calc M * Real.log (Real.log X) ≤ M * Real.log (mixedL P.natDegree X) :=
          mul_le_mul_of_nonneg_left h2 hM
      _ ≤ M * (1 / (M + 1) * mixedW η (mixedL P.natDegree X)) :=
          mul_le_mul_of_nonneg_left h3 hM
      _ ≤ mixedW η (mixedL P.natDegree X) := by
          rw [← mul_assoc, show M * (1 / (M + 1)) = M / (M + 1) by ring]
          have : M / (M + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          exact mul_le_of_le_one_left hw0 this
  have hB : 0 < sampleSize primeStarts X := mixed_sampleSize_pos primeStarts (by linarith)
  have hbd := fun k r => hsum X (mixedW η (mixedL P.natDegree X)) hX16 hW hwX hMw primeStarts k r
    α hα1 hα2
  constructor
  · rw [mixed_minor_expand hP hq primeStarts X b α]
    exact mixed_norm_avg_le hd hB _ fun k _ => hbd k b
  · rw [mixed_minor_expand_all hP (q - 1) primeStarts X 0 α, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB, inv_mul_le_iff₀ hB]
    exact hbd 0 0

end GelfondSarnak.LocalLaws
