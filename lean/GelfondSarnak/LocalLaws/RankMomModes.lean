import GelfondSarnak.LocalLaws.RankMomRes

/-!
# The nonzero modes against the smoothed resonance

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, "Grids and products": "On the
class `n ≡ r (mod T₁)` and with `χ̃(v) = f_r(t(n))`, write the class indicator as an average of
additive characters `e(q(n − r)/T₁)`. Every resulting phase is a polynomial of degree `≤ s` with
leading coefficient `A₀λ/c + (k·α + q)/T₁`", and "the model term is
`|E e(−λU)| ≤ β^{−h}/(π|λ|)`".

* `rmomPhase`: the phase `qn/T + ∑_{l,p} k_{lp}β^{p+1}n^{l+1}/T − λ(P(n) + b)/c` of the class
  character `q`, the table mode `j` and the frequency `λ`;
* `rmom_ct_mul_e`: the expansion `χ̃(n)e(−λv_n/c) = ∑_{r,j,q} (A_{rj}e(−qr/T)/T) e(Q_{qj}(n))`;
* `rmom_sample_mode`: `|E_X χ̃(n)e(−λv_n/c)| ≤ T · #modes · max|E_X e(Q)|`;
* `rmom_phase_natDegree`, `rmom_phase_coeff`: `deg Q ≤ s` and its leading coefficient;
* `rmom_model_e_le`: `|E e(−λU)| ≤ β^{−h}/(π|λ|)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The phase `Q_{r,q,j}(x) = q(x − r)/T + ∑_{l,p} k_{lp}β^{p+1}x^{l+1}/T − λ(P(x) + b)/c`. -/
def rmomPhase (β : ℝ) [Fact (IsIntegral ℤ β)] (s T KF : ℕ) (P : Polynomial ℚ) (b : ℕ)
    (c lam : ℝ) (r q : ℕ) (j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) :
    Polynomial ℝ :=
  Polynomial.C ((q : ℝ) / T) * (Polynomial.X - Polynomial.C (r : ℝ)) +
    ∑ lp : Fin s × Fin (dimP β - 1),
      Polynomial.C ((freqF j lp : ℝ) * β ^ ((lp.2 : ℕ) + 1) / T) *
        Polynomial.X ^ ((lp.1 : ℕ) + 1) -
    Polynomial.C (lam / c) * (P.map (algebraMap ℚ ℝ) + Polynomial.C (b : ℝ))

theorem rmom_phase_eval {s T KF : ℕ} {P : Polynomial ℚ} (hP : IntegerValued P) (b : ℕ)
    (c lam : ℝ) (r q : ℕ) (j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1))
    (n : ℕ) :
    (rmomPhase β s T KF P b c lam r q j).eval (n : ℝ) =
      (q : ℝ) * (((n : ℤ) - r : ℤ) : ℝ) / T + ∑ lp : Fin s × Fin (dimP β - 1),
          (freqF j lp : ℝ) * (β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T) -
        lam * (((intEval P n + b : ℤ) : ℝ) / c) := by
  unfold rmomPhase
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_finsetSum]
  have h := rmom_intEval_cast hP n
  push_cast
  rw [h]
  have e1 : ∀ lp : Fin s × Fin (dimP β - 1), (freqF j lp : ℝ) * β ^ ((lp.2 : ℕ) + 1) / T *
      (n : ℝ) ^ ((lp.1 : ℕ) + 1) =
      (freqF j lp : ℝ) * (β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T) := fun lp => by
    ring
  simp_rw [e1]
  ring

/-- `e(k·{y}) = e(k·y)` for integral `k`, at the common-torus parameter. -/
theorem rmom_ePhase_param {s T KF : ℕ}
    (j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) (n : ℕ) :
    ePhase (dotR (freqF j) (cTermParam β s T n)) =
      e (∑ lp : Fin s × Fin (dimP β - 1),
        (freqF j lp : ℝ) * (β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T)) := by
  rw [cterm_ePhase_eq_e]
  unfold dotR cTermParam
  set y : Fin s × Fin (dimP β - 1) → ℝ :=
    fun lp => β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T with hy
  have h : (∑ lp, (freqF j lp : ℝ) * Int.fract (y lp)) =
      (∑ lp, (freqF j lp : ℝ) * y lp) -
        ((∑ lp, freqF j lp * ⌊y lp⌋ : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lp _ => ?_
    rw [Int.fract]
    ring
  rw [h, e_sub_int]

/-- The class indicator as an average of additive characters. -/
theorem rmom_class_indicator {T : ℕ} (hT : 1 ≤ T) (n r : ℕ) (hr : r < T) :
    (∑ q ∈ range T, e ((q : ℝ) * (((n : ℤ) - r : ℤ) : ℝ) / T)) =
      if n % T = r then (T : ℂ) else 0 := by
  rw [sum_range_e_div hT]
  have hiff : (T : ℤ) ∣ (n : ℤ) - r ↔ n % T = r := by
    rw [← Nat.modEq_iff_dvd]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hr]
    exact eq_comm
  by_cases h : n % T = r
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

/-- Paper, "Grids and products": the expansion of `χ̃(n)e(−λv_n/c)` into class characters
and table modes. -/
theorem rmom_ct_mul_e {s T KF : ℕ} (hT : 1 ≤ T) {P : Polynomial ℚ} (hP : IntegerValued P)
    (A : ℕ → (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) → ℂ) (b : ℕ) (c lam : ℝ)
    (n : ℕ) :
    rmomCT β s T KF A n * e (-lam * (((intEval P n + b : ℤ) : ℝ) / c)) =
      ∑ r ∈ range T, ∑ j, ∑ q ∈ range T,
        (A r j / T) * e ((rmomPhase β s T KF P b c lam r q j).eval (n : ℝ)) := by
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  have hclass : ∀ j, A (n % T) j = ∑ r ∈ range T,
      (∑ q ∈ range T, e ((q : ℝ) * (((n : ℤ) - r : ℤ) : ℝ) / T)) / T * A r j := by
    intro j
    rw [Finset.sum_congr rfl fun r hr => by
      rw [rmom_class_indicator hT n r (mem_range.1 hr)]]
    rw [Finset.sum_eq_single (n % T)]
    · rw [if_pos rfl, div_self hT0, one_mul]
    · intro r _ hr
      rw [if_neg (Ne.symm hr), zero_div, zero_mul]
    · intro h
      exact absurd (mem_range.2 (Nat.mod_lt n (by omega))) h
  unfold rmomCT
  rw [Finset.sum_mul]
  simp_rw [hclass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have he3 : ∀ x y z : ℝ, e (x + y - z) = e x * e y * e (-z) := fun x y z => by
    rw [sub_eq_add_neg, e_add, e_add]
  rw [rmom_ePhase_param, rmom_phase_eval hP, he3, neg_mul]
  ring

omit [Fact (IsIntegral ℤ β)] in
theorem rmom_plawExpect_sum {ι : Type} (S : Finset ι) (ps : Bool) (X : ℝ) (f : ι → ℕ → ℂ) :
    plawExpect ps X (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, plawExpect ps X (f i) := by
  unfold plawExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

omit [Fact (IsIntegral ℤ β)] in
theorem rmom_plawExpect_const_mul (ps : Bool) (X : ℝ) (a : ℂ) (f : ℕ → ℂ) :
    plawExpect ps X (fun n => a * f n) = a * plawExpect ps X f := by
  unfold plawExpect
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Paper, "Grids and products": the sample side of a nonzero mode, reduced to the phases
`Q_{q,j}`. -/
theorem rmom_sample_mode {s T KF : ℕ} (hT : 1 ≤ T) {P : Polynomial ℚ} (hP : IntegerValued P)
    (A : ℕ → (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) → ℂ)
    (hA : ∀ r j, ‖A r j‖ ≤ 1) (b : ℕ) (c lam : ℝ) (ps : Bool) (X : ℝ) {η₀ : ℝ}
    (hQ : ∀ r < T, ∀ q < T, ∀ j, ‖plawExpect ps X
      (fun n => e ((rmomPhase β s T KF P b c lam r q j).eval (n : ℝ)))‖ ≤ η₀) :
    ‖plawExpect ps X (fun n => rmomCT β s T KF A n *
        e (-lam * (((intEval P n + b : ℤ) : ℝ) / c)))‖ ≤
      T * (Fintype.card (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) : ℝ) * η₀ := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  simp_rw [rmom_ct_mul_e hT hP A b c lam]
  rw [rmom_plawExpect_sum]
  have hterm : ∀ r ∈ range T, ∀ j, ∀ q ∈ range T,
      ‖plawExpect ps X (fun n => (A r j / T) *
        e ((rmomPhase β s T KF P b c lam r q j).eval (n : ℝ)))‖ ≤ η₀ / T := by
    intro r hr j q hq
    rw [rmom_plawExpect_const_mul, norm_mul, norm_div, Complex.norm_natCast]
    calc ‖A r j‖ / T * ‖plawExpect ps X
          (fun n => e ((rmomPhase β s T KF P b c lam r q j).eval (n : ℝ)))‖
        ≤ 1 / T * η₀ := mul_le_mul (div_le_div_of_nonneg_right (hA r j) hT0.le)
          (hQ r (mem_range.1 hr) q (mem_range.1 hq) j) (norm_nonneg _) (by positivity)
      _ = η₀ / T := by ring
  calc ‖∑ r ∈ range T, plawExpect ps X (fun n => ∑ j, ∑ q ∈ range T,
          (A r j / T) * e ((rmomPhase β s T KF P b c lam r q j).eval (n : ℝ)))‖
      ≤ ∑ r ∈ range T, ∑ j, ∑ q ∈ range T, η₀ / T := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
        rw [rmom_plawExpect_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [rmom_plawExpect_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hterm r hr j q hq)
    _ = T * (Fintype.card (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) : ℝ) *
          η₀ := by
        simp only [Finset.sum_const, card_range, card_univ, nsmul_eq_mul]
        field_simp

/-- `deg Q_{q,j} ≤ s`. -/
theorem rmom_phase_natDegree {s T KF : ℕ} (hs : 1 ≤ s) {P : Polynomial ℚ}
    (hPs : P.natDegree = s) (b : ℕ) (c lam : ℝ) (r q : ℕ)
    (j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) :
    (rmomPhase β s T KF P b c lam r q j).natDegree ≤ s := by
  unfold rmomPhase
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_le.trans hs
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun lp _ => ?_
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have := lp.1.2
      omega
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_map_le).trans hPs.le
    · rw [Polynomial.natDegree_C]; exact Nat.zero_le _

/-- The leading coefficient of `Q_{q,j}`:
`−(λ/c)A₀ + (∑_p k_{s−1,p}β^{p+1} + [s = 1]q)/T`. -/
theorem rmom_phase_coeff {s T KF : ℕ} (hs : 1 ≤ s) {P : Polynomial ℚ}
    (hPs : P.natDegree = s) (b : ℕ) (c lam : ℝ) (r q : ℕ)
    (j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) :
    (rmomPhase β s T KF P b c lam r q j).coeff s =
      -(lam / c * (P.leadingCoeff : ℝ)) +
        ((∑ p : Fin (dimP β - 1), ((freqF j (⟨s - 1, by omega⟩, p) : ℤ) : ℝ) *
            β ^ ((p : ℕ) + 1)) +
          (((if s = 1 then (q : ℤ) else 0) : ℤ) : ℝ)) / T := by
  unfold rmomPhase
  have hs0 : s ≠ 0 := by omega
  have hlc : P.coeff s = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hPs]
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X, Polynomial.coeff_C, if_neg hs0, sub_zero,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_map, Polynomial.coeff_C, if_neg hs0, add_zero, hlc]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Fintype.sum_prod_type]
  have hl : ∀ l : Fin s, (∑ p : Fin (dimP β - 1),
      (if s = (l : ℕ) + 1 then (freqF j (l, p) : ℝ) * β ^ ((p : ℕ) + 1) / T else 0)) =
      if l = ⟨s - 1, by omega⟩ then ∑ p : Fin (dimP β - 1),
        (freqF j (l, p) : ℝ) * β ^ ((p : ℕ) + 1) / T else 0 := by
    intro l
    by_cases hl : l = ⟨s - 1, by omega⟩
    · rw [if_pos hl]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [if_pos (by rw [hl]; simp only; omega)]
    · rw [if_neg hl]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [if_neg]
      intro h
      apply hl
      ext
      simp only
      omega
  simp_rw [hl]
  rw [Finset.sum_ite_eq' Finset.univ (⟨s - 1, by omega⟩ : Fin s), if_pos (Finset.mem_univ _)]
  have hq : (q : ℝ) / T * (if 1 = s then 1 else 0) =
      (((if s = 1 then (q : ℤ) else 0) : ℤ) : ℝ) / T := by
    by_cases h1 : s = 1
    · rw [if_pos h1.symm, if_pos h1]; push_cast; ring
    · rw [if_neg (Ne.symm h1), if_neg h1]; push_cast; ring
  rw [hq, eq_ratCast]
  rw [add_div, Finset.sum_div]
  ring

omit [Fact (IsIntegral ℤ β)] in
/-- Paper, "Grids and products": the model term `|E e(−λU)| ≤ β^{−h}/(π|λ|)`. -/
theorem rmom_model_e_le (hβ : 0 < β) (h : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    ‖∫ x, e (-lam * x) ∂modelMeasure β h‖ ≤ (β ^ h)⁻¹ * (1 / (Real.pi * |lam|)) := by
  rw [integral_modelMeasure hβ, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (pow_pos hβ h))]
  exact mul_le_mul_of_nonneg_left (rmom_integral_e_le hlam (pow_pos hβ h).le)
    (inv_nonneg.2 (pow_pos hβ h).le)

end GelfondSarnak.LocalLaws
