import GelfondSarnak.PisotNumeration.CCharUnifMain
import GelfondSarnak.Arithmetic.WeightProgressions

/-!
# The Type I/II estimates and the weight transfer at one dyadic scale

Paper, proof of Theorem `c:pisot-character`: "Take `U_ar = X^b` and `E = X^{-bζ₂σΘ/8}`.
Then `1 ≤ U_ar ≤ X^{1/4}`, `X^{-1/4} ≤ E ≤ 1`, … makes the displayed estimates the Type I
bound with `E` and the squared Type II bound with `E²`. Lemmas a:l2-bilinear and
a:weight-transfer give `O(X E log^6(2X))` for each listed weight. An arithmetic progression is
inserted by its finite linear Fourier expansion, whose absolute coefficient sum is one."

Here `E = Z^{-κΘ/2}` at the dyadic scale `Z`, `Θ = ‖D θ_{j_*}‖²`; the Type II estimate comes from
`Arithmetic.bilinear_l2_normalization`, the weights from
`Arithmetic.common_weight_transfer_progressions` (which uses `Arithmetic.common_weight_transfer`
and `Arithmetic.progression_sum_bound`). The linear phases of the progression expansion are
absorbed into the twist, whose degree bound is at least one.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Transfer

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The Type I inner range `{n ≤ 2Z : m n ∈ I}` as an interval in `[Z/m, 2Z/m)`. -/
def ccharTypeIInterval {Z : ℝ} (interval : SummationInterval Z) (m : ℕ) (hm : 1 ≤ m) :
    SummationInterval (Z / m) where
  indices := (Finset.Icc 1 ⌊2 * Z⌋₊).filter (fun n => m * n ∈ interval.indices)
  orderConnected := by
    constructor
    intro x hx y hy z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hx hy ⊢
    refine ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, ?_⟩
    exact interval.orderConnected.out hx.2 hy.2
      ⟨Nat.mul_le_mul_left m hz.1, Nat.mul_le_mul_left m hz.2⟩
  lower n hn := by
    have h := interval.lower _ (Finset.mem_filter.mp hn).2
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_iff₀ hm0]; push_cast at h; linarith
  upper n hn := by
    have h := interval.upper _ (Finset.mem_filter.mp hn).2
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [mul_div_assoc', lt_div_iff₀ hm0]; push_cast at h; linarith

theorem cchar_typeISum_eq {Z : ℝ} (f : ℕ → ℂ) (interval : SummationInterval Z) (m : ℕ)
    (hm : 1 ≤ m) :
    typeISum f interval m = ∑ n ∈ (ccharTypeIInterval interval m hm).indices, f (m * n) := by
  classical
  unfold typeISum ccharTypeIInterval
  rw [Finset.sum_filter]

/-- The Type I estimate from the box bounds. -/
theorem cchar_typeI {Z U E C : ℝ} {f : ℕ → ℂ}
    (hbox : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ U ^ 2 → ∀ J : SummationInterval (Z / m),
      ‖∑ y ∈ J.indices, f (m * y)‖ ≤ C * (Z / m) * E) :
    TypeIEstimate Z U E C f := by
  intro interval m hm hmU
  rw [cchar_typeISum_eq f interval m hm]
  exact hbox m hm hmU _

/-- Paper: a:l2-bilinear. The Type II estimate from the averaged pair correlations
on the common product intervals. -/
theorem cchar_typeII {Z U E C : ℝ} {f : ℕ → ℂ} (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hpairs : ∀ (interval : SummationInterval Z) (M Y : ℕ), 1 ≤ M → 1 ≤ Y →
      U / 2 < (M : ℝ) → U / 2 < (Y : ℝ) → Z / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * Z →
      ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices, f (m₁ * n) * conj (f (m₂ * n))‖ ≤
        C * (M : ℝ) ^ 2 * Y * E ^ 2) :
    TypeIIEstimate Z U E C f := by
  intro interval M Y hM hY hMU hYU hXY hYX a b ha
  have hbound := bilinear_l2_normalization (Finset.Ico M (2 * M)) (Finset.Ico Y (2 * Y))
    (productCutoffKernel f (interval.indices : Set ℕ)) a b C M Y E
    hC (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE ha
    (by simpa only [productCutoff_correlation_interval] using
      hpairs interval M Y hM hY hMU hYU hXY hYX)
  simpa only [typeIISum, productCutoffKernel, Finset.mem_coe] using hbound

omit [Fact (IsIntegral ℤ β)] in
theorem cchar_eR_eq_e (t : ℝ) : eR t = e t := by
  rw [eR, e_eq_exp]
  congr 1
  push_cast
  ring

omit [Fact (IsIntegral ℤ β)] in
/-- A linear phase is absorbed into the twist. -/
theorem cchar_ccharF_linear (c : ℝ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (θ : ℕ → ℝ) (Q : Polynomial ℝ) (θ' : ℝ) :
    (fun n => ccharF β c P S b θ Q n * e (θ' * (n : ℝ))) =
      ccharF β c P S b θ (Q + Polynomial.C θ' * Polynomial.X) := by
  funext n
  unfold ccharF
  rw [cchar_eR_eq_e, cchar_eR_eq_e, ← e_add]
  congr 1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem cchar_natDegree_linear (Q : Polynomial ℝ) (θ' : ℝ) {k : ℕ} (hQ : Q.natDegree ≤ k) :
    (Q + Polynomial.C θ' * Polynomial.X).natDegree ≤ max k 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le_max hQ ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

/-- Paper: c:pisot-character (proof), one dyadic scale: from the box bounds (with twist
degree `max k 1`), all five weights on every progression of a dyadic interval `[Z, 2Z)` are
`≤ 204800 C Z E log^6(2Z)` with `E = Z^{-κΘ/2}`. -/
theorem cchar_scale_bound {c : ℝ} {P : Polynomial ℚ} {S : Finset ℕ} {k : ℕ}
    {bexp κ Cb Z₀ : ℝ} (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 4) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hbb : CCharBoxBounds β c P S (max k 1) bexp κ Cb Z₀) (Z : ℝ) (hZ₀ : Z₀ ≤ Z) (hZ3 : 3 ≤ Z)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (jstar : Fin S.card)
    (interval : SummationInterval Z) (weight : Targets.ArithmeticWeight) (d : ℕ) [NeZero d]
    (a : ZMod d) :
    ‖progressionWeightedIntervalSum (ccharF β c P S b θ Q₀) interval weight d a‖ ≤
      204800 * max 1 Cb * Z *
        Z ^ (-(κ * distZ ((resonanceD β : ℝ) * θ (ccharEnum S jstar)) ^ 2 / 2)) *
          Real.log (2 * Z) ^ 6 := by
  set Θ := distZ ((resonanceD β : ℝ) * θ (ccharEnum S jstar)) ^ 2 with hΘ
  have hΘ0 : 0 ≤ Θ := cchar_distZ_sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := cchar_distZ_sq_le _
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  set E := Z ^ (-(κ * Θ / 2)) with hE
  set C := max 1 Cb with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCb : Cb ≤ C := le_max_right _ _
  have hE0 : 0 ≤ E := Real.rpow_nonneg hZ0.le _
  have hE2 : E ^ 2 = Z ^ (-(κ * Θ)) := by
    rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; congr 1; push_cast; ring
  have hEZ : Z ^ (-(κ * Θ)) ≤ E := cchar_rpow_neg_mono hZ1 (by nlinarith)
  have hU1 : 1 ≤ Z ^ bexp := Real.one_le_rpow hZ1 hb0.le
  have hUZ : Z ^ bexp ≤ Z ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 hb1
  have hElow : Z ^ (-1 / 4 : ℝ) ≤ E := Real.rpow_le_rpow_of_exponent_le hZ1 (by nlinarith)
  have hEup : E ≤ 1 := by
    rw [hE]; exact Real.rpow_le_one_of_one_le_of_nonpos hZ1 (by nlinarith)
  have hU2 : (Z ^ bexp) ^ 2 = Z ^ (2 * bexp) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; congr 1; push_cast; ring
  have htypes : ∀ θ' : ℝ,
      TypeIEstimate Z (Z ^ bexp) E C (fun n => ccharF β c P S b θ Q₀ n * e (θ' * (n : ℝ))) ∧
      TypeIIEstimate Z (Z ^ bexp) E C
        (fun n => ccharF β c P S b θ Q₀ n * e (θ' * (n : ℝ))) := by
    intro θ'
    rw [cchar_ccharF_linear]
    obtain ⟨hI, hII⟩ := hbb Z hZ₀ b θ _ (cchar_natDegree_linear Q₀ θ' hQ₀) jstar
    refine ⟨cchar_typeI fun m hm hmU J => ?_, cchar_typeII hE0 (by linarith) fun interval M Y
      hM hY hMU hYU hXY hYX => ?_⟩
    · refine (hI m hm (by rwa [← hU2]) J).trans ?_
      have hzm : 0 ≤ Z / m := div_nonneg hZ0.le (Nat.cast_nonneg _)
      have hz : 0 ≤ Z ^ (-(κ * Θ)) := Real.rpow_nonneg hZ0.le _
      calc Cb * (Z / m) * Z ^ (-(κ * Θ)) ≤ C * (Z / m) * Z ^ (-(κ * Θ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hzm) hz
        _ ≤ C * (Z / m) * E := mul_le_mul_of_nonneg_left hEZ (by positivity)
    · refine (hII interval M Y hM hY hMU hYU hXY hYX).trans ?_
      rw [hE2]
      have hz : 0 ≤ Z ^ (-(κ * Θ)) := Real.rpow_nonneg hZ0.le _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCb (by positivity)) (Nat.cast_nonneg _)) hz
  have hbd : ∀ n : ℕ, ‖ccharF β c P S b θ Q₀ n‖ ≤ 1 :=
    fun n => (cchar_norm_ccharF c P S b θ Q₀ n).le
  have hmain := common_weight_transfer_progressions hZ3 hU1 hUZ hElow hEup hC1 hbd
    (fun θ' => (htypes θ').1) (fun θ' => (htypes θ').2) interval d a
  have hlog : 1 ≤ Real.log (2 * Z) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  by_cases hw : weight = .unit
  · subst hw
    refine hmain.1.trans ?_
    have h6 : 1 ≤ Real.log (2 * Z) ^ 6 := one_le_pow₀ hlog
    have h0 : 0 ≤ C * Z * E := by positivity
    nlinarith
  · exact (hmain.2 weight hw).trans (le_of_eq (by ring))

end GelfondSarnak.PisotNumeration
