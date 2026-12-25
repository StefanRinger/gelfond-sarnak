import GelfondSarnak.LocalLaws.OstPeriodA

/-!
# Period constants, part B (the period product at zero and its eigenvalues)

Paper, `cllt:ostrowski-laws`, Paragraph "Period constants": "For `p ≥ 2` the product at zero
is positive, and for `p = 1` its square is positive. In either case the two eigenvalues are
distinct, the other of strictly smaller modulus, by the quadratic formula and the positive
off-diagonal entries and trace. Both are analytic near zero."

* `ost_mat_zero`: at `t = 0` the period product has entries `≥ 1` off the diagonal, trace `≥ 1`
  (`≥ 3` for `p ≥ 2`) and determinant `(−1)^p`;
* `ost_roots_facts`: `λ(0) > 1`, `|λ₂(0)| < λ(0)`, `λ₂(0) < 1`, `λ₂(0) ≠ 0`;
* analyticity of `λ, λ₂` near zero, `(log λ)'(0) = λ'/λ`, `(log λ)''(0) = λ''/λ − (λ'/λ)²`;
* `ost_decomp`: `A_{k+np+r}(t) = λ(t)^n c_r(t) + λ₂(t)^n d_r(t)` where the discriminant is
  positive.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Matrix Filter Topology
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-- The trace of the period product. -/
def ostPerTr (a : ℕ → ℕ) (l₀ p : ℕ) (t : ℝ) : ℝ := (ostPeriodMat a l₀ p t).trace

/-- The determinant of the period product. -/
def ostPerDet (a : ℕ → ℕ) (l₀ p : ℕ) (t : ℝ) : ℝ := (ostPeriodMat a l₀ p t).det

/-- The discriminant `tr² − 4 det`. -/
def ostPerDisc (a : ℕ → ℕ) (l₀ p : ℕ) (t : ℝ) : ℝ :=
  ostPerTr a l₀ p t ^ 2 - 4 * ostPerDet a l₀ p t

/-- The second root `λ₂(t) = (tr − √(tr² − 4 det))/2`. -/
def ostPerron2 (a : ℕ → ℕ) (l₀ p : ℕ) (t : ℝ) : ℝ :=
  (ostPerTr a l₀ p t - Real.sqrt (ostPerDisc a l₀ p t)) / 2

theorem ostPerron_eq (a : ℕ → ℕ) (l₀ p : ℕ) (t : ℝ) :
    ostPerron a l₀ p t = (ostPerTr a l₀ p t + Real.sqrt (ostPerDisc a l₀ p t)) / 2 := rfl

/-! ## The period product at zero -/

theorem ost_step_zero (a : ℕ → ℕ) (l : ℕ) : ostStep a l 0 = !![(a l : ℝ), 1; 1, 0] := by
  unfold ostStep ostS
  simp

theorem ost_mat_zero (hb : Bounded a A) {l₀ : ℕ} (hl : 1 ≤ l₀) :
    ∀ m : ℕ, 1 ≤ m →
      1 ≤ ostPeriodMat a l₀ m 0 0 0 ∧ 1 ≤ ostPeriodMat a l₀ m 0 0 1 ∧
      1 ≤ ostPeriodMat a l₀ m 0 1 0 ∧ 0 ≤ ostPeriodMat a l₀ m 0 1 1 ∧
      (2 ≤ m → 3 ≤ ostPeriodMat a l₀ m 0 0 0 + ostPeriodMat a l₀ m 0 1 1) ∧
      (ostPeriodMat a l₀ m 0).det = (-1) ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    have ha : (1 : ℝ) ≤ a (l₀ + m) := by exact_mod_cast hb.pos _ (by omega)
    have hstep : ∀ i j, (ostPeriodMat a l₀ (m + 1) 0) i j =
        (ostStep a (l₀ + m) 0 * ostPeriodMat a l₀ m 0) i j := fun _ _ => rfl
    have hdet : (ostPeriodMat a l₀ (m + 1) 0).det = -(ostPeriodMat a l₀ m 0).det := by
      show (ostStep a (l₀ + m) 0 * ostPeriodMat a l₀ m 0).det = _
      rw [Matrix.det_mul, ost_step_zero, Matrix.det_fin_two_of]
      ring
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [hstep, ostPeriodMat, mul_one, ost_step_zero, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
      refine ⟨ha, le_rfl, le_rfl, le_rfl, fun h => by omega, ?_⟩
      rw [Matrix.det_fin_two_of]
      ring
    · obtain ⟨h00, h01, h10, h11, -, hd⟩ := ih (by omega)
      simp only [hstep, Matrix.mul_apply, Fin.sum_univ_two, ost_step_zero, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const, one_mul, zero_mul,
        add_zero]
      refine ⟨?_, ?_, h00, by linarith, fun _ => ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
      · rw [hdet, hd, pow_succ]
        ring

theorem ost_mat0_facts (hb : Bounded a A) {l₀ p : ℕ} (hl : 1 ≤ l₀) (hp : 1 ≤ p) :
    0 < ostPerTr a l₀ p 0 ∧ ostPerDet a l₀ p 0 < ostPerTr a l₀ p 0 - 1 ∧
      0 < ostPerDisc a l₀ p 0 ∧ ostPerDet a l₀ p 0 ≠ 0 := by
  obtain ⟨h00, h01, h10, h11, h3, hd⟩ := ost_mat_zero hb hl p hp
  have htr : ostPerTr a l₀ p 0 = ostPeriodMat a l₀ p 0 0 0 + ostPeriodMat a l₀ p 0 1 1 := by
    unfold ostPerTr
    rw [Matrix.trace_fin_two]
  have hdet2 : ostPerDet a l₀ p 0 = ostPeriodMat a l₀ p 0 0 0 * ostPeriodMat a l₀ p 0 1 1 -
      ostPeriodMat a l₀ p 0 0 1 * ostPeriodMat a l₀ p 0 1 0 := by
    unfold ostPerDet
    rw [Matrix.det_fin_two]
  have hdet : ostPerDet a l₀ p 0 = (-1) ^ p := hd
  have hpm : ((-1 : ℝ) ^ p = 1 ∧ 2 ≤ p) ∨ (-1 : ℝ) ^ p = -1 := by
    rcases neg_one_pow_eq_or ℝ p with h | h
    · left
      refine ⟨h, ?_⟩
      by_contra hlt
      have : p = 1 := by omega
      subst this
      norm_num at h
    · right; exact h
  refine ⟨by rw [htr]; linarith, ?_, ?_, ?_⟩
  · rcases hpm with ⟨h1, h2⟩ | h1
    · have := h3 h2
      rw [hdet, h1, htr]
      linarith
    · rw [hdet, h1, htr]
      linarith
  · unfold ostPerDisc
    rw [htr, hdet2]
    have hyz : 1 ≤ ostPeriodMat a l₀ p 0 0 1 * ostPeriodMat a l₀ p 0 1 0 := by nlinarith
    nlinarith [sq_nonneg (ostPeriodMat a l₀ p 0 0 0 - ostPeriodMat a l₀ p 0 1 1)]
  · rw [hdet]
    exact pow_ne_zero _ (by norm_num)

/-- The two roots of `x² − Tx + D` under `T > 0`, `D < T − 1`, `T² − 4D > 0`, `D ≠ 0`. -/
theorem ost_roots_facts {T D : ℝ} (hT : 0 < T) (hD : D < T - 1) (hΔ : 0 < T ^ 2 - 4 * D)
    (hD0 : D ≠ 0) :
    1 < (T + Real.sqrt (T ^ 2 - 4 * D)) / 2 ∧ (T - Real.sqrt (T ^ 2 - 4 * D)) / 2 < 1 ∧
      -((T + Real.sqrt (T ^ 2 - 4 * D)) / 2) < (T - Real.sqrt (T ^ 2 - 4 * D)) / 2 ∧
      (T - Real.sqrt (T ^ 2 - 4 * D)) / 2 < (T + Real.sqrt (T ^ 2 - 4 * D)) / 2 ∧
      (T - Real.sqrt (T ^ 2 - 4 * D)) / 2 ≠ 0 ∧
      (T + Real.sqrt (T ^ 2 - 4 * D)) / 2 + (T - Real.sqrt (T ^ 2 - 4 * D)) / 2 = T ∧
      (T + Real.sqrt (T ^ 2 - 4 * D)) / 2 * ((T - Real.sqrt (T ^ 2 - 4 * D)) / 2) = D := by
  set s := Real.sqrt (T ^ 2 - 4 * D) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs2 : s ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hΔ.le
  have hprod : (T + s) / 2 * ((T - s) / 2) = D := by nlinarith
  have hgt : 2 - T < s := by
    rcases le_or_gt (2 - T) 0 with h | h
    · linarith
    · nlinarith
  have hlt : T - 2 < s := by
    rcases le_or_gt (T - 2) 0 with h | h
    · linarith
    · nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by ring, hprod⟩
  intro h0
  rw [h0, mul_zero] at hprod
  exact hD0 hprod.symm

/-! ## Analyticity -/

theorem ost_perTr_analytic (a : ℕ → ℕ) (l₀ p : ℕ) (x : ℝ) :
    AnalyticAt ℝ (ostPerTr a l₀ p) x := by
  have : ostPerTr a l₀ p = fun t => ostPeriodMat a l₀ p t 0 0 + ostPeriodMat a l₀ p t 1 1 := by
    funext t; unfold ostPerTr; rw [Matrix.trace_fin_two]
  rw [this]
  exact (ost_mat_analytic a l₀ p 0 0 x).add (ost_mat_analytic a l₀ p 1 1 x)

theorem ost_perDet_analytic (a : ℕ → ℕ) (l₀ p : ℕ) (x : ℝ) :
    AnalyticAt ℝ (ostPerDet a l₀ p) x := by
  have : ostPerDet a l₀ p = fun t => ostPeriodMat a l₀ p t 0 0 * ostPeriodMat a l₀ p t 1 1 -
      ostPeriodMat a l₀ p t 0 1 * ostPeriodMat a l₀ p t 1 0 := by
    funext t; unfold ostPerDet; rw [Matrix.det_fin_two]
  rw [this]
  exact ((ost_mat_analytic a l₀ p 0 0 x).mul (ost_mat_analytic a l₀ p 1 1 x)).sub
    ((ost_mat_analytic a l₀ p 0 1 x).mul (ost_mat_analytic a l₀ p 1 0 x))

theorem ost_perDisc_analytic (a : ℕ → ℕ) (l₀ p : ℕ) (x : ℝ) :
    AnalyticAt ℝ (ostPerDisc a l₀ p) x := by
  have : ostPerDisc a l₀ p = fun t => ostPerTr a l₀ p t ^ 2 - 4 * ostPerDet a l₀ p t := rfl
  rw [this]
  exact ((ost_perTr_analytic a l₀ p x).pow 2).sub
    (analyticAt_const.mul (ost_perDet_analytic a l₀ p x))

theorem ost_sqrtDisc_analytic (a : ℕ → ℕ) (l₀ p : ℕ) {x : ℝ} (hx : 0 < ostPerDisc a l₀ p x) :
    AnalyticAt ℝ (fun t => Real.sqrt (ostPerDisc a l₀ p t)) x :=
  (ost_analytic_sqrt hx).comp (ost_perDisc_analytic a l₀ p x)

theorem ost_perron_analytic (a : ℕ → ℕ) (l₀ p : ℕ) {x : ℝ} (hx : 0 < ostPerDisc a l₀ p x) :
    AnalyticAt ℝ (ostPerron a l₀ p) x := by
  have : ostPerron a l₀ p = fun t => (ostPerTr a l₀ p t + Real.sqrt (ostPerDisc a l₀ p t)) / 2 :=
    rfl
  rw [this]
  exact ((ost_perTr_analytic a l₀ p x).add (ost_sqrtDisc_analytic a l₀ p hx)).div_const

theorem ost_perron2_analytic (a : ℕ → ℕ) (l₀ p : ℕ) {x : ℝ} (hx : 0 < ostPerDisc a l₀ p x) :
    AnalyticAt ℝ (ostPerron2 a l₀ p) x := by
  have : ostPerron2 a l₀ p = fun t => (ostPerTr a l₀ p t - Real.sqrt (ostPerDisc a l₀ p t)) / 2 :=
    rfl
  rw [this]
  exact ((ost_perTr_analytic a l₀ p x).sub (ost_sqrtDisc_analytic a l₀ p hx)).div_const

/-! ## `(log λ)'(0)` and `(log λ)''(0)` -/

theorem ost_perMu_eq (a : ℕ → ℕ) (l₀ p : ℕ) (hx : 0 < ostPerDisc a l₀ p 0)
    (hpos : 0 < ostPerron a l₀ p 0) :
    ostPerMu a l₀ p = deriv (ostPerron a l₀ p) 0 / ostPerron a l₀ p 0 := by
  unfold ostPerMu
  exact deriv.log (ost_perron_analytic a l₀ p hx).differentiableAt hpos.ne'

theorem ost_perSigma2_eq (a : ℕ → ℕ) (l₀ p : ℕ) (hx : 0 < ostPerDisc a l₀ p 0)
    (hpos : 0 < ostPerron a l₀ p 0) :
    ostPerSigma2 a l₀ p = deriv (deriv (ostPerron a l₀ p)) 0 / ostPerron a l₀ p 0 -
      (deriv (ostPerron a l₀ p) 0 / ostPerron a l₀ p 0) ^ 2 := by
  have hlam := ost_perron_analytic a l₀ p hx
  have hev : deriv (fun t => Real.log (ostPerron a l₀ p t)) =ᶠ[𝓝 0]
      fun t => deriv (ostPerron a l₀ p) t / ostPerron a l₀ p t := by
    filter_upwards [hlam.eventually_analyticAt,
      hlam.continuousAt.eventually (lt_mem_nhds hpos)] with y hy hy0
    exact deriv.log hy.differentiableAt hy0.ne'
  unfold ostPerSigma2
  rw [hev.deriv_eq, deriv_fun_div hlam.deriv.differentiableAt hlam.differentiableAt hpos.ne']
  field_simp

/-! ## The decomposition `A = λ^n c + λ₂^n d` -/

theorem ost_roots_sum_prod (a : ℕ → ℕ) (l₀ p : ℕ) {t : ℝ} (ht : 0 ≤ ostPerDisc a l₀ p t) :
    ostPerron a l₀ p t + ostPerron2 a l₀ p t = ostPerTr a l₀ p t ∧
      ostPerron a l₀ p t * ostPerron2 a l₀ p t = ostPerDet a l₀ p t := by
  have hs2 := Real.sq_sqrt ht
  rw [ostPerron_eq, ostPerron2]
  constructor
  · ring
  · have h1 : (ostPerTr a l₀ p t + Real.sqrt (ostPerDisc a l₀ p t)) / 2 *
        ((ostPerTr a l₀ p t - Real.sqrt (ostPerDisc a l₀ p t)) / 2) =
        (ostPerTr a l₀ p t ^ 2 - Real.sqrt (ostPerDisc a l₀ p t) ^ 2) / 4 := by ring
    rw [h1, hs2]
    unfold ostPerDisc
    ring

/-- `c_r(t) = (A_{k+p+r} − λ₂A_{k+r})/(λ − λ₂)`. -/
def ostCr (a : ℕ → ℕ) (k p r : ℕ) (t : ℝ) : ℝ :=
  (ostAr a (k + p + r) t - ostPerron2 a (k + 2) p t * ostAr a (k + r) t) /
    (ostPerron a (k + 2) p t - ostPerron2 a (k + 2) p t)

/-- `d_r(t) = (λA_{k+r} − A_{k+p+r})/(λ − λ₂)`. -/
def ostDr (a : ℕ → ℕ) (k p r : ℕ) (t : ℝ) : ℝ :=
  (ostPerron a (k + 2) p t * ostAr a (k + r) t - ostAr a (k + p + r) t) /
    (ostPerron a (k + 2) p t - ostPerron2 a (k + 2) p t)

theorem ost_decomp (hb : Bounded a A) {p N : ℕ} (hper : OstEventuallyPeriodic a p N) {k : ℕ}
    (hk : N ≤ k + 2) (r : ℕ) {t : ℝ} (ht : 0 < ostPerDisc a (k + 2) p t) (n : ℕ) :
    ostAr a (k + n * p + r) t = ostPerron a (k + 2) p t ^ n * ostCr a k p r t +
      ostPerron2 a (k + 2) p t ^ n * ostDr a k p r t := by
  set R := ostPeriodMat a (k + 2) r t
  set M := ostPeriodMat a (k + 2) p t
  set w := ostWv a k t
  set u : ℕ → ℝ := fun n => (R *ᵥ (M ^ n *ᵥ w)) 1 with hu
  have hun : ∀ n, ostAr a (k + n * p + r) t = u n := by
    intro n
    rw [hu]
    show ostAr a (k + n * p + r) t = (R *ᵥ (M ^ n *ᵥ w)) 1
    rw [← ostWv_periodic hb hper hk n r t]
    rfl
  have hrec : ∀ n, u (n + 2) = M.trace * u (n + 1) - M.det * u n :=
    fun n => ost_pow_rec M R w 1 n
  obtain ⟨hsum, hprod⟩ := ost_roots_sum_prod a (k + 2) p ht.le
  have hne : ostPerron a (k + 2) p t ≠ ostPerron2 a (k + 2) p t := by
    rw [ostPerron_eq, ostPerron2]
    have := Real.sqrt_pos.mpr ht
    intro h
    linarith
  have hcl := ost_rec_closed hsum hprod hne hrec n
  rw [hun, hcl]
  have h0 : u 0 = ostAr a (k + r) t := by rw [← hun 0]; simp
  have h1 : u 1 = ostAr a (k + p + r) t := by rw [← hun 1]; simp
  rw [h0, h1]
  rfl

end GelfondSarnak.LocalLaws
