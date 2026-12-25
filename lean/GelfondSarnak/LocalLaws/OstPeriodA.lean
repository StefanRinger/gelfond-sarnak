import GelfondSarnak.LocalLaws.OstWordLog

/-!
# Period constants, part A (calculus and the transfer recursion)

Paper, `cllt:ostrowski-laws`, Paragraph "Period constants". Tools:

* `ost_deriv_pow_mul`, `ost_deriv2_pow_mul`: first and second derivatives of `f^n g` at a point
  where `f, g` are real analytic;
* `ostAr`: the real `A_L(t) = ∑_{v<q_L} exp(tz(v))`, its recursion
  `A_{h+2} = S_{a_{h+2}}A_{h+1} + e^{a_{h+2}t}A_h`, its derivatives at `0`;
* the transfer identity `(A_{k+m+1}, A_{k+m}) = M_{k+2,m}(t)(A_{k+1}, A_k)` and, on an eventually
  periodic tail, `M_{l₀,np+r} = M_{l₀,r} M(t)^n`;
* analyticity of the entries of the period product.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Matrix Filter Topology
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-! ## Derivatives of `f^n g` -/

theorem ost_deriv_pow_mul {f g : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (n : ℕ) :
    deriv (fun y => f y ^ n * g y) x =
      n * f x ^ (n - 1) * deriv f x * g x + f x ^ n * deriv g x :=
  ((hf.differentiableAt.hasDerivAt.fun_pow n).mul hg.differentiableAt.hasDerivAt).deriv

theorem ost_deriv2_pow_mul {f g : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) (n : ℕ) :
    deriv (deriv (fun y => f y ^ n * g y)) x =
      n * ((n - 1 : ℕ) : ℝ) * f x ^ (n - 2) * deriv f x ^ 2 * g x +
        n * f x ^ (n - 1) * deriv (deriv f) x * g x +
        2 * n * f x ^ (n - 1) * deriv f x * deriv g x + f x ^ n * deriv (deriv g) x := by
  have hev : deriv (fun y => f y ^ n * g y) =ᶠ[𝓝 x]
      fun y => n * f y ^ (n - 1) * deriv f y * g y + f y ^ n * deriv g y := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hfy hgy
    exact ost_deriv_pow_mul hfy hgy n
  rw [hev.deriv_eq]
  have h1 := hf.differentiableAt.hasDerivAt.fun_pow (n - 1)
  have h2 := ((h1.const_mul (n : ℝ)).mul hf.deriv.differentiableAt.hasDerivAt).mul
    hg.differentiableAt.hasDerivAt
  have h3 := (hf.differentiableAt.hasDerivAt.fun_pow n).mul hg.deriv.differentiableAt.hasDerivAt
  have h4 : HasDerivAt (fun y => n * f y ^ (n - 1) * deriv f y * g y + f y ^ n * deriv g y) _ x :=
    h2.add h3
  rw [h4.deriv, show n - 1 - 1 = n - 2 by omega]
  simp only [Pi.mul_apply]
  ring

/-! ## Analyticity -/

theorem ost_analytic_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (fun y => Real.exp (Real.log y * (1 / 2))) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp'
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

theorem ost_S_analytic (m : ℕ) (x : ℝ) : AnalyticAt ℝ (fun t => ostS m t) x := by
  unfold ostS
  exact Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_const.mul analyticAt_id).rexp'

theorem ost_step_analytic (a : ℕ → ℕ) (l : ℕ) (i j : Fin 2) (x : ℝ) :
    AnalyticAt ℝ (fun t => ostStep a l t i j) x := by
  fin_cases i <;> fin_cases j <;> simp only [ostStep, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  · exact ost_S_analytic _ _
  · exact (analyticAt_const.mul analyticAt_id).rexp'
  · exact analyticAt_const
  · exact analyticAt_const

theorem ost_mat_analytic (a : ℕ → ℕ) (l₀ : ℕ) :
    ∀ (m : ℕ) (i j : Fin 2) (x : ℝ), AnalyticAt ℝ (fun t => ostPeriodMat a l₀ m t i j) x
  | 0, i, j, x => by
    simp only [ostPeriodMat]
    exact analyticAt_const
  | m + 1, i, j, x => by
    simp only [ostPeriodMat, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ost_step_analytic a _ i 0 x).mul (ost_mat_analytic a l₀ m 0 j x)).add
      ((ost_step_analytic a _ i 1 x).mul (ost_mat_analytic a l₀ m 1 j x))

/-! ## The real word sums `A_L(t)` -/

/-- `A_L(t) = ∑_{v<q_L} exp(tz(v))` for real `t`. -/
def ostAr (a : ℕ → ℕ) (L : ℕ) (t : ℝ) : ℝ := ∑ v ∈ range (q a L), Real.exp (t * (z a v : ℝ))

theorem ostAr_at_zero (a : ℕ → ℕ) (L : ℕ) : ostAr a L 0 = q a L := by
  simp [ostAr]

theorem ostAr_analytic (a : ℕ → ℕ) (L : ℕ) (x : ℝ) : AnalyticAt ℝ (ostAr a L) x := by
  unfold ostAr
  exact Finset.analyticAt_fun_sum _ fun v _ => (analyticAt_id.mul analyticAt_const).rexp'

theorem ostAr_pos (hb : Bounded a A) (L : ℕ) (t : ℝ) : 0 < ostAr a L t := by
  unfold ostAr
  apply Finset.sum_pos (fun v _ => Real.exp_pos _)
  rw [Finset.nonempty_range_iff]
  have := cost_q_pos hb L
  omega

theorem ostAr_deriv (a : ℕ → ℕ) (L : ℕ) :
    deriv (ostAr a L) = fun t => ∑ v ∈ range (q a L), (z a v : ℝ) * Real.exp (t * (z a v : ℝ)) := by
  funext t
  unfold ostAr
  have h : ∀ v ∈ range (q a L), HasDerivAt (fun t => Real.exp (t * (z a v : ℝ)))
      ((z a v : ℝ) * Real.exp (t * (z a v : ℝ))) t := by
    intro v _
    have := (hasDerivAt_mul_const (x := t) (z a v : ℝ)).exp
    convert this using 1
    ring
  exact (HasDerivAt.fun_sum h).deriv

theorem ostAr_deriv_zero (hb : Bounded a A) (L : ℕ) :
    deriv (ostAr a L) 0 = q a L * ostWordMean a L := by
  rw [ostAr_deriv]
  simp only [zero_mul, Real.exp_zero, mul_one]
  have := cost_q_pos_real hb L
  unfold ostWordMean
  field_simp

theorem ostAr_deriv2_zero (hb : Bounded a A) (L : ℕ) :
    deriv (deriv (ostAr a L)) 0 =
      q a L * (ostWordVar a L + ostWordMean a L ^ 2) := by
  rw [ostAr_deriv]
  have h : ∀ v ∈ range (q a L), HasDerivAt (fun t => (z a v : ℝ) * Real.exp (t * (z a v : ℝ)))
      ((z a v : ℝ) ^ 2 * Real.exp (0 * (z a v : ℝ))) 0 := by
    intro v _
    have := ((hasDerivAt_mul_const (x := (0 : ℝ)) (z a v : ℝ)).exp).const_mul (z a v : ℝ)
    convert this using 1
    ring
  rw [(HasDerivAt.fun_sum h).deriv, ostWordVar_eq hb]
  simp only [zero_mul, Real.exp_zero, mul_one]
  have := cost_q_pos_real hb L
  field_simp
  ring

theorem ostAr_succ_succ (hb : Bounded a A) (h : ℕ) (t : ℝ) :
    ostAr a (h + 2) t = ostS (a (h + 2)) t * ostAr a (h + 1) t +
      Real.exp (a (h + 2) * t) * ostAr a h t := by
  have hs := ost_sum_step hb (h + 1) (fun n : ℕ => Real.exp (t * (n : ℝ)))
  beta_reduce at hs
  unfold ostAr ostS
  rw [hs, qPrev_succ, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Real.exp_add]; push_cast; congr 1; ring
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Real.exp_add]; push_cast; congr 1; ring

/-- `W_k(t) = (A_{k+1}(t), A_k(t))`. -/
def ostWv (a : ℕ → ℕ) (k : ℕ) (t : ℝ) : Fin 2 → ℝ := ![ostAr a (k + 1) t, ostAr a k t]

theorem ostWv_step (hb : Bounded a A) (k : ℕ) (t : ℝ) :
    ostStep a (k + 2) t *ᵥ ostWv a k t = ostWv a (k + 1) t := by
  funext i
  fin_cases i
  · simp only [ostStep, ostWv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [ostAr_succ_succ hb k t]
  · simp [ostStep, ostWv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem ostWv_transfer (hb : Bounded a A) (k : ℕ) (t : ℝ) :
    ∀ m : ℕ, ostPeriodMat a (k + 2) m t *ᵥ ostWv a k t = ostWv a (k + m) t
  | 0 => by simp [ostPeriodMat]
  | m + 1 => by
    rw [ostPeriodMat, ← Matrix.mulVec_mulVec, ostWv_transfer hb k t m,
      show k + 2 + m = (k + m) + 2 by ring, ostWv_step hb]
    rfl

theorem ostPeriodMat_add (a : ℕ → ℕ) (l₀ m : ℕ) (t : ℝ) :
    ∀ k : ℕ, ostPeriodMat a l₀ (m + k) t = ostPeriodMat a (l₀ + m) k t * ostPeriodMat a l₀ m t
  | 0 => by simp [ostPeriodMat]
  | k + 1 => by
    rw [show m + (k + 1) = (m + k) + 1 by ring, ostPeriodMat, ostPeriodMat_add a l₀ m t k,
      ostPeriodMat, ← mul_assoc, show l₀ + (m + k) = l₀ + m + k by ring]

theorem ost_periodic_shift {p N : ℕ} (hper : OstEventuallyPeriodic a p N) {l : ℕ} (hl : N ≤ l) :
    ∀ n : ℕ, a (l + n * p) = a l
  | 0 => by simp
  | n + 1 => by
    rw [show l + (n + 1) * p = (l + n * p) + p by ring, hper.2 _ (by omega),
      ost_periodic_shift hper hl n]

theorem ostPeriodMat_shift {p N : ℕ} (hper : OstEventuallyPeriodic a p N) {l₀ : ℕ}
    (hl : N ≤ l₀) (n : ℕ) (t : ℝ) :
    ∀ r : ℕ, ostPeriodMat a (l₀ + n * p) r t = ostPeriodMat a l₀ r t
  | 0 => rfl
  | r + 1 => by
    rw [ostPeriodMat, ostPeriodMat, ostPeriodMat_shift hper hl n t r]
    congr 1
    unfold ostStep
    rw [show l₀ + n * p + r = (l₀ + r) + n * p by ring,
      ost_periodic_shift hper (by omega : N ≤ l₀ + r) n]

theorem ostPeriodMat_pow {p N : ℕ} (hper : OstEventuallyPeriodic a p N) {l₀ : ℕ}
    (hl : N ≤ l₀) (t : ℝ) :
    ∀ n : ℕ, ostPeriodMat a l₀ (n * p) t = ostPeriodMat a l₀ p t ^ n
  | 0 => by simp [ostPeriodMat]
  | n + 1 => by
    rw [show (n + 1) * p = n * p + p by ring, ostPeriodMat_add, ostPeriodMat_shift hper hl,
      ostPeriodMat_pow hper hl t n, pow_succ']

/-- The transfer identity on the periodic tail:
`W_{k+np+r} = M_{l₀,r}(t) M(t)^n W_k`, `l₀ = k + 2`. -/
theorem ostWv_periodic (hb : Bounded a A) {p N : ℕ} (hper : OstEventuallyPeriodic a p N)
    {k : ℕ} (hk : N ≤ k + 2) (n r : ℕ) (t : ℝ) :
    ostWv a (k + n * p + r) t =
      ostPeriodMat a (k + 2) r t *ᵥ (ostPeriodMat a (k + 2) p t ^ n *ᵥ ostWv a k t) := by
  rw [show k + n * p + r = k + (n * p + r) by ring, ← ostWv_transfer hb k t (n * p + r),
    ostPeriodMat_add, ostPeriodMat_shift hper hk,
    ostPeriodMat_pow hper hk, Matrix.mulVec_mulVec]

/-! ## Cayley–Hamilton in dimension two and the scalar recursion -/

theorem ost_cayley_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem ost_pow_rec (M R : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) :
    (R *ᵥ (M ^ (n + 2) *ᵥ w)) i =
      M.trace * (R *ᵥ (M ^ (n + 1) *ᵥ w)) i - M.det * (R *ᵥ (M ^ n *ᵥ w)) i := by
  have h : M ^ (n + 2) = M.trace • M ^ (n + 1) - M.det • M ^ n := by
    rw [pow_add, pow_two, ost_cayley_two, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
      pow_succ]
  rw [h, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- The closed form of a second-order linear recursion with distinct characteristic roots. -/
theorem ost_rec_closed {u : ℕ → ℝ} {T D l₁ l₂ : ℝ} (hsum : l₁ + l₂ = T) (hprod : l₁ * l₂ = D)
    (hne : l₁ ≠ l₂) (hrec : ∀ n, u (n + 2) = T * u (n + 1) - D * u n) :
    ∀ n, u n = l₁ ^ n * ((u 1 - l₂ * u 0) / (l₁ - l₂)) +
      l₂ ^ n * ((l₁ * u 0 - u 1) / (l₁ - l₂)) := by
  have hd : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hne
  have key : ∀ n, u n = l₁ ^ n * ((u 1 - l₂ * u 0) / (l₁ - l₂)) +
      l₂ ^ n * ((l₁ * u 0 - u 1) / (l₁ - l₂)) ∧
      u (n + 1) = l₁ ^ (n + 1) * ((u 1 - l₂ * u 0) / (l₁ - l₂)) +
      l₂ ^ (n + 1) * ((l₁ * u 0 - u 1) / (l₁ - l₂)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · field_simp; ring
      · field_simp; ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec n, ih.1, ih.2, ← hsum, ← hprod]
      ring
  exact fun n => (key n).1

end GelfondSarnak.LocalLaws
