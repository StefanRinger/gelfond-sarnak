import GelfondSarnak.LocalLaws.RankPlltSeg

/-!
# The characteristic function of the model score (cllt:pmgf)

Paper, Section `cllt:pmarkov`, (cllt:pmgf): "Apply Lemma a:markov-moments to this cap graph,
with edge reward `j`, initial state `1`, and `n = h`. […] `E exp(z z(U)) = exp(hF(z))(1 + O(|z|))`,
`F(z) = μ_+z + ½σ_+²z² + O(|z|³)`." On the imaginary axis `z = 2πix` this gives, for the full
model score `z_h(U) = ∑_{i<h} e_i(U)` (`model_char`),
`|E e(x z_h(U)) − e(μ_+hx) exp(−2π²σ_+²hx²)| ≤ K|x|(1 + hx²)` for `|x| ≤ δ` and `h|x|³ ≤ η`.
(The decaying term `O(|z|ρ^h)` of (a:markov-mgf) is absorbed in `K|x|`.)
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration MeasureTheory

section Char

variable {β : ℝ} (hP : IsPisot β)

/-- The model score `z_h(U) = ∑_{i<h} e_i(U)` from the digit word. -/
def wordScore (l : List ℕ) : ℝ := (l.map fun d : ℕ => (d : ℝ)).sum

include hP in
/-- Paper, (cllt:pmgf) on the imaginary axis, for the model `U` uniform on `[0, β^h)`. -/
theorem model_char {μ σsq : ℝ} (hc : PlltCapConstants β μ σsq) :
    ∃ δ₁ η₁ K₁ : ℝ, 0 < δ₁ ∧ 0 < η₁ ∧ 0 ≤ K₁ ∧ ∀ (h : ℕ) (x : ℝ), |x| ≤ δ₁ →
      (h : ℝ) * |x| ^ 3 ≤ η₁ →
      IntegrableOn (fun y => e (x * wordScore (lowerDigits β y h))) (Set.Ico 0 (β ^ h)) ∧
      ‖((β ^ h)⁻¹ : ℂ) * (∫ y in Set.Ico 0 (β ^ h), e (x * wordScore (lowerDigits β y h))) -
          e (μ * h * x) * (Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℂ)‖ ≤
        K₁ * |x| * (1 + h * x ^ 2) := by
  classical
  obtain ⟨π, hh, hd⟩ := (pllt_capConstants_iff hP μ σsq).1 hc
  obtain ⟨⟨C, ρ, δ, K, -, hρ0, hρ1, hδ, hK, F, hF, hall⟩, -⟩ :=
    (markovMoments_of_nonempty _ _ (capGraph hP) (capGraph_primitive hP) (capReward hP)).2
      π hh μ σsq hd
  set ν : CapV hP → ℝ := fun i => if i = capOne hP then 1 else 0 with hν
  have hν0 : ∀ i, 0 ≤ ν i := fun i => by simp only [hν]; split_ifs <;> norm_num
  have hν1 : ∑ i, ν i = 1 := by simp [hν]
  obtain ⟨-, cν, hcν, hmgf⟩ := hall ν hν0 hν1
  have hpi : 0 < 2 * Real.pi := by positivity
  set η₁ : ℝ := 1 / (K * (2 * Real.pi) ^ 3 + 1) with hη₁
  refine ⟨δ / (2 * Real.pi), η₁, 2 * Real.pi * K * (1 + Real.exp 1) + 2 * K * (2 * Real.pi) ^ 3,
    div_pos hδ hpi, by positivity, by positivity, ?_⟩
  intro h x hx hhx
  obtain ⟨hI, hJ⟩ := model_cylinder hP h (fun l => e (x * wordScore l))
  refine ⟨hI, ?_⟩
  rw [hJ]
  set z : ℂ := ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I with hz
  have hzn : ‖z‖ = 2 * Real.pi * |x| := by
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hpi]
  have hzδ : ‖z‖ ≤ δ := by
    rw [hzn]
    have := mul_le_mul_of_nonneg_left hx hpi.le
    rwa [mul_div_cancel₀ _ hpi.ne'] at this
  -- the path sum as `e(μhx)` times the centred mgf
  have hpath : capPathSum hP h (capOne hP) (fun l => e (x * wordScore l)) =
      e (μ * h * x) * (capGraph hP).pathExpectC ν h
        (fun w => Complex.exp (z * (markovCentredSum (capReward hP) μ w : ℂ))) := by
    unfold capPathSum MarkovGraph.pathExpectC
    rw [Finset.sum_eq_single (capOne hP)]
    · simp only [hν, if_true, Complex.ofReal_one, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hs := capLabels_sum hP (List.ofFn w) μ
      rw [List.length_ofFn] at hs
      unfold wordScore
      rw [hs, mul_add, add_comm, e_add, e_eq_exp, e_eq_exp, e_eq_exp, hz]
      push_cast
      ring_nf
    · intro i _ hi
      simp [hν, hi]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hpath]
  set Pm := (capGraph hP).pathExpectC ν h
    (fun w => Complex.exp (z * (markovCentredSum (capReward hP) μ w : ℂ))) with hPm
  have hM : (Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℂ) =
      Complex.exp ((h : ℂ) * ((σsq : ℂ) * z ^ 2 / 2)) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [hz]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hM, ← mul_sub, norm_mul, norm_e, one_mul]
  set d : ℂ := (h : ℂ) * F z - (h : ℂ) * ((σsq : ℂ) * z ^ 2 / 2) with hd'
  have hdn : ‖d‖ ≤ h * K * ‖z‖ ^ 3 := by
    rw [hd', ← mul_sub, norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF z hzδ) (Nat.cast_nonneg _)
  have hz3 : (h : ℝ) * ‖z‖ ^ 3 = (2 * Real.pi) ^ 3 * ((h : ℝ) * |x| ^ 3) := by
    rw [hzn]; ring
  have hd1 : ‖d‖ ≤ 1 := by
    refine hdn.trans ?_
    have : (h : ℝ) * K * ‖z‖ ^ 3 = K * (2 * Real.pi) ^ 3 * ((h : ℝ) * |x| ^ 3) := by
      rw [mul_comm (h : ℝ) K, mul_assoc, hz3]; ring
    rw [this]
    have h1 : K * (2 * Real.pi) ^ 3 * ((h : ℝ) * |x| ^ 3) ≤ K * (2 * Real.pi) ^ 3 * η₁ :=
      mul_le_mul_of_nonneg_left hhx (by positivity)
    refine h1.trans ?_
    rw [hη₁, mul_one_div]
    rw [div_le_one (by positivity)]
    linarith
  set Mz := Complex.exp ((h : ℂ) * ((σsq : ℂ) * z ^ 2 / 2)) with hMz
  have hMn : ‖Mz‖ ≤ 1 := by
    rw [← hM, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.2
    have : 0 ≤ σsq := (pllt_sigma_pos hP hc).le
    have : 0 ≤ 2 * Real.pi ^ 2 * σsq * h * x ^ 2 := by positivity
    linarith
  have hexpF : Complex.exp ((h : ℂ) * F z) = Mz * Complex.exp d := by
    rw [hMz, ← Complex.exp_add, hd']; ring_nf
  have hexpd : ‖Complex.exp d‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm d).trans hd1)
  have hm := hmgf h z hzδ
  have hρh : ρ ^ h ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hc1 := hcν z hzδ
  have e1 : Pm - Mz = (Pm - cν z * Complex.exp ((h : ℂ) * F z)) +
      ((cν z - 1) * Complex.exp ((h : ℂ) * F z) + (Complex.exp ((h : ℂ) * F z) - Mz)) := by ring
  rw [e1]
  have t1 : ‖Pm - cν z * Complex.exp ((h : ℂ) * F z)‖ ≤ K * ‖z‖ := by
    refine hm.trans ?_
    have : 0 ≤ K * ‖z‖ := by positivity
    nlinarith
  have t2 : ‖(cν z - 1) * Complex.exp ((h : ℂ) * F z)‖ ≤ K * ‖z‖ * Real.exp 1 := by
    rw [norm_mul, hexpF, norm_mul]
    have : ‖Mz‖ * ‖Complex.exp d‖ ≤ Real.exp 1 := by
      calc ‖Mz‖ * ‖Complex.exp d‖ ≤ 1 * Real.exp 1 :=
            mul_le_mul hMn hexpd (norm_nonneg _) zero_le_one
        _ = Real.exp 1 := one_mul _
    exact mul_le_mul hc1 this (by positivity) (by positivity)
  have t3 : ‖Complex.exp ((h : ℂ) * F z) - Mz‖ ≤ 2 * (h * K * ‖z‖ ^ 3) := by
    rw [hexpF, show Mz * Complex.exp d - Mz = Mz * (Complex.exp d - 1) by ring, norm_mul]
    have := MarkovGraph.norm_exp_sub_one_le' hd1
    calc ‖Mz‖ * ‖Complex.exp d - 1‖ ≤ 1 * (2 * ‖d‖) :=
          mul_le_mul hMn this (norm_nonneg _) zero_le_one
      _ ≤ 2 * (h * K * ‖z‖ ^ 3) := by linarith
  have hfin : K * ‖z‖ + K * ‖z‖ * Real.exp 1 + 2 * (h * K * ‖z‖ ^ 3) =
      (2 * Real.pi * K * (1 + Real.exp 1)) * |x| + 2 * K * (2 * Real.pi) ^ 3 * (|x| * (h * x ^ 2)) := by
    rw [hzn]
    have : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ, sq_abs]; ring
    rw [mul_pow, this]
    ring
  calc ‖(Pm - cν z * Complex.exp ((h : ℂ) * F z)) +
        ((cν z - 1) * Complex.exp ((h : ℂ) * F z) + (Complex.exp ((h : ℂ) * F z) - Mz))‖
      ≤ ‖Pm - cν z * Complex.exp ((h : ℂ) * F z)‖ +
          (‖(cν z - 1) * Complex.exp ((h : ℂ) * F z)‖ + ‖Complex.exp ((h : ℂ) * F z) - Mz‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ K * ‖z‖ + (K * ‖z‖ * Real.exp 1 + 2 * (h * K * ‖z‖ ^ 3)) := by
        gcongr
    _ = (2 * Real.pi * K * (1 + Real.exp 1)) * |x| +
          2 * K * (2 * Real.pi) ^ 3 * (|x| * (h * x ^ 2)) := by rw [← hfin]; ring
    _ ≤ (2 * Real.pi * K * (1 + Real.exp 1) + 2 * K * (2 * Real.pi) ^ 3) * |x| *
          (1 + h * x ^ 2) := by
        have h1 : 0 ≤ |x| := abs_nonneg x
        have h2 : 0 ≤ (h : ℝ) * x ^ 2 := by positivity
        have h3 : 0 ≤ 2 * Real.pi * K * (1 + Real.exp 1) := by positivity
        have h4 : 0 ≤ 2 * K * (2 * Real.pi) ^ 3 := by positivity
        nlinarith [mul_nonneg h1 h2, mul_nonneg h3 (mul_nonneg h1 h2), mul_nonneg h4 h1]

end Char

end GelfondSarnak.LocalLaws
