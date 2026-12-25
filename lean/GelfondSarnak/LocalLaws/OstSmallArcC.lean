import GelfondSarnak.LocalLaws.OstSmallArcB

/-!
# (cllt:o-small), the word mgf and the restored digits

Paper, `cllt:o-llt`, proof, Paragraph "Completion of the local law": "Restore the dropped
digits in `e(tz)` while keeping the full resonance character unchanged [...]. Apply
Lemma `cllt:o-mgf` at `2πit`, with exponent error `O(L|t|³) = O_A(|t| log L) = o(1)`."

* `ost_mgf_gauss`: `E e(tz(U)) = e(M_Lt)exp(−2π²V_Lt²) + O(L|t|³)`;
* `ost_restore_V`, `ost_restore_U`: restoring the dropped digits costs `O(|t|w)`;
* `ost_distZ_shift`, `ost_distZ_ge`: `‖j + x‖_ℤ = |x|` for `|x| ≤ 1/2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_word_var_nonneg (a : ℕ → ℕ) (L : ℕ) : 0 ≤ ostWordVar a L := by
  unfold ostWordVar; positivity

/-- Lemma `cllt:o-mgf` at `2πit`. -/
theorem ost_mgf_gauss (hb : Bounded a A) :
    ∃ τ CF : ℝ, 0 < τ ∧ 0 ≤ CF ∧ ∀ L : ℕ, 2 ≤ L → ∀ t : ℝ, 2 * Real.pi * |t| < τ →
      CF * L * (2 * Real.pi * |t|) ^ 3 ≤ 1 →
        ‖(∑ v ∈ range (q a L), eR (t * (z a v : ℝ))) / (q a L : ℂ) -
            eR (ostWordMean a L * t) *
              (Real.exp (-(2 * Real.pi ^ 2 * ostWordVar a L * t ^ 2)) : ℂ)‖ ≤
          2 * (CF * L * (2 * Real.pi * |t|) ^ 3) := by
  obtain ⟨⟨τ, C, hτ, hF⟩, -, -⟩ := ostWordMoments_holds a A hb
  refine ⟨τ, |C|, hτ, abs_nonneg _, fun L hL t ht hsmall => ?_⟩
  obtain ⟨F, -, -, hexp, hbd⟩ := hF L hL
  set s : ℂ := ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I with hs
  have hsn : ‖s‖ = 2 * Real.pi * |t| := by
    rw [hs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hsb : s ∈ Metric.ball (0 : ℂ) τ := by rw [mem_ball_zero_iff, hsn]; exact ht
  have hmgf : ostWordMgf a L s = (∑ v ∈ range (q a L), eR (t * (z a v : ℝ))) / (q a L : ℂ) := by
    unfold ostWordMgf
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold eR; congr 1; rw [hs]; push_cast; ring
  set u := F s - ((ostWordMean a L : ℂ) * s + (ostWordVar a L : ℂ) * s ^ 2 / 2) with hu
  have hun : ‖u‖ ≤ |C| * L * (2 * Real.pi * |t|) ^ 3 := by
    have := hbd s hsb
    rw [hsn] at this
    refine this.trans ?_
    have h0 : (0 : ℝ) ≤ L * (2 * Real.pi * |t|) ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    linarith
  have hmain : Complex.exp ((ostWordMean a L : ℂ) * s + (ostWordVar a L : ℂ) * s ^ 2 / 2) =
      eR (ostWordMean a L * t) *
        (Real.exp (-(2 * Real.pi ^ 2 * ostWordVar a L * t ^ 2)) : ℂ) := by
    unfold eR
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [hs]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← hmgf, ← hexp s hsb, show F s = ((ostWordMean a L : ℂ) * s +
    (ostWordVar a L : ℂ) * s ^ 2 / 2) + u by rw [hu]; ring, Complex.exp_add, hmain]
  have hG : ‖eR (ostWordMean a L * t) *
      (Real.exp (-(2 * Real.pi ^ 2 * ostWordVar a L * t ^ 2)) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, ost_eR_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have := ost_word_var_nonneg a L
    have : 0 ≤ 2 * Real.pi ^ 2 * ostWordVar a L * t ^ 2 := by positivity
    linarith
  have heq : eR (ostWordMean a L * t) *
        (Real.exp (-(2 * Real.pi ^ 2 * ostWordVar a L * t ^ 2)) : ℂ) * Complex.exp u -
      eR (ostWordMean a L * t) * (Real.exp (-(2 * Real.pi ^ 2 * ostWordVar a L * t ^ 2)) : ℂ) =
      eR (ostWordMean a L * t) * (Real.exp (-(2 * Real.pi ^ 2 * ostWordVar a L * t ^ 2)) : ℂ) *
        (Complex.exp u - 1) := by ring
  rw [heq, norm_mul]
  have hu1 : ‖u‖ ≤ 1 := hun.trans hsmall
  have he := Complex.norm_exp_sub_one_le hu1
  calc _ ≤ 1 * (2 * ‖u‖) := mul_le_mul hG he (norm_nonneg _) zero_le_one
    _ ≤ 2 * (|C| * L * (2 * Real.pi * |t|) ^ 3) := by linarith

/-- Two means over the same finite set differ by at most a pointwise bound. -/
theorem ost_mean_close (S : Finset ℕ) (hS : 0 < S.card) (f g : ℕ → ℂ) {B : ℝ}
    (h : ∀ n ∈ S, ‖f n - g n‖ ≤ B) :
    ‖(∑ n ∈ S, f n) / (S.card : ℂ) - (∑ n ∈ S, g n) / (S.card : ℂ)‖ ≤ B := by
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ S, ‖f n - g n‖ ≤ ∑ _n ∈ S, B := Finset.sum_le_sum h
    _ = B * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Restoring the dropped digits of one input below `q_{L+h₀}`. -/
theorem ost_restore_pt (hb : Bounded a A) {L h₀ v : ℕ} (hwL : 2 * ostW L ≤ L)
    (hv : v < q a (L + h₀)) (t : ℝ) :
    ‖eR (t * (z a v : ℝ)) -
        eR (ostWordMean a L * t) * eR (t * ((∑ i ∈ ostI L, (digit a i v : ℝ)) - ostWordMean a L))‖ ≤
      2 * Real.pi * |t| * (A * (2 * ostW L + h₀)) := by
  have hd := ost_drop hb hv hwL (by omega : L ≤ L + h₀)
  rw [show ((L + h₀ : ℕ) : ℝ) - L = h₀ by push_cast; ring] at hd
  set R := (z a v : ℝ) - ∑ i ∈ ostI L, (digit a i v : ℝ)
  have hd' : 0 ≤ R ∧ R ≤ A * (2 * ostW L + h₀) := hd
  have hz : eR (t * (z a v : ℝ)) =
      eR (ostWordMean a L * t) * eR (t * ((∑ i ∈ ostI L, (digit a i v : ℝ)) - ostWordMean a L)) *
        eR (t * R) := by
    rw [← ost_eR_add, ← ost_eR_add]; congr 1; simp only [R]; ring
  rw [hz]
  have heq : eR (ostWordMean a L * t) *
        eR (t * ((∑ i ∈ ostI L, (digit a i v : ℝ)) - ostWordMean a L)) * eR (t * R) -
      eR (ostWordMean a L * t) * eR (t * ((∑ i ∈ ostI L, (digit a i v : ℝ)) - ostWordMean a L)) =
      eR (ostWordMean a L * t) * eR (t * ((∑ i ∈ ostI L, (digit a i v : ℝ)) - ostWordMean a L)) *
        (eR (t * R) - 1) := by ring
  rw [heq, norm_mul, norm_mul, ost_eR_norm, ost_eR_norm, one_mul, one_mul]
  refine (ost_norm_eR_sub_one _).trans ?_
  rw [abs_mul, abs_of_nonneg hd'.1]
  have : |t| * R ≤ |t| * (A * (2 * ostW L + h₀)) := mul_le_mul_of_nonneg_left hd'.2 (abs_nonneg _)
  nlinarith [Real.pi_pos]

/-- Restoring the dropped digits on the `V` side. -/
theorem ost_restore_V (hb : Bounded a A) {L h₀ : ℕ} (hwL : 2 * ostW L ≤ L) (P : Polynomial ℚ)
    (b : ℕ) (prime : Bool) (X : ℝ) (hN : 0 < (ostSample prime X).card)
    (hV : ∀ n ∈ ostSample prime X, (ostV P b n).toNat < q a (L + h₀)) (χ : ℕ → ℂ)
    (hχ : ∀ n, ‖χ n‖ ≤ 1) (t : ℝ) :
    ‖ostMeanC prime X (fun n => χ n * eR (t * (ostScore a (ostV P b n) : ℝ))) -
        eR (ostWordMean a L * t) * ostMeanC prime X (fun n => χ n * eR (t * ostYV a L P b n))‖ ≤
      2 * Real.pi * |t| * (A * (2 * ostW L + h₀)) := by
  unfold ostMeanC
  rw [mul_div_assoc', Finset.mul_sum]
  refine ost_mean_close _ hN _ _ fun n hn => ?_
  have h := ost_restore_pt hb hwL (hV n hn) t
  have heq : χ n * eR (t * (ostScore a (ostV P b n) : ℝ)) -
      eR (ostWordMean a L * t) * (χ n * eR (t * ostYV a L P b n)) =
      χ n * (eR (t * (z a (ostV P b n).toNat : ℝ)) - eR (ostWordMean a L * t) *
        eR (t * ((∑ i ∈ ostI L, (digit a i (ostV P b n).toNat : ℝ)) - ostWordMean a L))) := by
    unfold ostScore ostYV ostDigit; ring
  rw [heq, norm_mul]
  calc ‖χ n‖ * _ ≤ 1 * (2 * Real.pi * |t| * (A * (2 * ostW L + h₀))) :=
        mul_le_mul (hχ n) h (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Restoring the dropped digits on the `U` side. -/
theorem ost_restore_U (hb : Bounded a A) {L : ℕ} (hwL : 2 * ostW L ≤ L) (t : ℝ) :
    ‖(∑ v ∈ range (q a L), eR (t * (z a v : ℝ))) / (q a L : ℂ) -
        eR (ostWordMean a L * t) *
          ((∑ v ∈ range (q a L), eR (t * ostYU a L v)) / (q a L : ℂ))‖ ≤
      2 * Real.pi * |t| * (A * (2 * ostW L + 0)) := by
  have hQ : 0 < (range (q a L)).card := by rw [Finset.card_range]; exact cost_q_pos hb L
  have hc : ((range (q a L)).card : ℂ) = (q a L : ℂ) := by rw [Finset.card_range]
  rw [mul_div_assoc', Finset.mul_sum, ← hc]
  refine ost_mean_close _ hQ _ _ fun v hv => ?_
  have hv' : v < q a (L + 0) := by simpa using hv
  have h := ost_restore_pt hb hwL hv' t
  push_cast at h ⊢
  unfold ostYU
  exact h

theorem ost_distZ_shift (j : ℤ) (x : ℝ) : distZ ((j : ℝ) + x) = distZ x := by
  unfold distZ
  rw [add_comm, round_add_intCast]
  push_cast
  ring_nf

theorem ost_distZ_ge {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| ≤ distZ x := by
  unfold distZ
  rcases eq_or_ne (round x) 0 with h | h
  · rw [h]; simp
  · have h1 : (1 : ℝ) ≤ |((round x : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    have h2 : |((round x : ℤ) : ℝ)| ≤ |x - round x| + |x| := by
      have := abs_sub_abs_le_abs_sub ((round x : ℤ) : ℝ) x
      rw [abs_sub_comm] at this
      linarith [abs_sub_comm x ((round x : ℤ) : ℝ)]
    linarith

end GelfondSarnak.LocalLaws
