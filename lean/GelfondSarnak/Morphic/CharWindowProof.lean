import GelfondSarnak.Morphic.WindowHeightSplit
import GelfondSarnak.Morphic.ZeroFreqLipschitz
import GelfondSarnak.Morphic.FlatnessDivergent
import GelfondSarnak.Morphic.FlatnessReduction

/-!
# The second assertion of Lemma d:short-projected on the windows

Paper, proof of Lemma d:height-projection: "The second assertion of Lemma d:short-projected
says that the distance of the unprojected mean `L_{H,0}(bA)` to `𝓗₀` tends to zero", read on the
windows `I_j` of the proof of Theorem d:weight-spectrum: "For intervals of limiting relative
length `c > 0`, positivity bounds their probability by `c⁻¹` times a full initial-interval
limit", and with the twist restored, "If `τ = 0`, `Z` is invariant".

This file contains the steps by which `CharWindowSqrt.lean` deduces the bound on the windows from the
second assertion of d:short-projected in the common model: along a further
subsequence the model limit on the initial intervals `[1, N_j]` exists; the model bound gives
the same bound for the initial-interval means of the continuous test function
`|L_{H,0}(bA) − φ(x)|²` (with the clamped coordinate, equal almost everywhere); the window means
are at most `c⁻¹` times the initial-interval means; the twist `n^{it_j}` is constant up to
`|t_j|H/n` over `n < m ≤ n + H`, which is small for `n ≥ δN_j` since `t_j = o(N_j)`; the windows
below `δN_j` have relative mass at most `δ/c`. If `∑_p (1 − |a(p)|)/p = ∞`, the coordinate
vanishes on the model and `φ = 0`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Real
open scoped ComplexConjugate NNReal BoundedContinuousFunction

/-! ### The twist over a short interval -/

theorem cntTwist_empty (θ : ℝ) (m : ℕ) : cntTwist ∅ θ m = 1 := by
  simp [cntTwist]

theorem countTwist_empty (θ : ℝ) (ω : ModelPt) : countTwist ∅ θ ω = 1 := by
  simp [countTwist]

theorem sum_range_sub_shift (a : ℕ → ℂ) (n H : ℕ) :
    ∑ h ∈ Finset.range H, a (n + h) - ∑ h ∈ Finset.range H, a (n + h + 1) = a n - a (n + H) := by
  have h1 := Finset.sum_range_succ (fun h => a (n + h)) H
  have h2 := Finset.sum_range_succ' (fun h => a (n + h)) H
  simp only [add_zero] at h2
  have e : ∀ h, a (n + (h + 1)) = a (n + h + 1) := fun h => by rw [add_assoc]
  simp only [e] at h2
  linear_combination h2 - h1

theorem sum_Ioc_eq_sum_range_succ (g : ℕ → ℂ) (n H : ℕ) :
    ∑ m ∈ Finset.Ioc n (n + H), g m = ∑ h ∈ Finset.range H, g (n + h + 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
      rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The window term against the model term: the twist `n^{it}` is constant over `(n, n + H]` up to
`|t|H/n`, and the shift by one costs `2/H`. -/
theorem norm_shortSum_sub_le {f u : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hu : ∀ n, ‖u n‖ ≤ 1) (t : ℝ)
    {H : ℕ} (hH : 1 ≤ H) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, f (n + h) * u (n + h) -
        Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) * z‖ ≤
      ‖shortMean (fun m => aArr u t m * (f m * cntTwist ∅ 0 m)) H n - z‖ + 2 / H +
        |t| * H / n := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set w : ℕ → ℂ := fun m => Complex.exp (((-(t * Real.log m) : ℝ) : ℂ) * Complex.I) with hw
  set a : ℕ → ℂ := fun m => f m * u m with ha
  have hw1 : ∀ m, ‖w m‖ = 1 := fun m => Complex.norm_exp_ofReal_mul_I _
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := fun m => by
    rw [ha, norm_mul]
    calc ‖f m‖ * ‖u m‖ ≤ 1 * 1 := mul_le_mul (hf m) (hu m) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hew : w n * Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [hw, ← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  have hsm : shortMean (fun m => aArr u t m * (f m * cntTwist ∅ 0 m)) H n =
      (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (n + h + 1) * w (n + h + 1) := by
    rw [shortMean, sum_Ioc_eq_sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [cntTwist_empty, aArr, ha, hw]
    ring
  have hwdiff : ∀ h ∈ Finset.range H, ‖w n - w (n + h + 1)‖ ≤ |t| * H / n := by
    intro h hh
    have hh' := Finset.mem_range.mp hh
    rw [hw]
    refine (norm_exp_sub_exp_le _ _).trans ?_
    have hnh : (n : ℝ) ≤ ((n + h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + h + 1)
    have hlog := abs_log_sub_log_le_of_ge hn0 le_rfl hnh
    have e : -(t * Real.log n) - -(t * Real.log ((n + h + 1 : ℕ) : ℝ)) =
        t * (Real.log ((n + h + 1 : ℕ) : ℝ) - Real.log n) := by ring
    rw [e, abs_mul, abs_sub_comm]
    have hd : |(n : ℝ) - ((n + h + 1 : ℕ) : ℝ)| ≤ H := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      push_cast
      have : (h : ℝ) + 1 ≤ H := by exact_mod_cast (by omega : h + 1 ≤ H)
      linarith
    calc |t| * |Real.log n - Real.log ((n + h + 1 : ℕ) : ℝ)|
        ≤ |t| * (|(n : ℝ) - ((n + h + 1 : ℕ) : ℝ)| / n) := by gcongr
      _ ≤ |t| * (H / n) := by gcongr
      _ = |t| * H / n := by ring
  -- the decomposition
  have key : w n * ((H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, f (n + h) * u (n + h) -
        Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) * z) =
      (shortMean (fun m => aArr u t m * (f m * cntTwist ∅ 0 m)) H n - z) +
        ((H : ℂ)⁻¹ * (w n * (a n - a (n + H))) +
          (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (n + h + 1) * (w n - w (n + h + 1))) := by
    have hS2 : ∑ h ∈ Finset.range H, a (n + h + 1) * (w n - w (n + h + 1)) =
        (∑ h ∈ Finset.range H, a (n + h + 1)) * w n -
          ∑ h ∈ Finset.range H, a (n + h + 1) * w (n + h + 1) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [hsm, hS2, ← sum_range_sub_shift a n H]
    have e1 : ∑ h ∈ Finset.range H, f (n + h) * u (n + h) = ∑ h ∈ Finset.range H, a (n + h) := rfl
    rw [e1]
    linear_combination (-z) * hew
  have hnorm : ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, f (n + h) * u (n + h) -
      Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) * z‖ =
      ‖w n * ((H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, f (n + h) * u (n + h) -
        Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) * z)‖ := by
    rw [norm_mul, hw1, one_mul]
  rw [hnorm, key]
  refine (norm_add_le _ _).trans ?_
  have hE1 : ‖(H : ℂ)⁻¹ * (w n * (a n - a (n + H)))‖ ≤ 2 / H := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, hw1, one_mul]
    have : ‖a n - a (n + H)‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [ha1 n, ha1 (n + H)])
    calc (H : ℝ)⁻¹ * ‖a n - a (n + H)‖ ≤ (H : ℝ)⁻¹ * 2 := by gcongr
      _ = 2 / H := by ring
  have hE2 : ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (n + h + 1) * (w n - w (n + h + 1))‖ ≤
      |t| * H / n := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (H : ℝ)⁻¹ * ‖∑ h ∈ Finset.range H, a (n + h + 1) * (w n - w (n + h + 1))‖
        ≤ (H : ℝ)⁻¹ * ∑ _h ∈ Finset.range H, |t| * H / n := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
          rw [norm_mul]
          calc ‖a (n + h + 1)‖ * ‖w n - w (n + h + 1)‖ ≤ 1 * (|t| * H / n) :=
                mul_le_mul (ha1 _) (hwdiff h hh) (norm_nonneg _) zero_le_one
            _ = |t| * H / n := one_mul _
      _ = |t| * H / n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  calc ‖shortMean (fun m => aArr u t m * (f m * cntTwist ∅ 0 m)) H n - z‖ +
        ‖(H : ℂ)⁻¹ * (w n * (a n - a (n + H))) +
          (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (n + h + 1) * (w n - w (n + h + 1))‖
      ≤ ‖shortMean (fun m => aArr u t m * (f m * cntTwist ∅ 0 m)) H n - z‖ +
          (2 / H + |t| * H / n) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hE1 hE2)
    _ = _ := by ring

theorem norm_shortSum_le_one {f u : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hu : ∀ n, ‖u n‖ ≤ 1) {H : ℕ}
    (hH : 1 ≤ H) (n : ℕ) : ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, f (n + h) * u (n + h)‖ ≤ 1 := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (H : ℝ)⁻¹ * ‖∑ h ∈ Finset.range H, f (n + h) * u (n + h)‖
      ≤ (H : ℝ)⁻¹ * ∑ _h ∈ Finset.range H, (1 : ℝ) := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
        rw [norm_mul]
        calc ‖f (n + h)‖ * ‖u (n + h)‖ ≤ 1 * 1 :=
              mul_le_mul (hf _) (hu _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; field_simp

/-! ### From the model to the initial intervals -/

/-- A bound in the model limit on the initial intervals `[1, N_j]` gives the same bound, up to `η`,
for the initial-interval means of the continuous test function `|L_{H,0}(bA) − φ(x)|²`. -/
theorem empirical_le_of_model {N : ℕ → ℕ} {u : ℕ → ℂ} {t : ℕ → ℝ} (hu : ∀ n, ‖u n‖ ≤ 1)
    {ξ : Measure ModelPt} (hξ : IsPointLimit N (modelPoint N (fun _ => u) t) ξ)
    (hNe : ∀ᶠ j in atTop, 1 ≤ N j) (hS : MeasurePreserving modelShift ξ ξ)
    {M : ℕ} (hM : 1 ≤ M) {f : ℕ → ℂ} (hfb : ∀ n, ‖f n‖ ≤ 1)
    (hper : ∀ n, 1 ≤ n → f (n + M) = f n) {H : ℕ} (hH : 1 ≤ H) {φ : ℝ → ℂ} (hφc : Continuous φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) {β : ℝ}
    (hβ : ∫ ω, ‖zfAvg H M ∅ 0 f modelA ω - φ ω.1‖ ^ 2 ∂ξ ≤ β) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
      ‖shortMean (fun m => aArr u (t j) m * (f m * cntTwist ∅ 0 m)) H n -
        φ ((n : ℝ) / N j)‖ ^ 2 ≤ β + η := by
  have := hξ.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hFac : Continuous (zfAvg H M ∅ 0 f aCoord) :=
    continuous_shortAvg H 0
      (((continuous_resFun _ _).mul (continuous_countTwist_right ∅ 0)).mul continuous_aCoord)
  have hFab : ∀ ω, ‖zfAvg H M ∅ 0 f aCoord ω‖ ≤ 4 := fun ω => norm_shortAvg_sample_le 0 hH f ω
  set F : ModelPt → ℝ := fun ω => ‖zfAvg H M ∅ 0 f aCoord ω - φ ω.1‖ ^ 2 with hFdef
  have hFc : Continuous F := (hFac.sub (hφc.comp continuous_fst)).norm.pow 2
  have hFb : ∀ ω, ‖((F ω : ℝ) : ℂ)‖ ≤ (4 + B) ^ 2 := by
    intro ω
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hFab ω) (hB ω.1))) 2
  set G : ModelPt →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (Complex.continuous_ofReal.comp hFc) _ hFb
    with hG
  have hlim := hξ.2 G
  have hGint : ∫ x, G x ∂ξ = ((∫ ω, F ω ∂ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; rfl
  have hgood : ∀ᵐ ω ∂ξ, ω ∈ aGood :=
    hξ.ae_mem_of_eventually hNe isClosed_aGood
      (fun j n _ => modelPoint_mem_aGood _ (fun _ n => hu n) j n)
  have hall : ∀ᵐ ω ∂ξ, ∀ k : ℕ, modelShift^[k] ω ∈ aGood :=
    ae_all_iff.mpr fun k => (hS.iterate k).quasiMeasurePreserving.tendsto_ae.eventually hgood
  have heq : (fun ω => ‖zfAvg H M ∅ 0 f modelA ω - φ ω.1‖ ^ 2) =ᵐ[ξ] F := by
    filter_upwards [hall] with ω hω
    have hω' : ∀ k, modelA (modelShift^[k] ω) = aCoord (modelShift^[k] ω) := fun k =>
      modelA_eq_aCoord (hω k)
    simp only [hFdef, zfAvg, shortAvg, hω']
  have hFint : ∫ ω, F ω ∂ξ ≤ β := by rw [← integral_congr_ae heq]; exact hβ
  have hlimr : Tendsto (fun j => ((((Finset.Icc 1 (N j)).card : ℂ))⁻¹ *
      ∑ n ∈ Finset.Icc 1 (N j), G (modelPoint N (fun _ => u) t j n)).re) atTop
      (𝓝 (∫ ω, F ω ∂ξ)) := by
    have h := (Complex.continuous_re.tendsto _).comp hlim
    rw [hGint, Complex.ofReal_re] at h
    exact h
  filter_upwards [hlimr.eventually (gt_mem_nhds (show ∫ ω, F ω ∂ξ < β + η by linarith))]
    with j hj
  refine le_of_eq_of_le ?_ hj.le
  set r : ℕ → ℝ := fun n => ‖shortMean (fun m => aArr u (t j) m * (f m * cntTwist ∅ 0 m)) H n -
    φ ((n : ℝ) / N j)‖ ^ 2 with hr
  have hterm : ∀ n ∈ Finset.Icc 1 (N j), G (modelPoint N (fun _ => u) t j n) = ((r n : ℝ) : ℂ) := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hs := shortAvg_sample (P := ∅) (fun p hp => absurd hp (Finset.notMem_empty p)) 0 H N
      (u := fun _ => u) (fun _ n => hu n) t j hM hfb hper hn1
    show ((F (modelPoint N (fun _ => u) t j n) : ℝ) : ℂ) = _
    have e : zfAvg H M ∅ 0 f aCoord (modelPoint N (fun _ => u) t j n) =
        shortMean (fun m => aArr u (t j) m * (f m * cntTwist ∅ 0 m)) H n := hs
    rw [hFdef]
    dsimp only
    rw [e]
    rfl
  rw [Finset.sum_congr rfl hterm, Nat.card_Icc, Nat.add_sub_cancel]
  have e2 : ((N j : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), ((r n : ℝ) : ℂ) =
      ((((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), r n : ℝ) : ℂ) := by
    push_cast; ring
  rw [e2, Complex.ofReal_re]

end

end GelfondSarnak.Morphic
