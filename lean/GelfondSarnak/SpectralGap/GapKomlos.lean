import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A Komlós lemma for forward convex combinations

Paper: e:overlap-lemma. The weak limits of the paper are replaced by almost everywhere limits
of forward convex combinations. For an `L¹`-bounded sequence of real functions, minimizing
`∫ √(1 + h²)` over the convex hulls of the tails gives a sequence that is Cauchy in measure,
because the integrand is uniformly convex on bounded sets; a fast subsequence converges almost
everywhere. A diagonal argument handles countably many linear coordinates at once.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set

/-- The uniformly convex integrand. -/
def gapPsi (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)

theorem gapPsi_nonneg (x : ℝ) : 0 ≤ gapPsi x := Real.sqrt_nonneg _

theorem gapPsi_le (x : ℝ) : gapPsi x ≤ 1 + |x| := by
  rw [gapPsi, Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg x, sq_abs x]

theorem gapPsi_sq (x : ℝ) : gapPsi x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)

theorem continuous_gapPsi : Continuous gapPsi :=
  (continuous_const.add (continuous_pow 2)).sqrt

/-- Midpoint defect of `gapPsi`. -/
def gapDefect (a b : ℝ) : ℝ := gapPsi a + gapPsi b - 2 * gapPsi ((a + b) / 2)

theorem gap_psi_mul_ge (a b : ℝ) : 1 + a * b ≤ gapPsi a * gapPsi b := by
  have h : (1 + a * b) ^ 2 ≤ (gapPsi a * gapPsi b) ^ 2 := by
    rw [mul_pow, gapPsi_sq, gapPsi_sq]; nlinarith [sq_nonneg (a - b)]
  exact abs_le_of_sq_le_sq' h (mul_nonneg (gapPsi_nonneg a) (gapPsi_nonneg b)) |>.2

theorem gapDefect_nonneg (a b : ℝ) : 0 ≤ gapDefect a b := by
  have hA := gapPsi_nonneg a; have hB := gapPsi_nonneg b
  have hC := gapPsi_nonneg ((a + b) / 2)
  have h1 := gap_psi_mul_ge a b
  have h2 : (2 * gapPsi ((a + b) / 2)) ^ 2 ≤ (gapPsi a + gapPsi b) ^ 2 := by
    rw [mul_pow, gapPsi_sq]; nlinarith [gapPsi_sq a, gapPsi_sq b]
  unfold gapDefect
  nlinarith [abs_le_of_sq_le_sq' h2 (by positivity)]

/-- Uniform convexity of `gapPsi` on bounded sets. -/
theorem gap_sq_le_defect (a b R : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    (a - b) ^ 2 ≤ 4 * (1 + R ^ 2) ^ 2 * gapDefect a b := by
  have hA := gapPsi_nonneg a; have hB := gapPsi_nonneg b
  set C := gapPsi ((a + b) / 2) with hCdef
  have hC : 0 ≤ C := gapPsi_nonneg _
  have hR : 0 ≤ R := le_trans (abs_nonneg _) ha
  have ha2 : a ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have hb2 : b ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
  have hab : a * b ≤ R ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hAle : gapPsi a ≤ Real.sqrt (1 + R ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hBle : gapPsi b ≤ Real.sqrt (1 + R ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hCle : C ≤ Real.sqrt (1 + R ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hs : Real.sqrt (1 + R ^ 2) ≤ 1 + R ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hs0 : 0 ≤ Real.sqrt (1 + R ^ 2) := Real.sqrt_nonneg _
  have hAB : gapPsi a * gapPsi b ≤ 1 + R ^ 2 := by
    calc gapPsi a * gapPsi b ≤ Real.sqrt (1 + R ^ 2) * Real.sqrt (1 + R ^ 2) :=
          mul_le_mul hAle hBle hB hs0
      _ = 1 + R ^ 2 := Real.mul_self_sqrt (by positivity)
  have h1 := gap_psi_mul_ge a b
  -- `(a-b)² = (AB-1-ab)(AB+1+ab)` and `2(AB-1-ab) = (A+B-2C)(A+B+2C)`
  have e1 : (a - b) ^ 2 = (gapPsi a * gapPsi b - 1 - a * b) * (gapPsi a * gapPsi b + 1 + a * b) := by
    have := gapPsi_sq a; have := gapPsi_sq b; nlinarith
  have e2 : 2 * (gapPsi a * gapPsi b - 1 - a * b) =
      gapDefect a b * (gapPsi a + gapPsi b + 2 * C) := by
    have := gapPsi_sq a; have := gapPsi_sq b; have := gapPsi_sq ((a + b) / 2)
    unfold gapDefect; rw [← hCdef] at *; nlinarith
  have hD := gapDefect_nonneg a b
  have hX : 0 ≤ gapPsi a * gapPsi b - 1 - a * b := by linarith
  have hY : gapPsi a * gapPsi b + 1 + a * b ≤ 2 * (1 + R ^ 2) := by linarith
  have hZ : gapPsi a + gapPsi b + 2 * C ≤ 4 * (1 + R ^ 2) := by linarith
  calc (a - b) ^ 2 ≤ (gapPsi a * gapPsi b - 1 - a * b) * (2 * (1 + R ^ 2)) := by
        rw [e1]; exact mul_le_mul_of_nonneg_left hY hX
    _ = gapDefect a b * (gapPsi a + gapPsi b + 2 * C) * (1 + R ^ 2) := by rw [← e2]; ring
    _ ≤ gapDefect a b * (4 * (1 + R ^ 2)) * (1 + R ^ 2) := by gcongr
    _ = 4 * (1 + R ^ 2) ^ 2 * gapDefect a b := by ring

/-- The pointwise estimate behind convergence in measure. -/
theorem gap_min_le (a b R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    min 1 |a - b| ≤ ε + |a| / R + |b| / R + 4 * (1 + R ^ 2) ^ 2 * gapDefect a b / ε := by
  have hD := gapDefect_nonneg a b
  have h0 : 0 ≤ 4 * (1 + R ^ 2) ^ 2 * gapDefect a b / ε := by positivity
  by_cases hab : |a| ≤ R ∧ |b| ≤ R
  · have hsq := gap_sq_le_defect a b R hab.1 hab.2
    have : |a - b| ≤ ε + (a - b) ^ 2 / ε := by
      by_cases h : |a - b| ≤ ε
      · have : 0 ≤ (a - b) ^ 2 / ε := by positivity
        linarith
      · push Not at h
        rw [le_div_iff₀ hε] at *
        have : |a - b| * ε ≤ (a - b) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (a - b)]
        have := (le_div_iff₀ hε).2 this
        have : 0 ≤ ε := hε.le
        linarith
    have h2 : (a - b) ^ 2 / ε ≤ 4 * (1 + R ^ 2) ^ 2 * gapDefect a b / ε :=
      div_le_div_of_nonneg_right hsq hε.le
    have h3 : 0 ≤ |a| / R := by positivity
    have h4 : 0 ≤ |b| / R := by positivity
    exact (min_le_right _ _).trans (by linarith)
  · rw [not_and_or] at hab
    have : 1 ≤ |a| / R + |b| / R := by
      rcases hab with h | h <;> push Not at h
      · have := (one_le_div hR).2 h.le; have : 0 ≤ |b| / R := by positivity
        linarith
      · have := (one_le_div hR).2 h.le; have : 0 ≤ |a| / R := by positivity
        linarith
    exact (min_le_left _ _).trans (by linarith)

/-- Convex combinations of the tails of a convergent real sequence converge to its limit. -/
theorem gap_tendsto_of_hull {a b : ℕ → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (hb : ∀ᶠ m in atTop, b m ∈ convexHull ℝ (a '' Ici m)) : Tendsto b atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  filter_upwards [hb, eventually_ge_atTop N] with m hm hmN
  have hsub : a '' Ici m ⊆ Metric.closedBall l (ε / 2) := by
    rintro _ ⟨k, hk, rfl⟩
    exact Metric.mem_closedBall.2 (hN k (le_trans hmN hk)).le
  have := convexHull_min hsub (convex_closedBall l (ε / 2)) hm
  exact lt_of_le_of_lt (Metric.mem_closedBall.1 this) (half_lt_self hε)

theorem gap_hull_antitone {V : Type*} [AddCommGroup V] [Module ℝ V] (F : ℕ → V) {m m' : ℕ}
    (h : m ≤ m') : convexHull ℝ (F '' Ici m') ⊆ convexHull ℝ (F '' Ici m) :=
  convexHull_mono (image_mono (Ici_subset_Ici.2 h))

theorem gap_hull_trans {V : Type*} [AddCommGroup V] [Module ℝ V] {F G H : ℕ → V}
    (hG : ∀ m, G m ∈ convexHull ℝ (F '' Ici m)) (hH : ∀ m, H m ∈ convexHull ℝ (G '' Ici m)) :
    ∀ m, H m ∈ convexHull ℝ (F '' Ici m) := by
  intro m
  refine convexHull_min ?_ (convex_convexHull ℝ _) (hH m)
  rintro _ ⟨k, hk, rfl⟩
  exact gap_hull_antitone F hk (hG k)

section Komlos

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The `L¹`-bounded vectors for one coordinate. -/
def gapBnd (μ : Measure Ω) (φ : V →ₗ[ℝ] (Ω → ℝ)) (C : ℝ) : Set V :=
  {v | Integrable (φ v) μ ∧ ∫ ω, |φ v ω| ∂μ ≤ C}

theorem gapBnd_convex (φ : V →ₗ[ℝ] (Ω → ℝ)) (C : ℝ) : Convex ℝ (gapBnd μ φ C) := by
  intro v hv w hw s t hs ht hst
  have hφ : φ (s • v + t • w) = s • φ v + t • φ w := by simp
  refine ⟨?_, ?_⟩
  · rw [hφ]; exact (hv.1.smul s).add (hw.1.smul t)
  · rw [hφ]
    calc ∫ ω, |(s • φ v + t • φ w) ω| ∂μ ≤ ∫ ω, (s * |φ v ω| + t * |φ w ω|) ∂μ := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hv.1.abs.const_mul s).add (hw.1.abs.const_mul t))
          refine Eventually.of_forall fun ω => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ = s * ∫ ω, |φ v ω| ∂μ + t * ∫ ω, |φ w ω| ∂μ := by
          rw [integral_add (hv.1.abs.const_mul s) (hw.1.abs.const_mul t), integral_const_mul,
            integral_const_mul]
      _ ≤ s * C + t * C := by gcongr; exacts [hv.2, hw.2]
      _ = C := by rw [← add_mul, hst, one_mul]

theorem gap_integrable_psi {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω => gapPsi (f ω)) μ := by
  refine Integrable.mono' ((integrable_const 1).add hf.abs)
    (continuous_gapPsi.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (gapPsi_nonneg _)]
  exact gapPsi_le _

/-- One coordinate: forward convex combinations converging almost everywhere. -/
theorem gap_komlos_one (φ : V →ₗ[ℝ] (Ω → ℝ)) (F : ℕ → V) (C : ℝ)
    (hF : ∀ n, F n ∈ gapBnd μ φ C) :
    ∃ G : ℕ → V, (∀ m, G m ∈ convexHull ℝ (F '' Ici m)) ∧
      ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun m => φ (G m) ω) atTop (𝓝 l) := by
  set hull : ℕ → Set V := fun m => convexHull ℝ (F '' Ici m) with hhull
  have hsub : ∀ m, hull m ⊆ gapBnd μ φ C := fun m =>
    convexHull_min (by rintro _ ⟨k, -, rfl⟩; exact hF k) (gapBnd_convex φ C)
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun _ => abs_nonneg _) (hF 0).2
  set Ψ : V → ℝ := fun v => ∫ ω, gapPsi (φ v ω) ∂μ with hΨ
  have hΨ0 : ∀ v, 0 ≤ Ψ v := fun v => integral_nonneg fun _ => gapPsi_nonneg _
  have hΨle : ∀ v ∈ gapBnd μ φ C, Ψ v ≤ 1 + C := by
    intro v hv
    calc Ψ v ≤ ∫ ω, (1 + |φ v ω|) ∂μ :=
          integral_mono (gap_integrable_psi hv.1) ((integrable_const 1).add hv.1.abs)
            fun ω => gapPsi_le _
      _ = 1 + ∫ ω, |φ v ω| ∂μ := by
          rw [integral_add (integrable_const 1) hv.1.abs]; simp
      _ ≤ 1 + C := by linarith [hv.2]
  set c : ℕ → ℝ := fun m => sInf (Ψ '' hull m) with hc
  have hne : ∀ m, (Ψ '' hull m).Nonempty := fun m =>
    ⟨Ψ (F m), F m, subset_convexHull ℝ _ ⟨m, (Set.mem_Ici.2 le_rfl), rfl⟩, rfl⟩
  have hbdd : ∀ m, BddBelow (Ψ '' hull m) := fun m => ⟨0, by rintro _ ⟨v, -, rfl⟩; exact hΨ0 v⟩
  have hcle : ∀ m, ∀ v ∈ hull m, c m ≤ Ψ v := fun m v hv => csInf_le (hbdd m) ⟨v, hv, rfl⟩
  have hcmono : Monotone c := by
    intro m m' h
    exact csInf_le_csInf (hbdd m) (hne m') (image_mono (gap_hull_antitone F h))
  have hcub : ∀ m, c m ≤ 1 + C := fun m =>
    (hcle m (F m) (subset_convexHull ℝ _ ⟨m, (Set.mem_Ici.2 le_rfl), rfl⟩)).trans
      (hΨle _ (hF m))
  obtain ⟨cL, hcL⟩ : ∃ cL, Tendsto c atTop (𝓝 cL) :=
    ⟨_, tendsto_atTop_ciSup hcmono ⟨1 + C, by rintro _ ⟨m, rfl⟩; exact hcub m⟩⟩
  have hcleL : ∀ m, c m ≤ cL := fun m => hcmono.ge_of_tendsto hcL m
  have hG0 : ∀ m, ∃ v ∈ hull m, Ψ v < c m + 1 / (m + 1) := by
    intro m
    obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne m)
      (lt_add_of_pos_right (c m) (by positivity : (0 : ℝ) < 1 / (m + 1)))
    exact ⟨v, hv, h⟩
  choose G0 hG0m hG0Ψ using hG0
  set f : ℕ → Ω → ℝ := fun m => φ (G0 m) with hf
  have hfint : ∀ m, Integrable (f m) μ := fun m => (hsub m (hG0m m)).1
  have hfC : ∀ m, ∫ ω, |f m ω| ∂μ ≤ C := fun m => (hsub m (hG0m m)).2
  -- the integrated midpoint defect is small
  set e : ℕ → ℝ := fun m => (cL - c m) + 2 / (m + 1) with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => cL - c m) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := cL)).sub hcL
    have h2 : Tendsto (fun m : ℕ => (2 : ℝ) / (m + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rw [mul_zero] at this
      exact this.congr fun m => by ring
    have := h1.add h2
    rw [add_zero] at this
    exact this
  have hdef : ∀ m m', m ≤ m' →
      ∫ ω, gapDefect (f m ω) (f m' ω) ∂μ ≤ e m := by
    intro m m' hmm'
    have hmid : (1 / 2 : ℝ) • G0 m + (1 / 2 : ℝ) • G0 m' ∈ hull m :=
      convex_convexHull ℝ _ (hG0m m) (gap_hull_antitone F hmm' (hG0m m')) (by norm_num)
        (by norm_num) (by norm_num)
    have hΨmid := hcle m _ hmid
    have hφmid : ∀ ω, φ ((1 / 2 : ℝ) • G0 m + (1 / 2 : ℝ) • G0 m') ω = (f m ω + f m' ω) / 2 := by
      intro ω; simp [hf]; ring
    have i1 := gap_integrable_psi (hfint m)
    have i2 := gap_integrable_psi (hfint m')
    have i3 : Integrable (fun ω => gapPsi ((f m ω + f m' ω) / 2)) μ :=
      gap_integrable_psi (((hfint m).add (hfint m')).div_const 2)
    have hcalc : ∫ ω, gapDefect (f m ω) (f m' ω) ∂μ =
        Ψ (G0 m) + Ψ (G0 m') - 2 * Ψ ((1 / 2 : ℝ) • G0 m + (1 / 2 : ℝ) • G0 m') := by
      simp only [gapDefect, hΨ, hφmid]
      have i12 : Integrable (fun ω => gapPsi (f m ω) + gapPsi (f m' ω)) μ := i1.add i2
      have i33 : Integrable (fun ω => 2 * gapPsi ((f m ω + f m' ω) / 2)) μ := i3.const_mul 2
      rw [integral_sub i12 i33, integral_add i1 i2, integral_const_mul]
    rw [hcalc]
    have := hG0Ψ m; have := hG0Ψ m'; have := hcmono hmm'; have := hcleL m'
    have : (1 : ℝ) / (m' + 1) ≤ 1 / (m + 1) := by
      apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right hmm' 1
    simp only [he]
    have : (2 : ℝ) / (m + 1) = 1 / (m + 1) + 1 / (m + 1) := by ring
    linarith
  -- Cauchy in the `min 1 |·|` integral
  have hcauchy : ∀ η > 0, ∃ N, ∀ m m', N ≤ m → m ≤ m' →
      ∫ ω, min 1 |f m ω - f m' ω| ∂μ ≤ η := by
    intro η hη
    set ε := η / 3
    have hε : 0 < ε := by positivity
    set R := 6 * (C + 1) / η
    have hR : 0 < R := by positivity
    set D := 4 * (1 + R ^ 2) ^ 2
    have hD : 0 < D := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 he0) (ε * ε / D) (by positivity)
    refine ⟨N, fun m m' hm hmm' => ?_⟩
    have hem : e m ≤ ε * ε / D := by
      have := hN m hm; rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans this.le
    have idef : Integrable (fun ω => gapDefect (f m ω) (f m' ω)) μ := by
      simp only [gapDefect]
      exact ((gap_integrable_psi (hfint m)).add (gap_integrable_psi (hfint m'))).sub
        ((gap_integrable_psi (((hfint m).add (hfint m')).div_const 2)).const_mul 2)
    have ibound : Integrable (fun ω => ε + |f m ω| / R + |f m' ω| / R +
        D * gapDefect (f m ω) (f m' ω) / ε) μ :=
      (((integrable_const ε).add ((hfint m).abs.div_const R)).add
        ((hfint m').abs.div_const R)).add ((idef.const_mul D).div_const ε)
    calc ∫ ω, min 1 |f m ω - f m' ω| ∂μ
        ≤ ∫ ω, (ε + |f m ω| / R + |f m' ω| / R + D * gapDefect (f m ω) (f m' ω) / ε) ∂μ := by
          apply integral_mono_of_nonneg
            (Eventually.of_forall fun _ => le_min zero_le_one (abs_nonneg _)) ibound
          exact Eventually.of_forall fun ω => gap_min_le _ _ R ε hR hε
      _ = ε + (∫ ω, |f m ω| ∂μ) / R + (∫ ω, |f m' ω| ∂μ) / R +
            D * (∫ ω, gapDefect (f m ω) (f m' ω) ∂μ) / ε := by
          rw [integral_add, integral_add, integral_add, integral_const, integral_div,
            integral_div, integral_div, integral_const_mul]
          · simp
          all_goals first
            | exact integrable_const _
            | exact (hfint _).abs.div_const R
            | exact (idef.const_mul D).div_const ε
            | exact (integrable_const ε).add ((hfint m).abs.div_const R)
            | exact ((integrable_const ε).add ((hfint m).abs.div_const R)).add
                ((hfint m').abs.div_const R)
      _ ≤ ε + C / R + C / R + D * e m / ε := by
          gcongr
          · exact hfC m
          · exact hfC m'
          · exact hdef m m' hmm'
      _ ≤ ε + ε + ε := by
          have h1 : C / R ≤ ε / 2 := by
            rw [div_le_iff₀ hR]; simp only [R, ε]; field_simp; nlinarith
          have h2 : D * e m / ε ≤ ε := by
            rw [div_le_iff₀ hε]
            calc D * e m ≤ D * (ε * ε / D) := by gcongr
              _ = ε * ε := by field_simp
          linarith
      _ = η := by simp only [ε]; ring
  -- fast subsequence
  choose N hN using fun k : ℕ => hcauchy ((1 / 4 : ℝ) ^ k) (by positivity)
  set mk : ℕ → ℕ := fun k => k + ∑ j ∈ Finset.range (k + 1), N j with hmk
  have hmk_mono : Monotone mk := by
    intro k k' h
    simp only [hmk]
    exact Nat.add_le_add h (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))
  have hmk_ge : ∀ k, N k ≤ mk k := fun k => by
    simp only [hmk]
    have := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ k)
    omega
  have hmk_k : ∀ k, k ≤ mk k := fun k => by simp only [hmk]; omega
  refine ⟨fun k => G0 (mk k), fun k => gap_hull_antitone F (hmk_k k) (hG0m _), ?_⟩
  set dk : ℕ → Ω → ℝ := fun k ω => min 1 |f (mk k) ω - f (mk (k + 1)) ω| with hdk
  have hdk_int : ∀ k, Integrable (dk k) μ := by
    intro k
    refine Integrable.mono' (integrable_const 1) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (continuous_const.min continuous_abs).comp_aestronglyMeasurable
        ((hfint _).sub (hfint _)).aestronglyMeasurable
    · simp only [hdk, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _
  have hdk_le : ∀ k, ∫ ω, dk k ω ∂μ ≤ (1 / 4 : ℝ) ^ k := fun k =>
    hN k _ _ (hmk_ge k) (hmk_mono (Nat.le_succ k))
  have hlin : ∫⁻ ω, ∑' k, ENNReal.ofReal (dk k ω) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hdk_int k).aemeasurable.ennreal_ofReal]
    refine ne_top_of_le_ne_top ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 4 : ℝ) < 1)).tsum_ofReal_ne_top) (ENNReal.tsum_le_tsum fun k => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hdk_int k)
      (Eventually.of_forall fun ω => le_min zero_le_one (abs_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hdk_le k)
  have hae := ae_lt_top' (AEMeasurable.ennreal_tsum fun k =>
    (hdk_int k).aemeasurable.ennreal_ofReal) hlin
  filter_upwards [hae] with ω hω
  have hsum : Summable fun k => dk k ω := by
    have := ENNReal.summable_toReal hω.ne
    refine this.congr fun k => ?_
    rw [ENNReal.toReal_ofReal (le_min zero_le_one (abs_nonneg _))]
  have hev : ∀ᶠ k in atTop, dk k ω = |f (mk k) ω - f (mk (k + 1)) ω| := by
    filter_upwards [hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with k hk
    simp only [hdk] at hk ⊢
    rcases min_choice 1 |f (mk k) ω - f (mk (k + 1)) ω| with h | h
    · rw [h] at hk; exact absurd hk (lt_irrefl 1)
    · exact h
  have hsum2 : Summable fun k => dist (f (mk k) ω) (f (mk k.succ) ω) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    rw [← summable_nat_add_iff K]
    refine (summable_nat_add_iff K |>.2 hsum).congr fun k => ?_
    rw [hK (k + K) (by omega), Real.dist_eq]
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum2)
  exact ⟨l, hl⟩

/-- Paper: e:overlap-lemma. The Komlós lemma for countably many linear coordinates. -/
theorem gap_komlos {κ : Type*} [Countable κ] (φ : κ → V →ₗ[ℝ] (Ω → ℝ)) (F : ℕ → V)
    (C : κ → ℝ) (hF : ∀ k n, F n ∈ gapBnd μ (φ k) (C k)) :
    ∃ G : ℕ → V, (∀ m, G m ∈ convexHull ℝ (F '' Ici m)) ∧
      ∀ k, ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun m => φ k (G m) ω) atTop (𝓝 l) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨F, fun m => subset_convexHull ℝ _ ⟨m, (Set.mem_Ici.2 le_rfl), rfl⟩, fun k => isEmptyElim k⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat κ
  let Good : (ℕ → V) → Prop := fun F' => ∀ m, F' m ∈ convexHull ℝ (F '' Ici m)
  have hgood : ∀ F', Good F' → ∀ k m, F' m ∈ gapBnd μ (φ k) (C k) := by
    intro F' hF' k m
    exact convexHull_min (by rintro _ ⟨j, -, rfl⟩; exact hF k j) (gapBnd_convex _ _) (hF' m)
  have hstep : ∀ (F' : {F' // Good F'}) (j : ℕ), ∃ G' : {F' // Good F'},
      (∀ m, G'.1 m ∈ convexHull ℝ (F'.1 '' Ici m)) ∧
        ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun m => φ (enum j) (G'.1 m) ω) atTop (𝓝 l) := by
    intro F' j
    obtain ⟨G', h1, h2⟩ := gap_komlos_one (φ (enum j)) F'.1 (C (enum j))
      (hgood F'.1 F'.2 (enum j))
    exact ⟨⟨G', gap_hull_trans F'.2 h1⟩, h1, h2⟩
  choose next hnext1 hnext2 using hstep
  let seq : ℕ → {F' // Good F'} := fun j =>
    Nat.rec ⟨F, fun m => subset_convexHull ℝ _ ⟨m, (Set.mem_Ici.2 le_rfl), rfl⟩⟩ (fun j s => next s j) j
  have hseq : ∀ j, seq (j + 1) = next (seq j) j := fun j => rfl
  have hchain : ∀ j k, ∀ m, (seq (j + k)).1 m ∈ convexHull ℝ ((seq j).1 '' Ici m) := by
    intro j k
    induction k with
    | zero => intro m; exact subset_convexHull ℝ _ ⟨m, (Set.mem_Ici.2 le_rfl), rfl⟩
    | succ k ih =>
        rw [← add_assoc, hseq]
        exact gap_hull_trans ih (hnext1 _ _)
  refine ⟨fun m => (seq (m + 1)).1 m, fun m => (seq (m + 1)).2 m, ?_⟩
  intro k
  obtain ⟨j, rfl⟩ := henum k
  filter_upwards [hnext2 (seq j) j] with ω ⟨l, hl⟩
  refine ⟨l, gap_tendsto_of_hull hl ?_⟩
  filter_upwards [eventually_ge_atTop j] with m hm
  have hm' : (seq (m + 1)).1 m ∈ convexHull ℝ ((seq (j + 1)).1 '' Ici m) := by
    have := hchain (j + 1) (m - j) m
    rwa [show j + 1 + (m - j) = m + 1 by omega] at this
  let ev : V →ₗ[ℝ] ℝ := (LinearMap.proj ω).comp (φ (enum j))
  have := LinearMap.image_convexHull ev ((seq (j + 1)).1 '' Ici m) ▸
    mem_image_of_mem ev hm'
  rw [image_image] at this
  rw [hseq] at this
  exact this

end Komlos

end GelfondSarnak.Spectral
