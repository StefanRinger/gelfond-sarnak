import GelfondSarnak.Differencing.Weyl
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Qualitative Weyl sums on intervals (Paper, `a:weyl`, used in `ccost:aperiodic-phase`)

From the quantitative interval estimate `GelfondSarnak.interval_weyl` (Paper, `a:weyl`)
and the geometric bound in degree one we obtain: if `P` has degree at most `k ≥ 1` and its
`k`-th coefficient is irrational, then the normalized sum of `e(P(n))` over an interval of
length `L` tends to zero as `L → ∞`, uniformly in the position of the interval
(`caperW_mean_small`). We then record the consequence in the form used by the proof of
`ccost:aperiodic-phase`: sums over order-convex sets `S ⊆ [0, y]` are at most `ε y + C_ε`
(`CAperNegl`), and this property survives splitting into a fixed number of residue classes.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open Finset Polynomial
open scoped BigOperators

noncomputable section

/-- The circle norm of an irrational number is positive. -/
theorem caperW_circleNorm_pos {x : ℝ} (hx : Irrational x) : 0 < circleNorm x := by
  rcases (circleNorm_nonneg x).lt_or_eq with h | h
  · exact h
  · obtain ⟨z, hz⟩ := (circleNorm_eq_zero_iff x).mp h.symm
    exact absurd hz (hx.ne_int z)

/-- Degree one: the geometric bound. -/
theorem caperW_mean_small_one (P : ℝ[X]) (hP : P.natDegree ≤ 1) (hirr : Irrational (P.coeff 1))
    {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ A : ℤ,
      ‖intervalMean A L (fun y => e (P.eval (y : ℝ)))‖ ≤ ε := by
  set g := circleNorm (P.coeff 1) with hg
  have hg0 : 0 < g := caperW_circleNorm_pos hirr
  refine ⟨⌈1 / (2 * ε * g)⌉₊ + 1, by omega, fun L hL A => ?_⟩
  have hL0 : 0 < L := by omega
  have hfun : (fun y : ℤ => e (P.eval (y : ℝ))) =
      fun y : ℤ => e (P.coeff 1 * y + P.coeff 0) := by
    funext y
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hP]
    simp
  rw [hfun]
  refine (norm_intervalMean_linear_le hL0 A _ _ hg0).trans ?_
  have hLr : (1 / (2 * ε * g) : ℝ) ≤ L := by
    have h1 := Nat.le_ceil (1 / (2 * ε * g))
    have h2 : ((⌈1 / (2 * ε * g)⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    push_cast at h2
    linarith
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hLr
  nlinarith

/-- A finite infimum of positive circle norms `‖k! α m‖`, `1 ≤ m ≤ M`. -/
theorem caperW_gap_exists {α : ℝ} (hα : Irrational α) (k M : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ m : ℕ, 1 ≤ m → m ≤ M →
      g ≤ circleNorm ((k.factorial : ℝ) * α * m) := by
  have hpos : ∀ m : ℕ, 1 ≤ m → 0 < circleNorm ((k.factorial : ℝ) * α * m) := by
    intro m hm
    refine caperW_circleNorm_pos ?_
    have h1 : Irrational (α * (k.factorial : ℕ)) := hα.mul_natCast (Nat.factorial_ne_zero k)
    have h2 := h1.mul_natCast (show m ≠ 0 by omega)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · exact ⟨1, one_pos, fun m hm hmM => by omega⟩
  · have hne : (Finset.Icc 1 M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h0⟩⟩
    refine ⟨(Finset.Icc 1 M).inf' hne (fun m => circleNorm ((k.factorial : ℝ) * α * m)), ?_,
      fun m hm hmM => Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hm, hmM⟩)⟩
    rw [Finset.lt_inf'_iff]
    intro m hm
    exact hpos m (Finset.mem_Icc.mp hm).1

/-- Paper: a:weyl (qualitative form). If `natDegree P ≤ k`, `k ≥ 1` and the `k`-th
coefficient of `P` is irrational, then `|E_{y ∈ [A, A+L)} e(P(y))| ≤ ε` for all `L ≥ L₀(ε)`,
uniformly in `A`. -/
theorem caperW_mean_small (P : ℝ[X]) {k : ℕ} (hk : 1 ≤ k) (hP : P.natDegree ≤ k)
    (hirr : Irrational (P.coeff k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ A : ℤ,
      ‖intervalMean A L (fun y => e (P.eval (y : ℝ)))‖ ≤ ε := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    exact caperW_mean_small_one P hP hirr hε
  set δ : ℝ := ε ^ (2 ^ (k - 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set B : ℕ := ⌈3 * (k - 1 : ℕ) / δ⌉₊ + 1 with hB
  have hB0 : 0 < B := by omega
  have hBr : 3 * ((k - 1 : ℕ) : ℝ) / δ ≤ B := by
    have := Nat.le_ceil (3 * ((k - 1 : ℕ) : ℝ) / δ)
    rw [hB]; push_cast; linarith
  obtain ⟨g, hg0, hg⟩ := caperW_gap_exists hirr k (B ^ (k - 1))
  set c : ℝ := 6 * ((2 : ℝ) ^ (k - 1) - 1) * B with hc
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
    positivity
  set L₁ : ℝ := 3 * c / δ + 3 / (2 * g * δ) with hL₁
  refine ⟨⌈L₁⌉₊ + 1, by omega, fun L hL A => ?_⟩
  have hL0 : 0 < L := by omega
  have hLr : L₁ + 1 ≤ L := by
    have := Nat.le_ceil L₁
    have h2 : ((⌈L₁⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    push_cast at h2; linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL0
  have hsep : ∀ h : Fin (k - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      g ≤ circleNorm ((k.factorial : ℝ) * P.coeff k * ∏ i, (h i : ℝ)) := by
    intro h hh
    have e1 : (∏ i, (h i : ℝ)) = ((∏ i, h i : ℕ) : ℝ) := by push_cast; rfl
    rw [e1]
    refine hg _ ?_ ?_
    · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => by
        have := (hh i).1; omega)
    · calc ∏ i, h i ≤ B ^ (Finset.univ : Finset (Fin (k - 1))).card :=
            Finset.prod_le_pow_card _ _ _ fun i _ => (hh i).2
        _ = B ^ (k - 1) := by rw [Finset.card_univ, Fintype.card_fin]
  have hw := interval_weyl hk2 hB0 hL0 P hP A g hg0 hsep
  have t1 : ((k - 1 : ℕ) : ℝ) / B ≤ δ / 3 := by
    rw [div_le_iff₀ (by exact_mod_cast hB0)]
    rw [div_le_iff₀ hδ0] at hBr
    linarith
  have t2 : vdError (k - 1) B L ≤ δ / 3 := by
    rw [vdError, show (6 : ℝ) * (2 ^ (k - 1) - 1) * B = c by rw [hc]]
    rw [div_le_iff₀ hLpos]
    have : 3 * c / δ ≤ L := by
      have : 0 ≤ 3 / (2 * g * δ) := by positivity
      linarith
    rw [div_le_iff₀ hδ0] at this
    linarith
  have t3 : 1 / (2 * L * g) ≤ δ / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : 3 / (2 * g * δ) ≤ L := by
      have : 0 ≤ 3 * c / δ := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hpow : ‖intervalMean A L (fun y => e (P.eval (y : ℝ)))‖ ^ (2 ^ (k - 1)) ≤
      ε ^ (2 ^ (k - 1)) := by
    rw [← hδ]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by positivity)).mp hpow

/-! ### Negligible interval sums -/

/-- Uniformly negligible sums over intervals: for every `ε > 0` there is `C` such that every
order-convex finite set `S ⊆ [0, y]` (an integer interval) has `|∑_{m∈S} f(m)| ≤ ε y + C`. -/
def CAperNegl (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ S : Finset ℕ, (S : Set ℕ).OrdConnected → ∀ y : ℕ,
    (∀ m ∈ S, m ≤ y) → ‖∑ m ∈ S, f m‖ ≤ ε * y + C

/-- A nonempty order-convex finite set of naturals is an interval. -/
theorem caperW_eq_Icc {S : Finset ℕ} (hS : (S : Set ℕ).OrdConnected) (hne : S.Nonempty) :
    S = Finset.Icc (S.min' hne) (S.max' hne) := by
  ext m
  constructor
  · intro hm
    exact Finset.mem_Icc.mpr ⟨S.min'_le m hm, S.le_max' m hm⟩
  · intro hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    have := hS.out (S.min'_mem hne) (S.max'_mem hne) ⟨h1, h2⟩
    exact_mod_cast this

/-- From bounds on all intervals `[x, y]` to `CAperNegl`. -/
theorem caperW_negl_of_Icc {f : ℕ → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x y : ℕ, x ≤ y → ‖∑ m ∈ Finset.Icc x y, f m‖ ≤ ε * y + C) :
    CAperNegl f := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  have hC0 : 0 ≤ C := by
    have := hC 0 0 le_rfl
    exact le_trans (norm_nonneg _) (by simpa using this)
  refine ⟨C, fun S hS y hy => ?_⟩
  rcases Finset.eq_empty_or_nonempty S with he | hne
  · subst he; simp only [Finset.sum_empty, norm_zero]; positivity
  · rw [caperW_eq_Icc hS hne]
    refine (hC _ _ (S.min'_le _ (S.max'_mem hne))).trans ?_
    have : ((S.max' hne : ℕ) : ℝ) ≤ y := by exact_mod_cast hy _ (S.max'_mem hne)
    nlinarith

/-- Paper: a:weyl (qualitative interval form). If `natDegree P ≤ k`, `k ≥ 1` and the
`k`-th coefficient of `P` is irrational, then `m ↦ e(P(m))` has negligible interval sums. -/
theorem caperW_negl_poly (P : ℝ[X]) {k : ℕ} (hk : 1 ≤ k) (hP : P.natDegree ≤ k)
    (hirr : Irrational (P.coeff k)) : CAperNegl (fun m => e (P.eval (m : ℝ))) := by
  refine caperW_negl_of_Icc fun ε hε => ?_
  obtain ⟨L₀, hL₀1, hL₀⟩ := caperW_mean_small P hk hP hirr hε
  refine ⟨ε + L₀, fun x y hxy => ?_⟩
  have hsum : ∑ m ∈ Finset.Icc x y, e (P.eval (m : ℝ)) =
      intervalSum (x : ℤ) (y + 1 - x) (fun z => e (P.eval (z : ℝ))) := by
    rw [intervalSum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; rfl
  rw [hsum]
  set L := y + 1 - x with hL
  have hLr : (L : ℝ) ≤ y + 1 := by
    have : L ≤ y + 1 := by omega
    exact_mod_cast this
  rcases Nat.lt_or_ge L L₀ with hlt | hge
  · -- short intervals: the trivial bound
    have : ‖intervalSum (x : ℤ) L (fun z => e (P.eval (z : ℝ)))‖ ≤ L := by
      unfold intervalSum
      refine (norm_sum_le _ _).trans ?_
      simp
    have h2 : (L : ℝ) ≤ L₀ := by exact_mod_cast hlt.le
    have : 0 ≤ ε * y := by positivity
    linarith
  · have hm := hL₀ L hge x
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have : ‖intervalSum (x : ℤ) L (fun z => e (P.eval (z : ℝ)))‖ ≤ ε * L := by
      rw [intervalMean, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hL0] at hm
      linarith
    have h3 : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL₀1
    nlinarith

/-- Multiplying by a fixed constant preserves negligibility. -/
theorem caperW_negl_const_mul {f : ℕ → ℂ} (hf : CAperNegl f) (c : ℂ) :
    CAperNegl (fun m => c * f m) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hf (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨(‖c‖ + 1) * C, fun S hS y hy => ?_⟩
  rw [← Finset.mul_sum, norm_mul]
  have h1 := hC S hS y hy
  have hc1 : ‖c‖ ≤ ‖c‖ + 1 := by linarith
  calc ‖c‖ * ‖∑ m ∈ S, f m‖ ≤ (‖c‖ + 1) * ‖∑ m ∈ S, f m‖ :=
        mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    _ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1) * y + C) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε * y + (‖c‖ + 1) * C := by field_simp

/-- Negligibility is a property of the function only. -/
theorem caperW_negl_congr {f g : ℕ → ℂ} (hf : CAperNegl f) (h : ∀ m, f m = g m) :
    CAperNegl g := by
  have : f = g := funext h
  rwa [← this]

/-- Splitting into residue classes: if `k ↦ f(Dk + s)` is negligible for every `s < D`, then
`f` is negligible. -/
theorem caperW_negl_of_residues {f : ℕ → ℂ} {D : ℕ} (hD : 0 < D)
    (h : ∀ s < D, CAperNegl (fun k => f (D * k + s))) : CAperNegl f := by
  intro ε hε
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hC : ∀ s ∈ Finset.range D, ∃ C : ℝ, ∀ S : Finset ℕ, (S : Set ℕ).OrdConnected →
      ∀ y : ℕ, (∀ m ∈ S, m ≤ y) → ‖∑ m ∈ S, f (D * m + s)‖ ≤ ε / D * y + C :=
    fun s hs => h s (Finset.mem_range.mp hs) (ε / D) (by positivity)
  choose! Cs hCs using hC
  refine ⟨∑ s ∈ Finset.range D, Cs s, fun S hS y hy => ?_⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range D)
    (g := fun m => m % D) (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m hD)) f
  rw [← hfib]
  have hcls : ∀ s ∈ Finset.range D, ‖∑ m ∈ S.filter (fun m => m % D = s), f m‖ ≤
      ε / D * y + Cs s := by
    intro s hs
    have hsD := Finset.mem_range.mp hs
    set T := (Finset.range (y + 1)).filter (fun k => D * k + s ∈ S) with hT
    have himg : S.filter (fun m => m % D = s) = T.image (fun k => D * k + s) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_image, hT, Finset.mem_range]
      constructor
      · rintro ⟨hm, hms⟩
        refine ⟨m / D, ⟨?_, ?_⟩, ?_⟩
        · have := hy m hm
          have : m / D ≤ m := Nat.div_le_self m D
          omega
        · rw [← hms, Nat.div_add_mod]; exact hm
        · rw [← hms, Nat.div_add_mod]
      · rintro ⟨k, ⟨_, hk⟩, rfl⟩
        refine ⟨hk, ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsD]
    have hinj : Set.InjOn (fun k => D * k + s) (T : Set ℕ) := by
      intro a _ b _ hab
      simp only at hab
      have : D * a = D * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hD this
    rw [himg, Finset.sum_image hinj]
    refine hCs s hs T ?_ y ?_
    · refine ⟨fun a ha b hb k hk => ?_⟩
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, hT] at ha hb ⊢
      refine ⟨by have := hk.2; omega, ?_⟩
      have h1 : D * a + s ≤ D * k + s := by have := Nat.mul_le_mul_left D hk.1; omega
      have h2 : D * k + s ≤ D * b + s := by have := Nat.mul_le_mul_left D hk.2; omega
      exact_mod_cast hS.out ha.2 hb.2 ⟨h1, h2⟩
    · intro k hk
      have := (Finset.mem_filter.mp hk).1
      rw [Finset.mem_range] at this
      omega
  calc ‖∑ s ∈ Finset.range D, ∑ m ∈ S.filter (fun m => m % D = s), f m‖
      ≤ ∑ s ∈ Finset.range D, ‖∑ m ∈ S.filter (fun m => m % D = s), f m‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ Finset.range D, (ε / D * y + Cs s) := Finset.sum_le_sum hcls
    _ = ε * y + ∑ s ∈ Finset.range D, Cs s := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

end

end GelfondSarnak.PisotNumeration
