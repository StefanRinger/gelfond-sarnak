import GelfondSarnak.Morphic.PisotSpectral
import GelfondSarnak.Morphic.PrimitiveUnique

/-!
# Theorem `d:pisot-pair`: the orbit-table argument

Paper, Appendix E, proof of Theorem `d:pisot-pair`, from "Assume first `p > q`" to "Let
`w → ∞`". The machine part of the proof (the common-upper-word estimate, Proposition
`d:pisot-integer-change` in the form (d:pisot-cross), (d:pisot-one), and the approximation of the
orbit table `V` by a piecewise trigonometric polynomial `Z` from Lemmas `c:frame-quotient`,
`c:marker-failure`, `c:quotient-lift`, `c:finite-tail`, `c:ray-tori`, `d:low-boundary`) is
`PisotOrbitTable`. The analytic part is proved here:

* (d:orbit-table-norm): `E|V|² ≈ E f Z̄` and `E|Z|² ≤ E|V|² + O(δ)` (`orbit_table_core`);
* the spectral bound `|E f Z̄| ≤ √(Dp) ‖F_pp‖₂ √(E|Z|²) + o(1)` on each interval
  (`pp_trig_bound` of `PisotSpectral.lean`), summed by Cauchy–Schwarz over the intervals;
* the quadratic inequality `a ≤ √(Dp)‖F_pp‖ √(a + O(δ)) + O(δ)` (`sqrt_le_of_le_mul_sqrt`);
* (d:pisot-cross) and Cauchy–Schwarz with `E|g|² ≤ Dq ‖G‖₂² + o(1)` (`empirical_sq_bound`).

Together: `PisotOrbitTable → PisotPairBound` (`pisotPairBound_of`), hence
`PisotOrbitTable → PisotPair` with the joining identity (`pisotPair_of`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Elementary inequalities -/

section Elementary

theorem sum_range_eq_sum_Ico_pieces {M : Type*} [AddCommMonoid M] (h : ℕ → M) (c : ℕ → ℕ)
    (hc : Monotone c) (h0 : c 0 = 0) (J : ℕ) :
    ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), h n =
      ∑ n ∈ Finset.range (c J), h n := by
  induction J with
  | zero => simp [h0]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hc (Nat.le_succ J))]

/-- The quadratic inequality of the proof of `d:pisot-pair`: `s ≤ α √(s + u) + v` forces
`√s ≤ α + √(u + v)`. -/
theorem sqrt_le_of_le_mul_sqrt {s α u v : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : s ≤ α * Real.sqrt (s + u) + v) :
    Real.sqrt s ≤ α + Real.sqrt (u + v) := by
  set t := Real.sqrt (s + u) with htdef
  set R := Real.sqrt (u + v) with hRdef
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = s + u := Real.sq_sqrt (by linarith)
  have hR2 : R ^ 2 = u + v := Real.sq_sqrt (by linarith)
  have hst : Real.sqrt s ≤ t := Real.sqrt_le_sqrt (by linarith)
  refine hst.trans ?_
  by_contra hlt
  push Not at hlt
  have h1 : (α + R) * R < t * (t - α) :=
    mul_lt_mul'' hlt (show R < t - α by linarith) (by positivity) hR0
  have hαR := mul_nonneg hα hR0
  nlinarith

/-- Cauchy–Schwarz for finite sums of `a conj b`. -/
theorem norm_sum_mul_conj_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * conj (b i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ i ∈ s, ‖a i * conj (b i)‖ = ‖a i‖ * ‖b i‖ := fun i _ => by
    rw [norm_mul, Complex.norm_conj]
  rw [Finset.sum_congr rfl e]
  exact Real.sum_mul_le_sqrt_mul_sqrt s _ _

/-- Removing the normalization `N⁻¹` from the interval bound of `pp_trig_bound`. -/
theorem norm_le_of_normalized {N : ℕ} (hN : 0 < N) {S : ℂ} {α a b ε₁ : ℝ}
    (h : ‖(N : ℂ)⁻¹ * S‖ ≤
      α * Real.sqrt ((N : ℝ)⁻¹ * a) * Real.sqrt ((N : ℝ)⁻¹ * b) + ε₁) :
    ‖S‖ ≤ α * Real.sqrt a * Real.sqrt b + N * ε₁ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNi : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN'.le
  rw [norm_mul, norm_inv, Complex.norm_natCast, Real.sqrt_mul hNi, Real.sqrt_mul hNi] at h
  have hs : Real.sqrt ((N : ℝ)⁻¹) * Real.sqrt ((N : ℝ)⁻¹) = (N : ℝ)⁻¹ := Real.mul_self_sqrt hNi
  have h2 : (N : ℝ)⁻¹ * ‖S‖ ≤ (N : ℝ)⁻¹ * (α * Real.sqrt a * Real.sqrt b + N * ε₁) := by
    calc (N : ℝ)⁻¹ * ‖S‖ ≤ _ := h
      _ = (Real.sqrt ((N : ℝ)⁻¹) * Real.sqrt ((N : ℝ)⁻¹)) * (α * Real.sqrt a * Real.sqrt b) +
            ε₁ := by ring
      _ = _ := by rw [hs, mul_add, ← mul_assoc ((N : ℝ)⁻¹) (N : ℝ), inv_mul_cancel₀ hN'.ne',
            one_mul]
  exact le_of_mul_le_mul_left h2 (inv_pos.mpr hN')

/-- The choice of the parameters at the end of the proof of `d:pisot-pair`. -/
theorem exists_param_pisot {α γ B ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧
      (α + Real.sqrt ((3 * B + 2) * t)) * Real.sqrt (γ + t) + t < α * Real.sqrt γ + ε := by
  have hφ : Continuous fun t : ℝ =>
      (α + Real.sqrt ((3 * B + 2) * t)) * Real.sqrt (γ + t) + t := by fun_prop
  have h0 : (fun t : ℝ => (α + Real.sqrt ((3 * B + 2) * t)) * Real.sqrt (γ + t) + t) 0 =
      α * Real.sqrt γ := by simp
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (α + Real.sqrt ((3 * B + 2) * t)) * Real.sqrt (γ + t) + t < α * Real.sqrt γ + ε :=
    Filter.Tendsto.eventually_lt_const
      (by simp only [mul_zero, Real.sqrt_zero, add_zero]; linarith) (hφ.tendsto 0)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨t, ht0, ht⟩

end Elementary

/-! ### The deterministic core: (d:orbit-table-norm) and the quadratic inequality -/

/-- Paper, proof of `d:pisot-pair`, (d:orbit-table-norm) and the following inequalities, for
one sample of length `N`: `f, g` the two sampled readouts, `V` the orbit table, `Z i` the
trigonometric polynomial on the `i`-th interval `[c_i, c_{i+1})`. From `|V|, |Z| ≤ B`,
`∑|V − Z| ≤ δN`, (d:pisot-cross), (d:pisot-one) and the spectral bound on each interval,
`|∑ f ḡ| ≤ N ((α + √((3B+1)δ + Jε₁)) √γ + δ)` when `∑|g|² ≤ Nγ`. -/
theorem orbit_table_core {N J : ℕ} (hN : 0 < N) (f g V : ℕ → ℂ) (Z : ℕ → ℕ → ℂ) (c : ℕ → ℕ)
    (hc : Monotone c) (hc0 : c 0 = 0) (hcJ : c J = N) {B α δ ε₁ γ : ℝ} (hB : 0 ≤ B)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hε₁ : 0 ≤ ε₁)
    (hV : ∀ n, ‖V n‖ ≤ B)
    (hZ : ∀ i < J, ∀ n ∈ Finset.Ico (c i) (c (i + 1)), ‖Z i n‖ ≤ B)
    (hVZ : ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), ‖V n - Z i n‖ ≤ δ * N)
    (hcross : ‖∑ n ∈ Finset.range N, (f n - V n) * conj (g n)‖ ≤ δ * N)
    (hone : ‖∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
        (f n - V n) * conj (Z i n)‖ ≤ δ * N)
    (hpp : ∀ i < J, ‖∑ n ∈ Finset.Ico (c i) (c (i + 1)), f n * conj (Z i n)‖ ≤
      α * Real.sqrt ((c (i + 1) - c i : ℕ) : ℝ) *
        Real.sqrt (∑ n ∈ Finset.Ico (c i) (c (i + 1)), ‖Z i n‖ ^ 2) + N * ε₁)
    (hg : ∑ n ∈ Finset.range N, ‖g n‖ ^ 2 ≤ N * γ) :
    ‖∑ n ∈ Finset.range N, f n * conj (g n)‖ ≤
      N * ((α + Real.sqrt ((3 * B + 1) * δ + J * ε₁)) * Real.sqrt γ + δ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpieces : ∀ h : ℕ → ℝ, ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), h n =
      ∑ n ∈ Finset.range N, h n := by
    intro h
    rw [← hcJ]
    exact sum_range_eq_sum_Ico_pieces h c hc hc0 J
  set SV := ∑ n ∈ Finset.range N, ‖V n‖ ^ 2 with hSV
  set SZ := ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), ‖Z i n‖ ^ 2 with hSZ
  set d := ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), ‖V n - Z i n‖ with hd
  have hSVp : SV = ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), ‖V n‖ ^ 2 :=
    (hpieces _).symm
  have hSV0 : 0 ≤ SV := Finset.sum_nonneg fun _ _ => by positivity
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- (A) `E|V|² ≤ |E V Z̄| + B E|V − Z|`
  have hA : SV ≤ ‖∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
      V n * conj (Z i n)‖ + B * d := by
    have hpt : ∀ i n, ‖V n‖ ^ 2 ≤ (V n * conj (Z i n)).re + B * ‖V n - Z i n‖ := by
      intro i n
      have e : V n * conj (V n) = V n * conj (Z i n) + V n * conj (V n - Z i n) := by
        rw [map_sub]; ring
      have e2 : (V n * conj (V n)).re = ‖V n‖ ^ 2 := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have e3 : (V n * conj (V n - Z i n)).re ≤ ‖V n‖ * ‖V n - Z i n‖ := by
        calc _ ≤ ‖V n * conj (V n - Z i n)‖ := Complex.re_le_norm _
          _ = _ := by rw [norm_mul, Complex.norm_conj]
      have e4 : ‖V n‖ * ‖V n - Z i n‖ ≤ B * ‖V n - Z i n‖ :=
        mul_le_mul_of_nonneg_right (hV n) (norm_nonneg _)
      rw [← e2, e, Complex.add_re]
      linarith
    calc SV = _ := hSVp
      _ ≤ ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
            ((V n * conj (Z i n)).re + B * ‖V n - Z i n‖) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun n _ => hpt i n
      _ = (∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
            V n * conj (Z i n)).re + B * d := by
          simp only [Finset.sum_add_distrib, Complex.re_sum, hd, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact Complex.re_le_norm _
  -- (B) (d:pisot-one): `E V Z̄ ≈ E f Z̄`
  have hB' : ‖∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), V n * conj (Z i n)‖ ≤
      ‖∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), f n * conj (Z i n)‖ +
        δ * N := by
    have e : ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), V n * conj (Z i n) =
        ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), f n * conj (Z i n) -
          ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
            (f n - V n) * conj (Z i n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [hone])
  -- interval lengths
  have hlen : ∑ i ∈ Finset.range J, ((c (i + 1) - c i : ℕ) : ℝ) = N := by
    have h1 := hpieces (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Nat.card_Ico, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    exact h1
  -- (C) the spectral bound summed over the intervals
  have hC : ‖∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)), f n * conj (Z i n)‖ ≤
      α * Real.sqrt N * Real.sqrt SZ + J * (N * ε₁) := by
    calc _ ≤ ∑ i ∈ Finset.range J,
            ‖∑ n ∈ Finset.Ico (c i) (c (i + 1)), f n * conj (Z i n)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range J, (α * (Real.sqrt ((c (i + 1) - c i : ℕ) : ℝ) *
            Real.sqrt (∑ n ∈ Finset.Ico (c i) (c (i + 1)), ‖Z i n‖ ^ 2)) + N * ε₁) :=
          Finset.sum_le_sum fun i hi =>
            (hpp i (Finset.mem_range.mp hi)).trans (le_of_eq (by ring))
      _ = α * ∑ i ∈ Finset.range J, Real.sqrt ((c (i + 1) - c i : ℕ) : ℝ) *
            Real.sqrt (∑ n ∈ Finset.Ico (c i) (c (i + 1)), ‖Z i n‖ ^ 2) + J * (N * ε₁) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ α * (Real.sqrt (∑ i ∈ Finset.range J, ((c (i + 1) - c i : ℕ) : ℝ)) *
            Real.sqrt SZ) + J * (N * ε₁) := by
          gcongr
          exact Real.sum_sqrt_mul_sqrt_le _ (fun i => Nat.cast_nonneg _)
            (fun i => Finset.sum_nonneg fun _ _ => by positivity)
      _ = α * Real.sqrt N * Real.sqrt SZ + J * (N * ε₁) := by rw [hlen]; ring
  -- (D) `E|Z|² ≤ E|V|² + 2B E|V − Z|`
  have hD : SZ ≤ SV + 2 * B * d := by
    calc SZ ≤ ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
          (‖V n‖ ^ 2 + 2 * B * ‖V n - Z i n‖) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun n hn => by
            have h1 : ‖Z i n‖ - ‖V n‖ ≤ ‖V n - Z i n‖ := by
              rw [norm_sub_rev]
              exact norm_sub_norm_le _ _
            have h2 := hZ i (Finset.mem_range.mp hi) n hn
            have h3 := hV n
            nlinarith [mul_nonneg (sub_nonneg.mpr h1)
              (add_nonneg (norm_nonneg (Z i n)) (norm_nonneg (V n))),
              mul_nonneg (norm_nonneg (V n - Z i n))
                (show 0 ≤ 2 * B - ‖Z i n‖ - ‖V n‖ by linarith)]
      _ = SV + 2 * B * d := by
          rw [hSVp]
          simp only [Finset.sum_add_distrib, hd, Finset.mul_sum]
  -- the quadratic inequality for `s = E|V|²`
  set s := SV / N with hsdef
  have hSVs : SV = N * s := by rw [hsdef]; field_simp
  have hs0 : 0 ≤ s := div_nonneg hSV0 hNr.le
  have hNN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  have hineq : s ≤ α * Real.sqrt (s + 2 * B * δ) + (J * ε₁ + (1 + B) * δ) := by
    have hsq : Real.sqrt SZ ≤ Real.sqrt (SV + 2 * B * (δ * N)) :=
      Real.sqrt_le_sqrt (hD.trans (by gcongr))
    have h1 : SV ≤ α * Real.sqrt N * Real.sqrt (SV + 2 * B * (δ * N)) + J * (N * ε₁) +
        δ * N + B * (δ * N) := by
      have h2 := hA.trans (add_le_add (hB'.trans (add_le_add_left hC _)) le_rfl)
      have h3 : α * Real.sqrt N * Real.sqrt SZ ≤
          α * Real.sqrt N * Real.sqrt (SV + 2 * B * (δ * N)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h4 : B * d ≤ B * (δ * N) := mul_le_mul_of_nonneg_left hVZ hB
      linarith
    rw [hSVs, show (N : ℝ) * s + 2 * B * (δ * N) = N * (s + 2 * B * δ) by ring,
      Real.sqrt_mul hNr.le] at h1
    have h3 : (N : ℝ) * s ≤ N * (α * Real.sqrt (s + 2 * B * δ) + (J * ε₁ + (1 + B) * δ)) := by
      calc (N : ℝ) * s ≤ _ := h1
        _ = α * (Real.sqrt N * Real.sqrt N) * Real.sqrt (s + 2 * B * δ) +
              N * (J * ε₁ + (1 + B) * δ) := by ring
        _ = _ := by rw [hNN]; ring
    exact le_of_mul_le_mul_left h3 hNr
  have hsq := sqrt_le_of_le_mul_sqrt hs0 hα (by positivity) (by positivity) hineq
  rw [show 2 * B * δ + (J * ε₁ + (1 + B) * δ) = (3 * B + 1) * δ + J * ε₁ by ring] at hsq
  -- (E) (d:pisot-cross) and Cauchy–Schwarz
  have hE : ‖∑ n ∈ Finset.range N, f n * conj (g n)‖ ≤
      Real.sqrt SV * Real.sqrt (N * γ) + δ * N := by
    have e : ∑ n ∈ Finset.range N, f n * conj (g n) =
        ∑ n ∈ Finset.range N, V n * conj (g n) +
          ∑ n ∈ Finset.range N, (f n - V n) * conj (g n) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ hcross)
    refine (norm_sum_mul_conj_le _ V g).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)
  rw [hSVs, Real.sqrt_mul hNr.le, Real.sqrt_mul hNr.le] at hE
  have hγs : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  calc _ ≤ _ := hE
    _ = N * (Real.sqrt s * Real.sqrt γ + δ) := by
        rw [show Real.sqrt N * Real.sqrt s * (Real.sqrt N * Real.sqrt γ) =
          (Real.sqrt N * Real.sqrt N) * (Real.sqrt s * Real.sqrt γ) by ring, hNN]
        ring
    _ ≤ N * ((α + Real.sqrt ((3 * B + 1) * δ + J * ε₁)) * Real.sqrt γ + δ) := by
        gcongr

/-! ### The machine statement and the bound -/

/-- Statement, proved as `pisotOrbitTable_of_word` in `Morphic/PisotWordTable.lean` (Appendix
G, proof of Theorem `d:pisot-pair`, its machine part). Let `M` be primitive with nonintegral
Pisot Perron root `β` and `M^{i₀} f_β(M) u = 0`. There is a prime threshold `p₀`, independent
of `D`, such that for primes `p₀ < q < p`, continuous `F, G` and `δ > 0` there are a finite
frequency list `θ_1, …, θ_m`, a coefficient bound `C` and a number `J` of intervals such that
for large `N` and all `x, y` there are an orbit table `V` with `|V| ≤ ‖F‖_∞` and a cut
`0 = c_0 ≤ … ≤ c_J = N` with trigonometric polynomials `Z_i(n) = ∑_k A_{i,k} e(θ_k n)`,
`|A_{i,k}| ≤ C`, `|Z_i| ≤ ‖F‖_∞` on `[c_i, c_{i+1})`, with, for `f(n) = F(T^{Dpn}x)`,
`g(n) = G(T^{Dqn}y)`: `∑_n |V − Z| ≤ δN` (the approximation `Z` from Lemmas
`c:frame-quotient`, `c:marker-failure`, `c:quotient-lift`, `c:finite-tail`, `c:ray-tori`,
`d:low-boundary`), `|∑_{n<N} (f − V) ḡ| ≤ δN` ((d:pisot-cross)) and `|∑_n (f − V) Z̄| ≤ δN`
((d:pisot-one) on the frequency list and intervals), with the common-upper-word estimate and
the uniform cylinder approximation absorbed. This is the input from Appendix C (Theorem
`c:trace-address` in the Pisot case, Proposition `d:pisot-integer-change`); the spectral part
is proved. -/
def PisotOrbitTable : Prop :=
  ∀ (P : MorphicPresentation), P.Nonerasing → P.Primitive → ∀ β : ℝ, IsPisot β →
    (∀ n : ℤ, (n : ℝ) ≠ β) → P.PerronRoot β → ∀ i0 : ℕ, P.LengthRelation (minpoly ℤ β) i0 →
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p₀ < q → q < p →
    ∀ (F G : C(P.OrbitClosure, ℂ)) (δ : ℝ), 0 < δ →
    ∃ (m : ℕ) (θ : Fin m → ℝ) (C : ℝ) (J : ℕ), ∀ᶠ N : ℕ in atTop, ∀ x y : P.OrbitClosure,
      ∃ (V : ℕ → ℂ) (c : ℕ → ℕ) (A : ℕ → Fin m → ℂ),
        Monotone c ∧ c 0 = 0 ∧ c J = N ∧ (∀ i k, ‖A i k‖ ≤ C) ∧
        (∀ n, ‖V n‖ ≤ ‖F‖) ∧
        (∀ i < J, ∀ n ∈ Finset.Ico (c i) (c (i + 1)), ‖torusPoly (A i) (rotPt θ n)‖ ≤ ‖F‖) ∧
        ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
            ‖V n - torusPoly (A i) (rotPt θ n)‖ ≤ δ * N ∧
        ‖∑ n ∈ Finset.range N, (F (P.orbitShift^[D * p * n] x) - V n) *
            conj (G (P.orbitShift^[D * q * n] y))‖ ≤ δ * N ∧
        ‖∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
            (F (P.orbitShift^[D * p * n] x) - V n) * conj (torusPoly (A i) (rotPt θ n))‖ ≤ δ * N

/-- Paper, Appendix E, proof of Theorem `d:pisot-pair` up to the joining identity: the one-sided
bound (d:pisot-pair-bound) for `p > q` from the machine part `PisotOrbitTable` and the proved
spectral argument ((d:orbit-table-norm), `pp_trig_bound`, `empirical_sq_bound`, unique
ergodicity of primitive systems). -/
theorem pisotPairBound_of (hM : PisotOrbitTable) : PisotPairBound := by
  intro P hne hprim β hβ hnint hPR i0 hrel ν _ hν
  obtain ⟨p₀, hp₀⟩ := hM P hne hprim β hβ hnint hPR i0 hrel
  refine ⟨p₀, fun D hD p q hp hq hp₀q hqp F G ε hε => ?_⟩
  set T := P.orbitShift with hTdef
  have hT : Continuous T := P.continuous_orbitShift
  have hUE : ∀ μ : Measure P.OrbitClosure, IsProbabilityMeasure μ → μ.map T = μ → μ = ν :=
    fun μ hμ hmap => P.eq_of_invariant_of_primitive hne hprim μ ν ⟨hT.measurable, hmap⟩ hν
  have ha : 1 ≤ D * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hp.ne_zero)
  have ha' : 1 ≤ D * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hq.ne_zero)
  set Gb : P.OrbitClosure →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact G with hGb
  set w := ContinuousMap.toLp (E := ℂ) 2 ν ℂ G with hw
  have hGw : (w : P.OrbitClosure → ℂ) =ᵐ[ν] Gb := ContinuousMap.coeFn_toLp (E := ℂ) ν G
  set Fpp := ppProjection (koopman hν) (ContinuousMap.toLp 2 ν ℂ F) with hFpp
  set α : ℝ := Real.sqrt ((D * p : ℕ) : ℝ) * ‖Fpp‖ with hαdef
  set γ : ℝ := ((D * q : ℕ) : ℝ) * ‖w‖ ^ 2 with hγdef
  set B : ℝ := ‖F‖ with hBdef
  have hα : 0 ≤ α := by positivity
  have hγ : 0 ≤ γ := by positivity
  have hB : 0 ≤ B := norm_nonneg _
  obtain ⟨t, ht0, ht⟩ := exists_param_pisot (α := α) (γ := γ) (B := B) hε
  obtain ⟨m, θ, C, J, hev⟩ := hp₀ D hD p q hp hq hp₀q hqp F G t ht0
  set ε₁ : ℝ := t / (J + 1) with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hJε : (J : ℝ) * ε₁ ≤ t := by
    rw [hε₁def, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hPP := pp_trig_bound hν hUE ha θ F C ε₁ hε₁
  have hES := empirical_sq_bound hT hUE ha' Gb w hGw t ht0
  filter_upwards [hev, hPP, hES, eventually_ge_atTop 1] with N hN hNP hNE hN1 x y
  obtain ⟨V, c, A, hc, hc0, hcJ, hA, hV, hZ, hVZ, hcross, hone⟩ := hN x y
  have hN0 : 0 < N := hN1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hpp : ∀ i < J, ‖∑ n ∈ Finset.Ico (c i) (c (i + 1)),
      F (T^[D * p * n] x) * conj (torusPoly (A i) (rotPt θ n))‖ ≤
      α * Real.sqrt ((c (i + 1) - c i : ℕ) : ℝ) *
        Real.sqrt (∑ n ∈ Finset.Ico (c i) (c (i + 1)), ‖torusPoly (A i) (rotPt θ n)‖ ^ 2) +
          N * ε₁ := by
    intro i hi
    have hr : c (i + 1) ≤ N := hcJ ▸ hc (show i + 1 ≤ J by omega)
    exact norm_le_of_normalized hN0
      (hNP x (c i) (c (i + 1)) (hc (Nat.le_succ i)) hr (A i) (hA i))
  have hg : ∑ n ∈ Finset.range N, ‖G (T^[D * q * n] y)‖ ^ 2 ≤ N * (γ + t) := hNE y
  have core := orbit_table_core hN0 (fun n => F (T^[D * p * n] x))
    (fun n => G (T^[D * q * n] y)) V (fun i n => torusPoly (A i) (rotPt θ n)) c hc hc0 hcJ hB hα
    ht0.le hε₁.le hV hZ hVZ hcross hone hpp hg
  -- the constants
  have hαγ : α * Real.sqrt γ = D * Real.sqrt (p * q) * ‖Fpp‖ * ‖w‖ := by
    rw [hαdef, hγdef, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have e : Real.sqrt ((D * p : ℕ) : ℝ) * Real.sqrt ((D * q : ℕ) : ℝ) =
        D * Real.sqrt (p * q) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      push_cast
      rw [show (D : ℝ) * p * (D * q) = D ^ 2 * (p * q) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
    calc _ = (Real.sqrt ((D * p : ℕ) : ℝ) * Real.sqrt ((D * q : ℕ) : ℝ)) * ‖Fpp‖ * ‖w‖ := by
          ring
      _ = _ := by rw [e]
  have hmono : (α + Real.sqrt ((3 * B + 1) * t + J * ε₁)) * Real.sqrt (γ + t) + t ≤
      (α + Real.sqrt ((3 * B + 2) * t)) * Real.sqrt (γ + t) + t := by
    gcongr
    linarith
  rw [norm_mul, norm_inv, Complex.norm_natCast, ← hαγ]
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N,
        F (T^[D * p * n] x) * conj (G (T^[D * q * n] y))‖ ≤
      (N : ℝ)⁻¹ * (N * ((α + Real.sqrt ((3 * B + 1) * t + J * ε₁)) * Real.sqrt (γ + t) + t)) :=
        mul_le_mul_of_nonneg_left core (inv_nonneg.mpr hNr.le)
    _ = (α + Real.sqrt ((3 * B + 1) * t + J * ε₁)) * Real.sqrt (γ + t) + t := by
        field_simp
    _ ≤ _ := hmono.trans ht.le

/-- Paper, Appendix E, Theorem `d:pisot-pair`, from the machine part `PisotOrbitTable` of its
proof: the spectral argument (`pisotPairBound_of`) and the joining identity (`pisotPair_of`). -/
theorem pisotPair_of_orbitTable (hM : PisotOrbitTable) : PisotPair :=
  pisotPair_of (pisotPairBound_of hM)

end

end GelfondSarnak.Morphic
