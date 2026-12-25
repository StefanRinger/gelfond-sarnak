import GelfondSarnak.LocalLaws.OstCompareE

/-!
# (cllt:o-compare), the Fourier inputs of the smoothing

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions": "Apply Lemma
`a:readout-smoothing` to the two-dimensional digit readouts and the one-dimensional arc readout,
with cutoff `K`, `B = O(1)` and marginal error `e = exp(−c₃w)` from (cllt:o-momphase) and the
preceding model bound." "For one nonzero individual frequency `k_l` the scalar `k_l·b_{i_l+1}`
is nonzero by irrationality and coprimality because `q_{i_l+1} ≫ 2^{w/2} > K`."

* `ost_arc_fourier`, `ost_digit_fourier`: the Fourier coefficients of the point measures of
  the readout points, from bounds on twisted exponential sums;
* `ost_dual_ne`: a single nonzero digit frequency gives a nonzero phase;
* `ost_mem_torusBox`: `k ∈ torusBox K ↔ ∀ i, |k i| ≤ K`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix UnitAddTorus
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_mem_torusBox {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (k : ι → ℤ) :
    k ∈ torusBox K ↔ ∀ i, |k i| ≤ (K : ℤ) := by
  simp only [torusBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem ost_norm_le_of_box {ι : Type} [Fintype ι] {K : ℕ} {k : ι → ℤ}
    (hk : ∀ i, |k i| ≤ (K : ℤ)) : ‖k‖ ≤ (K : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Int.norm_eq_abs]
  exact_mod_cast hk i

/-- The Fourier coefficients of the arc readout points of one residue class. -/
theorem ost_arc_fourier (S : Finset ℕ) {N : ℝ} (hN : 0 < N) {m : ℕ} (hm : 1 ≤ m) {c : ℕ}
    (hc : c < m) (V : ℕ → ℝ) (d K : ℕ) {η : ℝ}
    (hmom : ∀ k : ℤ, k ≠ 0 → |(k : ℝ)| ≤ K → ∀ aa : ℕ,
      ‖∑ n ∈ S, eR ((k : ℝ) * alpha a / d * V n + (aa : ℝ) * n / m)‖ / N ≤ η) :
    ∀ k : Fin 1 → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      ‖∑ n ∈ S.filter (fun n => n % m = c), ((1 / N : ℝ) : ℂ) * mFourier k (ostYA a d (V n))‖ ≤ η := by
  intro k hk hkK
  have hk0 : k 0 ≠ 0 := by
    intro h; apply hk; funext i; rw [Subsingleton.elim i 0, h]; rfl
  have hsum : ∑ n ∈ S.filter (fun n => n % m = c), ((1 / N : ℝ) : ℂ) * mFourier k (ostYA a d (V n)) =
      (∑ n ∈ S.filter (fun n => n % m = c), eR ((k 0 : ℝ) * (alpha a * V n / d))) / (N : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ostYA, ost_mFourier_YA]; push_cast; ring
  rw [hsum, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  refine ost_class_mean_le S hm hc _ N hN fun aa _ => ?_
  have h1 : ∀ n ∈ S, eR ((aa : ℝ) * n / m) * eR ((k 0 : ℝ) * (alpha a * V n / d)) =
      eR ((k 0 : ℝ) * alpha a / d * V n + (aa : ℝ) * n / m) := by
    intro n _; rw [← ost_eR_add]; congr 1; ring
  rw [Finset.sum_congr rfl h1]
  have hkK' : |((k 0 : ℤ) : ℝ)| ≤ K := by
    rw [← Int.cast_abs]; exact_mod_cast hkK 0
  exact hmom (k 0) hk0 hkK' aa

/-- The Fourier coefficients of the digit readout points. -/
theorem ost_digit_fourier (S : Finset ℕ) {N : ℝ} (hN : 0 < N) (V : ℕ → ℝ) (h K : ℕ) {η : ℝ}
    (hmom : ∀ κ : Fin 2 → ℤ, κ ≠ 0 → ‖κ‖ ≤ K →
      ‖∑ n ∈ S, eR ((castZ2 κ ⬝ᵥ bvec a h) * V n)‖ / N ≤ η) :
    ∀ κ : Fin 2 → ℤ, κ ≠ 0 → (∀ i, |κ i| ≤ (K : ℤ)) →
      ‖∑ n ∈ S, ((1 / N : ℝ) : ℂ) * mFourier κ (ostYD a h (V n))‖ ≤ η := by
  intro κ hκ hκK
  have hsum : ∑ n ∈ S, ((1 / N : ℝ) : ℂ) * mFourier κ (ostYD a h (V n)) =
      (∑ n ∈ S, eR ((castZ2 κ ⬝ᵥ bvec a h) * V n)) / (N : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ostYD, ost_mFourier_YD]; push_cast; ring
  rw [hsum, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  exact hmom κ hκ (ost_norm_le_of_box hκK)

/-- A single nonzero digit frequency below `q_h` gives a nonzero phase, with the dual lower
bound. -/
theorem ost_dual (A : ℕ) : ∃ Cd : ℝ, 0 < Cd ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ (h : ℕ)
    (κ : Fin 2 → ℤ), κ ≠ 0 → ‖κ‖ < q a h →
      castZ2 κ ⬝ᵥ bvec a h ≠ 0 ∧ Cd / (q a h * ‖κ‖) ≤ |castZ2 κ ⬝ᵥ bvec a h| := by
  obtain ⟨C, hC, hdual⟩ := cost_det_dual A
  refine ⟨C, hC, fun a hb h κ hκ hκq => ?_⟩
  obtain ⟨-, h2, -⟩ := hdual a hb h κ hκ hκq
  refine ⟨fun h0 => ?_, h2⟩
  rw [h0, abs_zero] at h2
  have hq := cost_q_pos_real hb h
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have : 0 < C / (q a h * ‖κ‖) := by positivity
  linarith

end GelfondSarnak.LocalLaws
