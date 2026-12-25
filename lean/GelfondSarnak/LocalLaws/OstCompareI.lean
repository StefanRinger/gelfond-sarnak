import GelfondSarnak.LocalLaws.OstCompareH

/-!
# (cllt:o-compare), the frequency errors

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions": "every nonzero
`(k, k_1, …, k_r)` either has `k ≠ 0` or `λ ≠ 0`, and (cllt:o-momphase) applies"; on the
`U` side "the nonzero `λ` give geometric sums of size `O(1/|λ|)` by (cllt:o-gap)".

* `OstMomAt`: the conclusion of (cllt:o-momphase) at one `X`;
* `ost_eta_arc`, `ost_eta_digitV`, `ost_eta_theta`: the Fourier inputs on the `V` side;
* `ost_eta_digitU`, `ost_eta_L`: the geometric sums on the `U` side.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix UnitAddTorus
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-- The conclusion of (cllt:o-momphase) at one `X`, with `L` the cut and bound `η`. -/
def OstMomAt (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (b : ℕ) (prime : Bool) (X : ℝ) (L : ℕ)
    (η : ℝ) : Prop :=
  ∀ r : ℕ, r ≤ ostDm L → ∀ i : Fin r → ℕ, (∀ l, i l ∈ ostI L) →
    ∀ kk : Fin r → Fin 2 → ℤ, (∀ l, ‖kk l‖ ≤ (ostKc L : ℝ)) →
    ∀ k : ℤ, |(k : ℝ)| ≤ ostKc L → (k ≠ 0 ∨ ostLam a i kk ≠ 0) → ∀ aa : ℕ,
      ‖ostMeanC prime X (fun n =>
          eR ((ostLam a i kk + k * alpha a / dAlpha a A) * (ostV P b n : ℝ) +
            (aa : ℝ) * n / (ostB P * dAlpha a A : ℕ)))‖ ≤ η

theorem ost_meanC_norm (prime : Bool) (X : ℝ) (f : ℕ → ℂ) :
    ‖ostMeanC prime X f‖ = ‖∑ n ∈ ostSample prime X, f n‖ / ((ostSample prime X).card : ℝ) := by
  unfold ostMeanC
  rw [norm_div, Complex.norm_natCast]

theorem ost_lam_zero (a : ℕ → ℕ) (i : Fin 0 → ℕ) (kk : Fin 0 → Fin 2 → ℤ) :
    ostLam a i kk = 0 := by
  simp [ostLam]

theorem ost_lam_one (a : ℕ → ℕ) (i : ℕ) (κ : Fin 2 → ℤ) :
    ostLam a (fun _ : Fin 1 => i) (fun _ => κ) = castZ2 κ ⬝ᵥ bvec a (i + 1) := by
  simp [ostLam]

/-- The arc Fourier input from (cllt:o-momphase) with `r = 0`. -/
theorem ost_eta_arc {P : Polynomial ℚ} {b : ℕ} {prime : Bool} {X : ℝ} {L : ℕ} {η : ℝ}
    (hM : OstMomAt a A P b prime X L η) :
    ∀ k : ℤ, k ≠ 0 → |(k : ℝ)| ≤ ostKc L → ∀ aa : ℕ,
      ‖∑ n ∈ ostSample prime X, eR ((k : ℝ) * alpha a / dAlpha a A * (ostV P b n : ℝ) +
          (aa : ℝ) * n / (ostB P * dAlpha a A : ℕ))‖ / ((ostSample prime X).card : ℝ) ≤ η := by
  intro k hk hkK aa
  have h := hM 0 (Nat.zero_le _) Fin.elim0 (fun l => l.elim0) Fin.elim0 (fun l => l.elim0) k hkK
    (Or.inl hk) aa
  rw [ost_meanC_norm, ost_lam_zero, zero_add] at h
  exact h

/-- The digit Fourier input on the `V` side from (cllt:o-momphase) with `r = 1`. -/
theorem ost_eta_digitV (hb : Bounded a A) {P : Polynomial ℚ} {b : ℕ} {prime : Bool} {X : ℝ}
    {L : ℕ} {η : ℝ} (hM : OstMomAt a A P b prime X L η) (hD1 : 1 ≤ ostDm L) {i : ℕ}
    (hi : i ∈ ostI L) (hq : (ostKc L : ℝ) < q a (i + 1)) :
    ∀ κ : Fin 2 → ℤ, κ ≠ 0 → ‖κ‖ ≤ ostKc L →
      ‖∑ n ∈ ostSample prime X, eR ((castZ2 κ ⬝ᵥ bvec a (i + 1)) * (ostV P b n : ℝ))‖ /
        ((ostSample prime X).card : ℝ) ≤ η := by
  intro κ hκ hκK
  obtain ⟨Cd, -, hdual⟩ := ost_dual A
  have hne := (hdual a hb (i + 1) κ hκ (lt_of_le_of_lt hκK hq)).1
  have h := hM 1 hD1 (fun _ => i) (fun _ => hi) (fun _ => κ) (fun _ => hκK) 0 (by simp)
    (Or.inr (by rw [ost_lam_one]; exact hne)) 0
  rw [ost_meanC_norm, ost_lam_one] at h
  simpa using h

/-- The class-restricted Fourier input `ηθ` on the `V` side. -/
theorem ost_eta_theta {P : Polynomial ℚ} {b : ℕ} {prime : Bool} {X : ℝ} {L : ℕ} {η : ℝ}
    (hM : OstMomAt a A P b prime X L η) (hm : 1 ≤ ostB P * dAlpha a A)
    (hN : 0 < (ostSample prime X).card) {r : ℕ} (hr : r ≤ ostDm L) (i : Fin r → ℕ)
    (hi : ∀ l, i l ∈ ostI L) :
    ∀ c < ostB P * dAlpha a A, ∀ k ∈ torusBox (ι := Fin 1) (ostKc L),
      ∀ p ∈ Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) (ostKc L)),
      ¬ (k = 0 ∧ ostLam a i p = 0) →
        ‖∑ n ∈ (ostSample prime X).filter (fun n => n % (ostB P * dAlpha a A) = c),
            eR (((k 0 : ℝ) * alpha a / dAlpha a A + ostLam a i p) * (ostV P b n : ℝ))‖ /
          ((ostSample prime X).card : ℝ) ≤ η := by
  intro c hc k hk p hp hne
  have hN0 : (0 : ℝ) < (ostSample prime X).card := Nat.cast_pos.mpr hN
  refine ost_class_mean_le _ hm hc _ _ hN0 fun aa _ => ?_
  have hkK : |((k 0 : ℤ) : ℝ)| ≤ ostKc L := by
    rw [← Int.cast_abs]; exact_mod_cast (ost_mem_torusBox _ k).mp hk 0
  have hpK : ∀ l, ‖p l‖ ≤ (ostKc L : ℝ) := by
    intro l
    have := Fintype.mem_piFinset.mp hp l
    exact ost_norm_le_of_box ((ost_mem_torusBox _ _).mp this)
  have hor : k 0 ≠ 0 ∨ ostLam a i p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    refine ⟨?_, hcon.2⟩
    funext t; rw [Subsingleton.elim t 0, hcon.1]; rfl
  have h := hM r hr i hi p hpK (k 0) hkK hor aa
  rw [ost_meanC_norm] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← ost_eR_add]
  congr 1
  ring

theorem ost_q_cut (hb : Bounded a A) {w L : ℕ} (hwL : w ≤ L) :
    (q a (L - w) : ℝ) * 2 ^ (w / 2) ≤ q a L := by
  have h1 := ost_q_shift hb (L - w) (w / 2)
  have h2 := cost_q_mono hb (show L - w + 2 * (w / 2) ≤ L by omega)
  exact_mod_cast h1.trans h2

/-- The digit Fourier input on the `U` side: a geometric sum with the dual lower bound. -/
theorem ost_eta_digitU (hb : Bounded a A) {Cd : ℝ} (hCd : 0 < Cd)
    (hdual : ∀ (h : ℕ) (κ : Fin 2 → ℤ), κ ≠ 0 → ‖κ‖ < q a h →
      castZ2 κ ⬝ᵥ bvec a h ≠ 0 ∧ Cd / (q a h * ‖κ‖) ≤ |castZ2 κ ⬝ᵥ bvec a h|)
    {i w L K : ℕ} (hwi : w ≤ i) (hiL : i < L - w) (hW : 4 * (K : ℝ) < 2 ^ (w / 2)) :
    ∀ κ : Fin 2 → ℤ, κ ≠ 0 → ‖κ‖ ≤ K →
      ‖∑ v ∈ range (q a L), eR ((castZ2 κ ⬝ᵥ bvec a (i + 1)) * (v : ℝ))‖ / (q a L : ℝ) ≤
        K / (2 * Cd * 2 ^ (w / 2)) := by
  intro κ hκ hκK
  set lam := castZ2 κ ⬝ᵥ bvec a (i + 1)
  have hW0 : (0 : ℝ) < 2 ^ (w / 2) := by positivity
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hqi : (2 : ℝ) ^ (w / 2) ≤ q a (i + 1) := by
    have := ost_pow_le_q hb (i + 1)
    have h2 : 2 ^ (w / 2) ≤ 2 ^ ((i + 1) / 2) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (by omega))
    exact_mod_cast h2.trans this
  have hK4 : (K : ℝ) < 2 ^ (w / 2) := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    linarith
  obtain ⟨hne, hlow⟩ := hdual (i + 1) κ hκ (by linarith)
  have hsmall : |lam| < 1 / 2 := by
    have h := ostLam_abs_le hb (fun _ : Fin 1 => i) (fun _ => κ) (fun _ => hwi) (fun _ => hκK)
    rw [ost_lam_one] at h
    have : 2 * ((1 : ℕ) : ℝ) * K / 2 ^ (w / 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ hW0 (by norm_num)]; push_cast; linarith
    exact lt_of_le_of_lt h this
  have hQ : 1 ≤ q a L := cost_q_pos hb L
  have hgeom := ost_geom_U hQ hne hsmall
  have hqL0 : (0 : ℝ) < q a L := cost_q_pos_real hb L
  have hqi0 : (0 : ℝ) < q a (i + 1) := cost_q_pos_real hb (i + 1)
  have hcut := ost_q_cut hb (show w ≤ L by omega)
  have hqm : (q a (i + 1) : ℝ) ≤ q a (L - w) := by
    exact_mod_cast cost_q_mono hb (show i + 1 ≤ L - w by omega)
  have hlam0 : 0 < |lam| := abs_pos.mpr hne
  -- `1/(2|λ|) ≤ q_{i+1} K/(2 Cd)`
  have h1 : 1 / (2 * |lam|) ≤ q a (i + 1) * K / (2 * Cd) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : Cd ≤ |lam| * (q a (i + 1) * ‖κ‖) := by
      rwa [div_le_iff₀ (by positivity)] at hlow
    have h3 : |lam| * (q a (i + 1) * ‖κ‖) ≤ |lam| * (q a (i + 1) * K) := by
      gcongr
    nlinarith
  rw [div_le_div_iff₀ hqL0 (by positivity)]
  calc ‖∑ v ∈ range (q a L), eR (lam * (v : ℝ))‖ * (2 * Cd * 2 ^ (w / 2))
      ≤ (q a (i + 1) * K / (2 * Cd)) * (2 * Cd * 2 ^ (w / 2)) := by
        gcongr; exact hgeom.trans h1
    _ = K * (q a (i + 1) * 2 ^ (w / 2)) := by field_simp
    _ ≤ K * q a L := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc (q a (i + 1) : ℝ) * 2 ^ (w / 2) ≤ q a (L - w) * 2 ^ (w / 2) := by gcongr
          _ ≤ q a L := hcut

/-- The geometric sums of the nonzero `λ` on the `U` side, from (cllt:o-gap). -/
theorem ost_eta_L (hb : Bounded a A) {r w L K : ℕ} (i : Fin r → ℕ)
    (hi : ∀ l, w ≤ i l ∧ i l < L - w) (hW : 4 * (r : ℝ) * K < 2 ^ (w / 2)) :
    ∀ p ∈ Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) K), ostLam a i p ≠ 0 →
      ‖∑ v ∈ range (q a L), eR (ostLam a i p * v)‖ / (q a L : ℝ) ≤
        4 * ((A : ℝ) + 1) * r * K / 2 ^ (w / 2) := by
  intro p hp hne
  have hW0 : (0 : ℝ) < 2 ^ (w / 2) := by positivity
  have hpK : ∀ l, ‖p l‖ ≤ (K : ℝ) := by
    intro l
    exact ost_norm_le_of_box ((ost_mem_torusBox _ _).mp (Fintype.mem_piFinset.mp hp l))
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; exact absurd (by simp [ostLam]) hne
    · exact h0
  have hwL : 2 * w ≤ L := by have := hi ⟨0, hr⟩; omega
  have hsmall : |ostLam a i p| < 1 / 2 := by
    have h := ostLam_abs_le hb i p (fun l => (hi l).1) hpK
    have : 2 * (r : ℝ) * K / 2 ^ (w / 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ hW0 (by norm_num)]; linarith
    exact lt_of_le_of_lt h this
  obtain ⟨hm, hgap⟩ := ost_gap hb i p hne (by linarith)
  have hM := ostLamM_abs_le hb i p (fun l => (hi l).2) hwL hpK
  have hQ : 1 ≤ q a L := cost_q_pos hb L
  have hqL0 : (0 : ℝ) < q a L := cost_q_pos_real hb L
  have hgeom := ost_geom_U hQ hne hsmall
  have hlam0 : 0 < |ostLam a i p| := abs_pos.mpr hne
  have hM0 : 0 < |(ostLamM a i p : ℝ)| := by
    rw [abs_pos]; exact_mod_cast hm
  have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  -- `1/(2|λ|) ≤ 2(A+1)|m|`
  have h1 : 1 / (2 * |ostLam a i p|) ≤ 2 * ((A : ℝ) + 1) * |(ostLamM a i p : ℝ)| := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hgap
    nlinarith
  rw [div_le_div_iff₀ hqL0 hW0]
  calc ‖∑ v ∈ range (q a L), eR (ostLam a i p * v)‖ * 2 ^ (w / 2)
      ≤ (2 * ((A : ℝ) + 1) * |(ostLamM a i p : ℝ)|) * 2 ^ (w / 2) := by
        gcongr; exact hgeom.trans h1
    _ ≤ (2 * ((A : ℝ) + 1) * (2 * r * K * q a L / 2 ^ (w / 2))) * 2 ^ (w / 2) := by
        gcongr
    _ = 4 * ((A : ℝ) + 1) * r * K * q a L := by field_simp; ring

end GelfondSarnak.LocalLaws
