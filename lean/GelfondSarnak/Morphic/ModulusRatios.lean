import GelfondSarnak.Morphic.ModulusCells
import GelfondSarnak.Morphic.TileOscillation
import GelfondSarnak.Morphic.PerronLimit

/-!
# The normalized moduli: recursion, contraction of ratios, uniform bound

Paper, subsection d:returns, proof of Lemma d:local-modulus: "For the column `H_z(t)` of
full-interval values, splitting at a fixed depth `l` and using (d:graph-self) gives
(d:modulus-recursion) `H_z(t) = Λ^{-l}C^lH_{S^{-l}z}(Λ^lt) + O_l(t^{1−θ})`. […] Applying
`I − rℓ`, first letting `t ↓ 0` and then `l → ∞`, shows `H_z(t) − rℓH_z(t) → 0`, uniformly in
`z`."

Here the ratios `h_{z,a}(t) = H_{z,a}(t)/r_a` are averages, with weights
`W_l(a,c) = Λ^{-l}C^l_{ac}r_c/r_a` summing to one, of the ratios at `(S^{-l}z, Λ^lt)`. At depth
one every active letter carries weight at least `θ₀ = r₋/(Λr₊)` (the active block is positive),
so the oscillation of the ratios contracts (`osc_small`), uniformly in `z`; the ratios are
uniformly bounded (`hRat_bounded`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {D : MorphicPresentation}

/-- The hypotheses of the case `ρ > 1` on the graph data. -/
structure GraphData (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ)
    (ρ : ℝ) {n : ℕ} (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (C₀ : ℝ) : Prop where
  perron : D.PerronVec a₀ Λ r
  one_lt : 1 < ρ
  lt_Λ : ρ < Λ
  unit : ∀ i, ‖ζ i‖ = 1
  err : D.PrefixErr a₀ ρ ζ v C₀
  dec : D.Decorated
  self : D.Active a₀ a₀

/-- The exponent `θ = log ρ / log Λ`. -/
def modExp (Λ ρ : ℝ) : ℝ := Real.log ρ / Real.log Λ

/-- The normalized full-interval modulus `H_{z,a}(t) = t^{-θ}∫_0^{r_a−t}|ΔF|`. -/
def hNorm (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ) {n : ℕ}
    (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (a : D.Letter) (z : Fin n → ℂ) (t : ℝ) : ℝ :=
  (t ^ modExp Λ ρ)⁻¹ * D.fullInt a₀ Λ r ρ ζ v a z t

/-- The ratio `h_{z,a}(t) = H_{z,a}(t)/r_a`. -/
def hRat (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ) {n : ℕ}
    (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (a : D.Letter) (z : Fin n → ℂ) (t : ℝ) : ℝ :=
  D.hNorm a₀ Λ r ρ ζ v a z t / r a

/-- The weights `W_l(a,c) = Λ^{-l}C^l_{ac}r_c/r_a`. -/
def wgt (D : MorphicPresentation) (Λ : ℝ) (r : D.Letter → ℝ) (l : ℕ) (a c : D.Letter) : ℝ :=
  ((D.letterIter l a).count c : ℝ) * r c / (Λ ^ l * r a)

section Basic

variable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
  {v : Fin n → D.Letter → ℂ} {C₀ : ℝ}

theorem GraphData.pos_Λ (hG : D.GraphData a₀ Λ r ρ ζ v C₀) : 0 < Λ := hG.perron.pos_Λ

theorem GraphData.pos_ρ (hG : D.GraphData a₀ Λ r ρ ζ v C₀) : 0 < ρ := by
  linarith [hG.one_lt]

theorem modExp_pos (hG : D.GraphData a₀ Λ r ρ ζ v C₀) : 0 < modExp Λ ρ :=
  div_pos (Real.log_pos hG.one_lt) (Real.log_pos hG.perron.one_lt)

theorem modExp_lt_one (hG : D.GraphData a₀ Λ r ρ ζ v C₀) : modExp Λ ρ < 1 :=
  (div_lt_one (Real.log_pos hG.perron.one_lt)).2 (Real.log_lt_log hG.pos_ρ hG.lt_Λ)

theorem rpow_modExp (hG : D.GraphData a₀ Λ r ρ ζ v C₀) : Λ ^ modExp Λ ρ = ρ := by
  have hl : Real.log Λ ≠ 0 := (Real.log_pos hG.perron.one_lt).ne'
  rw [Real.rpow_def_of_pos hG.pos_Λ, modExp, mul_div_cancel₀ _ hl, Real.exp_log hG.pos_ρ]

/-- `(Λ^k s)^θ = ρ^k s^θ`. -/
theorem pow_mul_rpow (hG : D.GraphData a₀ Λ r ρ ζ v C₀) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (Λ ^ k * s) ^ modExp Λ ρ = ρ ^ k * s ^ modExp Λ ρ := by
  rw [Real.mul_rpow (pow_nonneg hG.pos_Λ.le k) hs, ← Real.rpow_natCast Λ k,
    ← Real.rpow_mul hG.pos_Λ.le, mul_comm (k : ℝ), Real.rpow_mul hG.pos_Λ.le, rpow_modExp hG,
    Real.rpow_natCast]

theorem fullInt_nonneg {a : D.Letter} {z : Fin n → ℂ} {t : ℝ} (ht : t ≤ r a) :
    0 ≤ D.fullInt a₀ Λ r ρ ζ v a z t :=
  integral_incrG_nonneg (by linarith)

theorem fullInt_le (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ r a) :
    D.fullInt a₀ Λ r ρ ζ v a z t ≤ 2 * D.gBound ρ C₀ v * r a := by
  have h := integral_incrG_le hG.perron hG.one_lt hG.unit hG.err ha hz (t := t)
    (show (0 : ℝ) ≤ r a - t by linarith)
  have hK := gBound_nonneg (C₀ := C₀) (v := v) hG.one_lt
  unfold fullInt
  nlinarith

theorem hRat_nonneg (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a)
    {z : Fin n → ℂ} {t : ℝ} (ht0 : 0 < t) (ht : t ≤ r a) : 0 ≤ D.hRat a₀ Λ r ρ ζ v a z t := by
  unfold hRat hNorm
  exact div_nonneg (mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg ht0.le _))
    (fullInt_nonneg ht)) (hG.perron.pos a ha).le

theorem wgt_nonneg (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a)
    (l : ℕ) (c : D.Letter) : 0 ≤ D.wgt Λ r l a c := by
  unfold wgt
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG.perron.nonneg c))
    (mul_nonneg (pow_nonneg hG.pos_Λ.le l) (hG.perron.pos a ha).le)

theorem wgt_passive (hG : D.GraphData a₀ Λ r ρ ζ v C₀) (l : ℕ) (a : D.Letter) {c : D.Letter}
    (hc : ¬ D.Active a₀ c) : D.wgt Λ r l a c = 0 := by
  unfold wgt
  rw [hG.perron.zero c hc, mul_zero, zero_div]

theorem sum_wgt (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a)
    (l : ℕ) : ∑ c, D.wgt Λ r l a c = 1 := by
  unfold wgt
  rw [← Finset.sum_div, ← D.sum_map_eq_sum_count_real,
    D.sum_letterIter_eq hG.perron.zero hG.perron.eig (Or.inl ha) l]
  exact div_self (mul_pos (pow_pos hG.pos_Λ l) (hG.perron.pos a ha)).ne'

theorem wgt_one_ge (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {a c : D.Letter} (ha : D.Active a₀ a)
    (hc : D.Active a₀ c) {rmin rmax : ℝ} (hrmin : rmin ≤ r c) (hrmax : r a ≤ rmax)
    (hrmin0 : 0 ≤ rmin) : rmin / (Λ * rmax) ≤ D.wgt Λ r 1 a c := by
  have hcnt : (1 : ℝ) ≤ ((D.letterIter 1 a).count c : ℝ) := by
    exact_mod_cast List.count_pos_iff.mpr (D.active_mem_letterIter hG.dec ha hc le_rfl)
  have hra := hG.perron.pos a ha
  have hΛ := hG.pos_Λ
  unfold wgt
  rw [pow_one, div_le_div_iff₀ (mul_pos hΛ (lt_of_lt_of_le hra hrmax)) (mul_pos hΛ hra)]
  have h1 : rmin * (Λ * r a) ≤ r c * (Λ * rmax) :=
    mul_le_mul hrmin (mul_le_mul_of_nonneg_left hrmax hΛ.le) (by positivity)
      ((hG.perron.pos c hc).le)
  have h2 : r c * (Λ * rmax) ≤ ((D.letterIter 1 a).count c : ℝ) * r c * (Λ * rmax) := by
    have : 0 ≤ r c * (Λ * rmax) := mul_nonneg (hG.perron.pos c hc).le
      (mul_nonneg hΛ.le (le_trans hra.le hrmax))
    nlinarith
  linarith

/-- (d:modulus-recursion) in ratio form: `h_{z,a}(t)` is the `W_l(a,·)`-average of the ratios at
`(S^{-l}z, Λ^lt)` up to `(|σ^l(a)| + 1)2Kt^{1−θ}/r_a`. -/
theorem hRat_rec (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) (l : ℕ)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {t : ℝ} (ht0 : 0 < t)
    (ht : ∀ b, D.Active a₀ b → Λ ^ l * t ≤ r b) :
    |D.hRat a₀ Λ r ρ ζ v a z t -
        ∑ c, D.wgt Λ r l a c * D.hRat a₀ Λ r ρ ζ v c (rotZ ζ (-(l : ℤ)) z) (Λ ^ l * t)| ≤
      ((D.letterIter l a).length + 1) * (2 * D.gBound ρ C₀ v) *
        ((t ^ modExp Λ ρ)⁻¹ * t) / r a := by
  have hfb := fullInt_bounds hG.perron hG.one_lt hG.unit hG.err ha l hz ht0.le ht
  have hΛl : 0 < Λ ^ l := pow_pos hG.pos_Λ l
  have hρl : 0 < ρ ^ l := pow_pos hG.pos_ρ l
  have htθ : 0 < t ^ modExp Λ ρ := Real.rpow_pos_of_pos ht0 _
  have hra := hG.perron.pos a ha
  have hT := pow_mul_rpow hG l ht0.le
  have key : ∑ c, D.wgt Λ r l a c * D.hRat a₀ Λ r ρ ζ v c (rotZ ζ (-(l : ℤ)) z) (Λ ^ l * t) =
      (t ^ modExp Λ ρ)⁻¹ * D.cellSum a₀ Λ r ρ ζ v l a z t (D.letterIter l a).length / r a := by
    unfold cellSum
    rw [List.take_length, D.sum_map_eq_sum_count_real, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : D.Active a₀ c
    · have hrc := hG.perron.pos c hc
      unfold wgt hRat hNorm cellTerm
      rw [if_pos hc, hT]
      field_simp
    · unfold wgt cellTerm
      rw [if_neg hc, hG.perron.zero c hc]
      simp
  rw [key]
  have e : D.hRat a₀ Λ r ρ ζ v a z t -
      (t ^ modExp Λ ρ)⁻¹ * D.cellSum a₀ Λ r ρ ζ v l a z t (D.letterIter l a).length / r a =
      (t ^ modExp Λ ρ)⁻¹ / r a * (D.fullInt a₀ Λ r ρ ζ v a z t -
        D.cellSum a₀ Λ r ρ ζ v l a z t (D.letterIter l a).length) := by
    unfold hRat hNorm
    ring
  rw [e, abs_mul, abs_of_pos (div_pos (inv_pos.2 htθ) hra)]
  have := mul_le_mul_of_nonneg_left hfb (div_pos (inv_pos.2 htθ) hra).le
  refine this.trans (le_of_eq ?_)
  ring

/-- An average with a weight at least `θ₀` on `c₀` lies below `M − θ₀(M − X_{c₀})`. -/
theorem avg_le {a₀ : D.Letter} {W X : D.Letter → ℝ} {θ₀ M : ℝ} (hW0 : ∀ c, 0 ≤ W c)
    (hWp : ∀ c, ¬ D.Active a₀ c → W c = 0) (hW1 : ∑ c, W c = 1)
    (hM : ∀ c, D.Active a₀ c → X c ≤ M) {c₀ : D.Letter} (hc₀ : D.Active a₀ c₀)
    (hθ : θ₀ ≤ W c₀) : ∑ c, W c * X c ≤ M - θ₀ * (M - X c₀) := by
  have e : ∑ c, W c * X c = M - ∑ c, W c * (M - X c) := by
    have : ∑ c, W c * (M - X c) = M * ∑ c, W c - ∑ c, W c * X c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [this, hW1]
    ring
  have hnn : ∀ c ∈ Finset.univ, 0 ≤ W c * (M - X c) := fun c _ => by
    by_cases hc : D.Active a₀ c
    · exact mul_nonneg (hW0 c) (by linarith [hM c hc])
    · rw [hWp c hc, zero_mul]
  have h1 := Finset.single_le_sum hnn (Finset.mem_univ c₀)
  have h2 : θ₀ * (M - X c₀) ≤ W c₀ * (M - X c₀) :=
    mul_le_mul_of_nonneg_right hθ (by linarith [hM c₀ hc₀])
  linarith

/-- An average with a weight at least `θ₀` on `c₀` lies above `m + θ₀(X_{c₀} − m)`. -/
theorem le_avg {a₀ : D.Letter} {W X : D.Letter → ℝ} {θ₀ m : ℝ} (hW0 : ∀ c, 0 ≤ W c)
    (hWp : ∀ c, ¬ D.Active a₀ c → W c = 0) (hW1 : ∑ c, W c = 1)
    (hm : ∀ c, D.Active a₀ c → m ≤ X c) {c₀ : D.Letter} (hc₀ : D.Active a₀ c₀)
    (hθ : θ₀ ≤ W c₀) : m + θ₀ * (X c₀ - m) ≤ ∑ c, W c * X c := by
  have h := avg_le (D := D) (X := fun c => -X c) (M := -m) hW0 hWp hW1
    (fun c hc => by linarith [hm c hc]) hc₀ hθ
  have e : ∑ c, W c * (fun c => -X c) c = -∑ c, W c * X c := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [e] at h
  linarith

/-- The band of `t`: `τ₀Λ^{-(m+1)} < t ≤ τ₀Λ^{-m}`. -/
theorem exists_band {Λ τ₀ t : ℝ} (hΛ : 1 < Λ) (ht0 : 0 < t) (ht : t ≤ τ₀) :
    ∃ m : ℕ, τ₀ / Λ ^ (m + 1) < t ∧ t ≤ τ₀ / Λ ^ m ∧ ∀ N : ℕ, t < τ₀ / Λ ^ N → N ≤ m := by
  have h1 : 1 ≤ τ₀ / t := by rw [le_div_iff₀ ht0]; linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near h1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨m, ?_, ?_, fun N hN => ?_⟩
  · rw [div_lt_iff₀ (pow_pos hΛ0 _)]
    rw [div_lt_iff₀ ht0] at hm2
    linarith
  · rw [le_div_iff₀ (pow_pos hΛ0 _)]
    rw [le_div_iff₀ ht0] at hm1
    linarith
  · rw [lt_div_iff₀ (pow_pos hΛ0 _)] at hN
    have h3 : Λ ^ N < τ₀ / t := by
      rw [lt_div_iff₀ ht0]
      linarith [mul_comm t (Λ ^ N)]
    have := (pow_lt_pow_iff_right₀ hΛ).1 (lt_trans h3 hm2)
    omega

/-- The sequence `x₀, q x₀ + e₀, …`. -/
def bandSeq (x₀ q : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | m + 1 => q * bandSeq x₀ q e m + e m

/-- Paper, proof of Lemma d:local-modulus: the ratios at scales `t` in the band `m` have
oscillation at most `B_m → 0` and are at most `V_m ≤ U`, uniformly in `z ∈ Z`. -/
theorem ratio_bands (hG : D.GraphData a₀ Λ r ρ ζ v C₀) :
    ∃ (τ₀ : ℝ) (B V : ℕ → ℝ) (U : ℝ), 0 < τ₀ ∧ (∀ b, D.Active a₀ b → Λ * τ₀ ≤ r b) ∧
      Tendsto B atTop (𝓝 0) ∧ (∀ m, V m ≤ U) ∧
      ∀ m : ℕ, ∀ w ∈ orbitZ ζ, ∀ t : ℝ, τ₀ / Λ ^ (m + 1) < t → t ≤ τ₀ / Λ ^ m →
        (∀ a b, D.Active a₀ a → D.Active a₀ b →
          D.hRat a₀ Λ r ρ ζ v a w t - D.hRat a₀ Λ r ρ ζ v b w t ≤ B m) ∧
        (∀ a, D.Active a₀ a → D.hRat a₀ Λ r ρ ζ v a w t ≤ V m) := by
  classical
  have hΛ1 := hG.perron.one_lt
  have hΛ0 := hG.pos_Λ
  have hρ0 := hG.pos_ρ
  have hne : (D.activeSet a₀).Nonempty := ⟨a₀, D.mem_activeSet.2 hG.self⟩
  set rmin := (D.activeSet a₀).inf' hne r with hrmin_def
  have hrmin : ∀ c, D.Active a₀ c → rmin ≤ r c := fun c hc =>
    Finset.inf'_le _ (D.mem_activeSet.2 hc)
  have hrmin0 : 0 < rmin := by
    obtain ⟨c, hc, hceq⟩ := Finset.exists_mem_eq_inf' hne r
    rw [hrmin_def, hceq]
    exact hG.perron.pos c (D.mem_activeSet.1 hc)
  set rmax : ℝ := ∑ c, |r c| + 1 with hrmax_def
  have hrmax : ∀ c, r c ≤ rmax := fun c => by
    have := (le_abs_self (r c)).trans
      (Finset.single_le_sum (fun c _ => abs_nonneg (r c)) (Finset.mem_univ c))
    linarith
  set θ := modExp Λ ρ with hθdef
  have hθ0 : 0 < θ := modExp_pos hG
  have hθ1 : θ < 1 := modExp_lt_one hG
  set K := D.gBound ρ C₀ v with hKdef
  have hK : 0 ≤ K := gBound_nonneg hG.one_lt
  set τ₀ := rmin / Λ with hτ₀
  have hτ₀0 : 0 < τ₀ := div_pos hrmin0 hΛ0
  have hΛτ : Λ * τ₀ = rmin := by rw [hτ₀]; field_simp
  set θ₀ := rmin / (Λ * rmax) with hθ₀def
  have hθ₀ : 0 < θ₀ := div_pos hrmin0 (mul_pos hΛ0 (lt_of_lt_of_le hrmin0
    ((hrmin a₀ hG.self).trans (hrmax a₀))))
  set δ := min (2 * θ₀) 1 with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδθ : δ ≤ 2 * θ₀ := min_le_left _ _
  set Lm : ℝ := (D.substBound : ℝ) with hLm
  have hlen : ∀ a, ((D.letterIter 1 a).length : ℝ) ≤ Lm := fun a => by
    rw [D.letterIter_one, hLm]
    exact_mod_cast D.length_subst_le a
  set μ := ρ / Λ with hμdef
  have hμ0 : 0 < μ := div_pos hρ0 hΛ0
  have hμ1 : μ < 1 := (div_lt_one hΛ0).2 hG.lt_Λ
  have hτθ : 0 < τ₀ ^ θ := Real.rpow_pos_of_pos hτ₀0 θ
  set c₁ := (Lm + 1) * (2 * K) * (ρ * τ₀ / τ₀ ^ θ) / rmin with hc₁def
  have hLm0 : 0 ≤ Lm := Nat.cast_nonneg _
  have hc₁ : 0 ≤ c₁ := by positivity
  set B₀ := 2 * K * ((τ₀ / Λ) ^ θ)⁻¹ with hB₀def
  have hB₀ : 0 ≤ B₀ := by positivity
  set B := bandSeq B₀ (1 - δ) (fun m => 2 * c₁ * μ ^ (m + 1)) with hBdef
  set V := bandSeq B₀ 1 (fun m => c₁ * μ ^ (m + 1)) with hVdef
  -- the error at the band `m + 1`
  have herr : ∀ m : ℕ, ∀ t : ℝ, τ₀ / Λ ^ (m + 2) < t → t ≤ τ₀ / Λ ^ (m + 1) →
      (t ^ θ)⁻¹ * t ≤ (ρ * τ₀ / τ₀ ^ θ) * μ ^ (m + 1) := by
    intro m t h1 h2
    have hl0 : 0 < τ₀ / Λ ^ (m + 2) := div_pos hτ₀0 (pow_pos hΛ0 _)
    have ht0 : 0 < t := lt_trans hl0 h1
    have hlt := Real.rpow_lt_rpow hl0.le h1 hθ0
    have he := pow_mul_rpow hG (m + 2) hl0.le
    rw [mul_div_cancel₀ _ (pow_pos hΛ0 _).ne'] at he
    have htθ : 0 < t ^ θ := Real.rpow_pos_of_pos ht0 θ
    have hρp : 0 < ρ ^ (m + 2) := pow_pos hρ0 _
    -- `(t^θ)⁻¹ ≤ ρ^{m+2}/τ₀^θ`
    have hinv : (t ^ θ)⁻¹ ≤ ρ ^ (m + 2) / τ₀ ^ θ := by
      rw [inv_le_comm₀ htθ (div_pos hρp hτθ), inv_div, div_le_iff₀ hρp]
      rw [he]
      nlinarith
    calc (t ^ θ)⁻¹ * t ≤ ρ ^ (m + 2) / τ₀ ^ θ * (τ₀ / Λ ^ (m + 1)) :=
          mul_le_mul hinv h2 ht0.le (by positivity)
      _ = (ρ * τ₀ / τ₀ ^ θ) * μ ^ (m + 1) := by
          rw [hμdef, div_pow]
          field_simp
          ring
  -- the band claims
  have hband : ∀ m : ℕ, ∀ w ∈ orbitZ ζ, ∀ t : ℝ, τ₀ / Λ ^ (m + 1) < t → t ≤ τ₀ / Λ ^ m →
      (∀ a b, D.Active a₀ a → D.Active a₀ b →
        D.hRat a₀ Λ r ρ ζ v a w t - D.hRat a₀ Λ r ρ ζ v b w t ≤ B m) ∧
      (∀ a, D.Active a₀ a → D.hRat a₀ Λ r ρ ζ v a w t ≤ V m) := by
    intro m
    induction m with
    | zero =>
      intro w hw t h1 h2
      rw [pow_zero, div_one] at h2
      rw [zero_add, pow_one] at h1
      have hl0 : 0 < τ₀ / Λ := div_pos hτ₀0 hΛ0
      have ht0 : 0 < t := lt_trans hl0 h1
      have htle : ∀ a, D.Active a₀ a → t ≤ r a := fun a ha => by
        have : τ₀ ≤ rmin := by rw [hτ₀, div_le_iff₀ hΛ0]; nlinarith
        linarith [hrmin a ha]
      have hup : ∀ a, D.Active a₀ a → D.hRat a₀ Λ r ρ ζ v a w t ≤ B₀ := by
        intro a ha
        have hra := hG.perron.pos a ha
        have hfi := fullInt_le hG ha hw ht0.le (htle a ha)
        have htθ : 0 < t ^ θ := Real.rpow_pos_of_pos ht0 θ
        have hmono : (τ₀ / Λ) ^ θ ≤ t ^ θ := Real.rpow_le_rpow hl0.le h1.le hθ0.le
        have hinv : (t ^ θ)⁻¹ ≤ ((τ₀ / Λ) ^ θ)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hl0 θ) hmono
        unfold hRat hNorm
        rw [div_le_iff₀ hra]
        calc (t ^ modExp Λ ρ)⁻¹ * D.fullInt a₀ Λ r ρ ζ v a w t ≤
              ((τ₀ / Λ) ^ θ)⁻¹ * (2 * K * r a) :=
            mul_le_mul hinv hfi (fullInt_nonneg (htle a ha)) (by positivity)
          _ = B₀ * r a := by rw [hB₀def]; ring
      refine ⟨fun a b ha hb => ?_, fun a ha => hup a ha⟩
      have := hRat_nonneg hG hb (z := w) ht0 (htle b hb)
      have := hup a ha
      show _ ≤ bandSeq B₀ (1 - δ) _ 0
      simp only [bandSeq]
      linarith
    | succ m ih =>
      intro w hw t h1 h2
      have hl0 : 0 < τ₀ / Λ ^ (m + 2) := div_pos hτ₀0 (pow_pos hΛ0 _)
      have ht0 : 0 < t := lt_trans hl0 h1
      have hw' : rotZ ζ (-((1 : ℕ) : ℤ)) w ∈ orbitZ ζ := rotZ_mem_orbitZ hG.unit _ hw
      have h1' : τ₀ / Λ ^ (m + 1) < Λ ^ 1 * t := by
        rw [pow_one, div_lt_iff₀ (pow_pos hΛ0 _)]
        rw [div_lt_iff₀ (pow_pos hΛ0 _)] at h1
        rw [show m + 1 + 1 = m + 2 by ring, pow_succ] at h1
        nlinarith
      have h2' : Λ ^ 1 * t ≤ τ₀ / Λ ^ m := by
        rw [pow_one, le_div_iff₀ (pow_pos hΛ0 _)]
        rw [le_div_iff₀ (pow_pos hΛ0 _), pow_succ] at h2
        nlinarith
      obtain ⟨ihB, ihV⟩ := ih _ hw' (Λ ^ 1 * t) h1' h2'
      have hdepth : ∀ b, D.Active a₀ b → Λ ^ 1 * t ≤ r b := fun b hb => by
        have : Λ ^ 1 * t ≤ τ₀ / Λ ^ m := h2'
        have h3 : τ₀ / Λ ^ m ≤ τ₀ := div_le_self hτ₀0.le (one_le_pow₀ hΛ1.le)
        have h4 : τ₀ ≤ rmin := by rw [hτ₀, div_le_iff₀ hΛ0]; nlinarith
        linarith [hrmin b hb]
      set X : D.Letter → ℝ := fun c =>
        D.hRat a₀ Λ r ρ ζ v c (rotZ ζ (-((1 : ℕ) : ℤ)) w) (Λ ^ 1 * t) with hX
      have he := herr m t (by rw [show m + 2 = m + 1 + 1 by ring]; exact h1) h2
      have hrec : ∀ a, D.Active a₀ a →
          |D.hRat a₀ Λ r ρ ζ v a w t - ∑ c, D.wgt Λ r 1 a c * X c| ≤ c₁ * μ ^ (m + 1) := by
        intro a ha
        refine (hRat_rec hG ha 1 hw ht0 hdepth).trans ?_
        have hra := hG.perron.pos a ha
        have hq : 0 ≤ (t ^ modExp Λ ρ)⁻¹ * t :=
          mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg ht0.le _)) ht0.le
        rw [div_le_iff₀ hra]
        calc (((D.letterIter 1 a).length : ℝ) + 1) * (2 * K) * ((t ^ modExp Λ ρ)⁻¹ * t) ≤
              (Lm + 1) * (2 * K) * ((ρ * τ₀ / τ₀ ^ θ) * μ ^ (m + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hlen a]) (by positivity)) he hq
              (by positivity)
          _ = c₁ * μ ^ (m + 1) * rmin := by rw [hc₁def]; field_simp
          _ ≤ c₁ * μ ^ (m + 1) * r a := by
            have := hrmin a ha
            have : 0 ≤ c₁ * μ ^ (m + 1) := by positivity
            nlinarith
      obtain ⟨cM, hcM, hmax⟩ := (D.activeSet a₀).exists_max_image X hne
      obtain ⟨cm, hcm, hmin⟩ := (D.activeSet a₀).exists_min_image X hne
      have hcM' := D.mem_activeSet.1 hcM
      have hcm' := D.mem_activeSet.1 hcm
      have hM : ∀ c, D.Active a₀ c → X c ≤ X cM := fun c hc => hmax c (D.mem_activeSet.2 hc)
      have hm : ∀ c, D.Active a₀ c → X cm ≤ X c := fun c hc => hmin c (D.mem_activeSet.2 hc)
      have hosc : X cM - X cm ≤ B m := ihB cM cm hcM' hcm'
      refine ⟨fun a b ha hb => ?_, fun a ha => ?_⟩
      · have u1 := avg_le (W := D.wgt Λ r 1 a) (X := X) (wgt_nonneg hG ha 1)
          (fun c hc => wgt_passive hG 1 a hc) (sum_wgt hG ha 1) hM hcm'
          (wgt_one_ge hG ha hcm' (hrmin cm hcm') (hrmax a) hrmin0.le)
        have u2 := le_avg (W := D.wgt Λ r 1 b) (X := X) (wgt_nonneg hG hb 1)
          (fun c hc => wgt_passive hG 1 b hc) (sum_wgt hG hb 1) hm hcM'
          (wgt_one_ge hG hb hcM' (hrmin cM hcM') (hrmax b) hrmin0.le)
        have r1 := (abs_le.1 (hrec a ha)).2
        have r2 := (abs_le.1 (hrec b hb)).1
        have hd : 0 ≤ X cM - X cm := by linarith [hM cm hcm']
        have k1 : (1 - 2 * θ₀) * (X cM - X cm) ≤ (1 - δ) * (X cM - X cm) :=
          mul_le_mul_of_nonneg_right (by linarith) hd
        have k2 : (1 - δ) * (X cM - X cm) ≤ (1 - δ) * B m :=
          mul_le_mul_of_nonneg_left hosc (by linarith)
        show _ ≤ bandSeq B₀ (1 - δ) _ (m + 1)
        simp only [bandSeq]
        rw [← hBdef]
        nlinarith
      · have u1 := avg_le (W := D.wgt Λ r 1 a) (X := X) (θ₀ := 0) (wgt_nonneg hG ha 1)
          (fun c hc => wgt_passive hG 1 a hc) (sum_wgt hG ha 1) hM hcM'
          (wgt_nonneg hG ha 1 cM)
        have r1 := (abs_le.1 (hrec a ha)).2
        have := ihV cM hcM'
        show _ ≤ bandSeq B₀ 1 _ (m + 1)
        simp only [bandSeq]
        rw [← hVdef]
        linarith
  -- `B → 0`
  have hB0 : ∀ m, 0 ≤ B m := by
    intro m
    induction m with
    | zero => exact hB₀
    | succ m ih =>
      show 0 ≤ bandSeq B₀ (1 - δ) _ (m + 1)
      simp only [bandSeq]
      rw [← hBdef]
      have : 0 ≤ 1 - δ := by linarith
      positivity
  have hBt : Tendsto B atTop (𝓝 0) := by
    refine tendsto_zero_of_contract hδ0 hδ1 hB0 (ε := fun m => 2 * c₁ * μ ^ (m + 1))
      (fun m => le_of_eq rfl)
      ?_
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hμ1).comp
      (tendsto_add_atTop_nat 1)).const_mul (2 * c₁)
    simpa using this
  -- `V` is bounded
  have hVeq : ∀ m, V m = B₀ + c₁ * μ * (1 - μ ^ m) / (1 - μ) := by
    intro m
    induction m with
    | zero => simp [hVdef, bandSeq]
    | succ m ih =>
      show bandSeq B₀ 1 _ (m + 1) = _
      simp only [bandSeq]
      rw [← hVdef, ih]
      have : 1 - μ ≠ 0 := by linarith
      field_simp
      ring
  refine ⟨τ₀, B, V, B₀ + c₁ * μ / (1 - μ), hτ₀0, fun b hb => by rw [hΛτ]; exact hrmin b hb,
    hBt, fun m => ?_, hband⟩
  rw [hVeq m]
  have h1μ : 0 < 1 - μ := by linarith
  have hpow : 0 ≤ μ ^ m := pow_nonneg hμ0.le m
  have : c₁ * μ * (1 - μ ^ m) ≤ c₁ * μ := by
    have := mul_nonneg hc₁ hμ0.le
    nlinarith
  have := div_le_div_of_nonneg_right this h1μ.le
  linarith

/-- Paper, proof of Lemma d:local-modulus: "`H_z(t) − rℓH_z(t) → 0`, uniformly in `z`": the
ratios `h_{z,a}(t)` of all active letters agree up to `o(1)` as `t ↓ 0`, uniformly in
`z ∈ Z`. -/
theorem osc_small (hG : D.GraphData a₀ Λ r ρ ζ v C₀) :
    ∀ ε > 0, ∃ τ > 0, ∀ w ∈ orbitZ ζ, ∀ t, 0 < t → t < τ → ∀ a b, D.Active a₀ a →
      D.Active a₀ b → D.hRat a₀ Λ r ρ ζ v a w t - D.hRat a₀ Λ r ρ ζ v b w t ≤ ε := by
  intro ε hε
  obtain ⟨τ₀, B, V, U, hτ₀, -, hB, -, hband⟩ := ratio_bands hG
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hB) ε hε
  have hΛ1 := hG.perron.one_lt
  refine ⟨τ₀ / Λ ^ N, div_pos hτ₀ (pow_pos hG.pos_Λ N), fun w hw t ht0 ht a b ha hb => ?_⟩
  have htτ : t ≤ τ₀ := ht.le.trans (div_le_self hτ₀.le (one_le_pow₀ hΛ1.le))
  obtain ⟨m, hm1, hm2, hmN⟩ := exists_band hΛ1 ht0 htτ
  have hNm := hmN N ht
  have := (hband m w hw t hm1 hm2).1 a b ha hb
  have h2 := hN m hNm
  rw [Real.dist_eq, sub_zero] at h2
  linarith [le_abs_self (B m)]

/-- The ratios are uniformly bounded at small scales. -/
theorem hRat_bounded (hG : D.GraphData a₀ Λ r ρ ζ v C₀) :
    ∃ U τ : ℝ, 0 < τ ∧ (∀ b, D.Active a₀ b → Λ * τ ≤ r b) ∧
      ∀ w ∈ orbitZ ζ, ∀ t, 0 < t → t ≤ τ → ∀ a, D.Active a₀ a →
        D.hRat a₀ Λ r ρ ζ v a w t ≤ U := by
  obtain ⟨τ₀, B, V, U, hτ₀, hΛτ, -, hV, hband⟩ := ratio_bands hG
  refine ⟨U, τ₀, hτ₀, hΛτ, fun w hw t ht0 ht a ha => ?_⟩
  obtain ⟨m, hm1, hm2, -⟩ := exists_band hG.perron.one_lt ht0 ht
  exact ((hband m w hw t hm1 hm2).2 a ha).trans (hV m)

end Basic

end MorphicPresentation

end

end GelfondSarnak.Morphic
