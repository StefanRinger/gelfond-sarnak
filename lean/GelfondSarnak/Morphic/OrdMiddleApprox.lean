import GelfondSarnak.Morphic.OrdShortLong

/-!
# Ordered lists, case `0 < L < ∞`: uniform approximation by the limiting profiles

Paper, Appendix E, proof of Lemma `d:ordered-lists`, case `0 < L < ∞`: "take
`A_0/N → X ∈ [δ,1]`, `H/N → Y` … The eventual polynomial formula and uniform partial Riemann
sums give `l_{i_k}/s = B(k/K) + o(1)` and `A_k/N = E(k/K) + o(1)` uniformly, with
`H/(Ks) → ∫_0^1 B`. … For `Θ_k = t log A_k`, Taylor's formula gives
`Θ_{k+1} - Θ_k = ε B(k/K)/E(k/K) + o(1) =: ω(k/K) + o(1)`."

The limit data are bundled in `MidParams`; the hypotheses on a sequence of placed lists in
`OrdSeq.Middle`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- `|a^d - b^d| ≤ d |a - b|` on `[0, 1]`. -/
theorem abs_pow_sub_pow_le_unit {a b : ℝ} (d : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) : |a ^ d - b ^ d| ≤ d * |a - b| := by
  refine (abs_pow_sub_pow_le a b d).trans ?_
  have hm : max |a| |b| ≤ 1 :=
    max_le (by rw [abs_of_nonneg ha]; exact ha1) (by rw [abs_of_nonneg hb]; exact hb1)
  have : max |a| |b| ^ (d - 1) ≤ 1 := pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hm
  have h0 : 0 ≤ |a - b| * d := by positivity
  calc |a - b| * d * max |a| |b| ^ (d - 1) ≤ |a - b| * d * 1 := mul_le_mul_of_nonneg_left this h0
    _ = d * |a - b| := by ring

/-- The limit data of case `0 < L < ∞`. -/
structure MidParams where
  dec : Bool
  d : ℕ
  κ : ℝ
  L : ℝ
  α : ℝ
  X : ℝ
  Y : ℝ
  σ : ℝ

namespace MidParams

variable (p : MidParams)

/-- `z(u) = z₀ + z₁ u`. -/
def z0 : ℝ := if p.dec then 1 else p.α
def z1 : ℝ := if p.dec then p.α - 1 else 1 - p.α

/-- `B(u) = c L z(u)^d`. -/
def B (u : ℝ) : ℝ := profB (p.κ * p.L) p.z0 p.z1 p.d u

/-- `∫_0^1 B`. -/
def β : ℝ := ∫ u in (0 : ℝ)..1, p.B u

/-- `Z = Y / ∫_0^1 B`, the limit of `sK/N`. -/
def Z : ℝ := p.Y / p.β

/-- `E(u) = X + Z ∫_0^u B`. -/
def E (u : ℝ) : ℝ := profE (p.κ * p.L) p.z0 p.z1 p.d p.X p.Z u

/-- `ω(u) = σ B(u) / E(u)`. -/
def ω (u : ℝ) : ℝ := profW p.σ (p.κ * p.L) p.z0 p.z1 p.d p.X p.Z u

theorem z_eq (u : ℝ) :
    p.z0 + p.z1 * u = (if p.dec then 1 - (1 - p.α) * u else p.α + (1 - p.α) * u) := by
  unfold z0 z1; cases p.dec <;> simp <;> ring

variable {p}

theorem z_mem (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ p.z0 + p.z1 * u ∧ p.z0 + p.z1 * u ≤ 1 := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [z_eq]
  cases p.dec <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith

theorem z_pos (hα0 : 0 ≤ p.α) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < p.z0 + p.z1 * u := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [z_eq]
  cases p.dec <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith

theorem z0_nonneg (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1) : 0 ≤ p.z0 := by
  have := (z_mem hα0 hα1 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)).1
  simpa using this

theorem z01_nonneg (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1) : 0 ≤ p.z0 + p.z1 := by
  have := (z_mem hα0 hα1 (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)).1
  simpa using this

theorem continuous_B : Continuous p.B := continuous_profB _ _ _ _

theorem B_nonneg (hκ : 0 < p.κ) (hL : 0 < p.L) (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ p.B u :=
  profB_nonneg _ (by positivity) (z_mem hα0 hα1 hu).1

theorem B_le (hκ : 0 < p.κ) (hL : 0 < p.L) (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : p.B u ≤ p.κ * p.L := by
  unfold B profB
  have h := z_mem hα0 hα1 hu
  have : (p.z0 + p.z1 * u) ^ p.d ≤ 1 := pow_le_one₀ h.1 h.2
  have h0 : 0 < p.κ * p.L := by positivity
  nlinarith

theorem β_pos (hκ : 0 < p.κ) (hL : 0 < p.L) (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1) : 0 < p.β := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (p.continuous_B.intervalIntegrable 0 1) (fun u hu => ?_) one_pos
  unfold B profB
  have := z_pos hα0 hu
  positivity

theorem integral_B_mem (hκ : 0 < p.κ) (hL : 0 < p.L) (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∫ r in (0 : ℝ)..u, p.B r ∧ ∫ r in (0 : ℝ)..u, p.B r ≤ p.β := by
  constructor
  · exact intervalIntegral.integral_nonneg hu.1 fun r hr =>
      B_nonneg hκ hL hα0 hα1 ⟨hr.1, hr.2.trans hu.2⟩
  · refine intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 ?_
      (p.continuous_B.intervalIntegrable 0 1)
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall ?_)
    intro r hr
    exact B_nonneg hκ hL hα0 hα1 ⟨hr.1.le, hr.2⟩

theorem E_ge (hκ : 0 < p.κ) (hL : 0 < p.L) (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1) (hY : 0 ≤ p.Y)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : p.X ≤ p.E u :=
  le_profE _ (by positivity) (z0_nonneg hα0 hα1) (z01_nonneg hα0 hα1) _
    (div_nonneg hY (β_pos hκ hL hα0 hα1).le) hu

theorem E_eq (u : ℝ) : p.E u = p.X + p.Z * ∫ r in (0 : ℝ)..u, p.B r := rfl

theorem ω_eq (u : ℝ) : p.ω u = p.σ * p.B u / p.E u := rfl

theorem continuousOn_ω (hκ : 0 < p.κ) (hL : 0 < p.L) (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1)
    (hY : 0 ≤ p.Y) (hX : 0 < p.X) : ContinuousOn p.ω (Set.Icc 0 1) :=
  continuousOn_profW _ _ _ _ _ _ _ fun u hu => hX.trans_le (E_ge hκ hL hα0 hα1 hY hu)

/-- Paper: "The resonance equation `ω(u) ∈ 2πℤ` holds on only a finite set." -/
theorem finite_res (hd : 1 ≤ p.d) (hκ : 0 < p.κ) (hL : 0 < p.L) (hσ : p.σ ≠ 0) (hX : 0 < p.X)
    (hα0 : 0 ≤ p.α) (hα1 : p.α ≤ 1) (hY : 0 ≤ p.Y) (hres : p.α ≠ 1 ∨ 0 < p.Y) (n : ℤ) :
    {u ∈ Set.Icc (0 : ℝ) 1 | p.ω u = 2 * Real.pi * n}.Finite := by
  refine finite_resonance hd (by positivity) hσ
    (fun u hu => hX.trans_le (E_ge hκ hL hα0 hα1 hY hu)) ?_ n
  rcases hres with h | h
  · left
    unfold z1
    cases p.dec
    · simp only [Bool.false_eq_true, ↓reduceIte]; intro h'; exact h (by linarith)
    · simp only [↓reduceIte]; intro h'; exact h (by linarith)
  · by_cases h1 : p.α = 1
    · right
      refine ⟨?_, div_pos h (β_pos hκ hL hα0 hα1)⟩
      unfold z0
      cases p.dec <;> simp [h1]
    · left
      unfold z1
      cases p.dec
      · simp only [Bool.false_eq_true, ↓reduceIte]; intro h'; exact h1 (by linarith)
      · simp only [↓reduceIte]; intro h'; exact h1 (by linarith)

end MidParams

namespace OrdSeq

variable {Q : MorphicPresentation} {v : List Q.Letter} {δ : ℝ} (D : OrdSeq Q v δ)

/-- The hypotheses of the case `0 < L < ∞` along a sequence: `e^d/s → L`, `b/e → α`,
`A/N → X`, `H/N → Y`, and `t` has eventually the sign `σ`. -/
structure Middle (p : MidParams) : Prop where
  dec : D.dec = p.dec
  hd : 1 ≤ p.d
  hκ : 0 < p.κ
  hL : 0 < p.L
  growth : GrowthLim (fun i => ((Q.tileW i v).length : ℝ)) p.d 1 p.κ
  lim_e : Tendsto (fun n => (D.e n : ℝ) ^ p.d / D.s n) atTop (𝓝 p.L)
  lim_b : Tendsto (fun n => (D.b n : ℝ) / D.e n) atTop (𝓝 p.α)
  lim_A : Tendsto (fun n => D.A n / D.N n) atTop (𝓝 p.X)
  lim_H : Tendsto (fun n => D.H n / D.N n) atTop (𝓝 p.Y)
  sign : ∀ᶠ n in atTop, D.t n = p.σ * |D.t n|
  hσ : |p.σ| = 1

variable {D} {p : MidParams}

theorem len_nonneg (n k : ℕ) : 0 ≤ D.len n k := by unfold len; positivity

theorem tendsto_e (h : D.Middle p) : Tendsto D.e atTop atTop := by
  refine tendsto_nat_of_pow (d := p.d) (by have := h.hd; omega) ?_
  have hL2 : ∀ᶠ n in atTop, p.L / 2 ≤ (D.e n : ℝ) ^ p.d / D.s n :=
    h.lim_e.eventually (Ici_mem_nhds (by linarith [h.hL]))
  have h2 : Tendsto (fun n => p.L / 2 * D.s n) atTop atTop :=
    D.tendsto_s.const_mul_atTop (by linarith [h.hL])
  refine tendsto_atTop_mono' atTop ?_ h2
  filter_upwards [hL2, D.tendsto_s.eventually_gt_atTop 0] with n h1 h3
  rwa [le_div_iff₀ h3] at h1

theorem α_mem (h : D.Middle p) : 0 ≤ p.α ∧ p.α ≤ 1 := by
  have hmem : ∀ᶠ n in atTop, (D.b n : ℝ) / D.e n ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [D.eventually_K_pos, (tendsto_e h).eventually_ge_atTop 1] with n hK he
    have he0 : (0 : ℝ) < D.e n := by exact_mod_cast he
    refine ⟨by positivity, (div_le_one he0).mpr ?_⟩
    have : D.b n ≤ D.e n := by unfold e; omega
    exact_mod_cast this
  exact isClosed_Icc.mem_of_tendsto h.lim_b hmem

theorem X_ge (hδ : 0 < δ) (h : D.Middle p) : δ ≤ p.X := by
  refine ge_of_tendsto h.lim_A ?_
  filter_upwards [D.eventually_N_pos] with n hN
  rw [le_div_iff₀ hN]
  exact D.lo n

theorem Y_nonneg (h : D.Middle p) : 0 ≤ p.Y :=
  ge_of_tendsto h.lim_H (Eventually.of_forall fun n => div_nonneg (D.H_nonneg n) (Nat.cast_nonneg _))

/-- Paper: "`l_{i_k}/s = B(k/K) + o(1)` uniformly". -/
theorem len_approx (h : D.Middle p) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k < D.K n,
    |D.len n k / D.s n - p.B (k / D.K n)| ≤ ε := by
  intro ε hε
  obtain ⟨hα0, hα1⟩ := α_mem h
  have hd := h.hd
  have hκ := h.hκ
  have hL := h.hL
  have hd0 : (0 : ℝ) < p.d := by exact_mod_cast (show 0 < p.d by omega)
  set ε₁ := ε / (3 * (p.L + 1)) with hε₁
  set εz := ε / (3 * (p.κ * p.d * (p.L + 1))) with hεz
  set εL := min 1 (ε / (3 * p.κ)) with hεL
  have hε₁0 : 0 < ε₁ := by positivity
  have hεz0 : 0 < εz := by positivity
  have hεL0 : 0 < εL := lt_min one_pos (by positivity)
  have hU := growthLim_uniform hd h.growth ε₁ hε₁0
  have he := tendsto_e h
  have hinv : Tendsto (fun n => 1 / (D.e n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp he
  filter_upwards [he.eventually hU, he.eventually_ge_atTop 1, D.eventually_K_pos,
    h.lim_b.eventually (Metric.closedBall_mem_nhds p.α (show 0 < εz / 4 by positivity)),
    hinv.eventually (Iic_mem_nhds (show 0 < εz / 2 by positivity)),
    h.lim_e.eventually (Metric.closedBall_mem_nhds p.L hεL0),
    D.tendsto_s.eventually_gt_atTop 0] with n hUn he1 hK hb hinvn hen hs
  intro k hk
  rw [Real.dist_eq] at hb hen
  set i := ordIdx D.dec (D.b n) (D.K n) k with hi
  have hie : i ≤ D.e n := by
    have := (ordIdx_mem (dec := D.dec) (b := D.b n) hk).2; unfold e; omega
  set E : ℝ := (D.e n : ℝ) with hE
  have hE0 : 0 < E := by rw [hE]; exact_mod_cast he1
  have hEd : 0 < E ^ p.d := pow_pos hE0 _
  set a := ((Q.tileW i v).length : ℝ) / E ^ p.d with ha
  set r := E ^ p.d / D.s n with hr
  set w := (i : ℝ) / E with hw
  set z := p.z0 + p.z1 * ((k : ℝ) / D.K n) with hz
  have hK0 : (0 : ℝ) < D.K n := by exact_mod_cast hK
  have hkK : (k : ℝ) / D.K n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hK0).mpr (by exact_mod_cast hk.le)⟩
  have hzm := MidParams.z_mem hα0 hα1 hkK
  have hwm : 0 ≤ w ∧ w ≤ 1 :=
    ⟨by positivity, (div_le_one hE0).mpr (by rw [hE]; exact_mod_cast hie)⟩
  have hlen : D.len n k / D.s n = a * r := by
    show ((Q.tileW i v).length : ℝ) / D.s n = _
    rw [ha, hr]; field_simp
  have hB : p.B ((k : ℝ) / D.K n) = p.κ * p.L * z ^ p.d := rfl
  have hwz : |w - z| ≤ εz := by
    have h1 := abs_ordIdx_sub_le D.dec hK he1 hk p.α
    have hz' : z = (if D.dec then 1 - (1 - p.α) * ((k : ℝ) / D.K n) else
        p.α + (1 - p.α) * ((k : ℝ) / D.K n)) := by rw [hz, MidParams.z_eq, h.dec]
    rw [← hz'] at h1
    have : |w - z| ≤ 2 * |(D.b n : ℝ) / E - p.α| + 1 / E := by
      rw [hw, hz]; exact h1
    linarith
  have hr1 : r ≤ p.L + 1 := by
    have := (abs_le.mp hen).2
    have : εL ≤ 1 := min_le_left _ _
    linarith
  have hr0 : 0 ≤ r := by positivity
  have hpow := abs_pow_sub_pow_le_unit p.d hwm.1 hwm.2 hzm.1 hzm.2
  have hzd : z ^ p.d ≤ 1 := pow_le_one₀ hzm.1 hzm.2
  have hzd0 : 0 ≤ z ^ p.d := pow_nonneg hzm.1 _
  have hUi := hUn i hie
  rw [hlen, hB]
  have hsplit : a * r - p.κ * p.L * z ^ p.d =
      (a - p.κ * w ^ p.d) * r + p.κ * (w ^ p.d - z ^ p.d) * r + p.κ * z ^ p.d * (r - p.L) := by
    ring
  rw [hsplit]
  have t1 : |(a - p.κ * w ^ p.d) * r| ≤ ε₁ * (p.L + 1) := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul hUi hr1 hr0 hε₁0.le
  have t2 : |p.κ * (w ^ p.d - z ^ p.d) * r| ≤ p.κ * (p.d * εz) * (p.L + 1) := by
    rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg hr0]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hpow.trans ?_) hκ.le) hr1 hr0 (by positivity)
    exact mul_le_mul_of_nonneg_left hwz (by positivity)
  have t3 : |p.κ * z ^ p.d * (r - p.L)| ≤ p.κ * (ε / (3 * p.κ)) := by
    rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg hzd0]
    have h1 : |r - p.L| ≤ ε / (3 * p.κ) := hen.trans (min_le_right _ _)
    calc p.κ * z ^ p.d * |r - p.L| ≤ p.κ * 1 * (ε / (3 * p.κ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hzd hκ.le) h1 (abs_nonneg _) (by positivity)
      _ = p.κ * (ε / (3 * p.κ)) := by ring
  have e1 : ε₁ * (p.L + 1) = ε / 3 := by rw [hε₁]; field_simp
  have e2 : p.κ * (p.d * εz) * (p.L + 1) = ε / 3 := by rw [hεz]; field_simp
  have e3 : p.κ * (ε / (3 * p.κ)) = ε / 3 := by field_simp
  calc |(a - p.κ * w ^ p.d) * r + p.κ * (w ^ p.d - z ^ p.d) * r + p.κ * z ^ p.d * (r - p.L)|
      ≤ |(a - p.κ * w ^ p.d) * r| + |p.κ * (w ^ p.d - z ^ p.d) * r| +
          |p.κ * z ^ p.d * (r - p.L)| := abs_add_three _ _ _
    _ ≤ ε := by linarith

theorem len_le (h : D.Middle p) : ∀ᶠ n in atTop, ∀ k < D.K n,
    D.len n k ≤ (p.κ * p.L + 1) * D.s n := by
  obtain ⟨hα0, hα1⟩ := α_mem h
  filter_upwards [len_approx h 1 one_pos, D.tendsto_s.eventually_gt_atTop 0, D.eventually_K_pos]
    with n h1 hs hK k hk
  have hK0 : (0 : ℝ) < D.K n := by exact_mod_cast hK
  have hkK : (k : ℝ) / D.K n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hK0).mpr (by exact_mod_cast hk.le)⟩
  have h2 := (abs_le.mp (h1 k hk)).2
  have h3 := MidParams.B_le h.hκ h.hL hα0 hα1 hkK
  have : D.len n k / D.s n ≤ p.κ * p.L + 1 := by linarith
  rwa [div_le_iff₀ hs] at this

theorem tendsto_K (h : D.Middle p) : Tendsto D.K atTop atTop := by
  have hc : 0 < p.κ * p.L + 1 := by have := h.hκ; have := h.hL; positivity
  have h1 : Tendsto (fun n => D.H n / D.s n / (p.κ * p.L + 1)) atTop atTop :=
    D.big.atTop_div_const hc
  have h2 : Tendsto (fun n => (D.K n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [len_le h, D.tendsto_s.eventually_gt_atTop 0] with n hl hs
    rw [div_div, div_le_iff₀ (by positivity), H_eq_len]
    calc ∑ k ∈ range (D.K n), D.len n k ≤ ∑ k ∈ range (D.K n), (p.κ * p.L + 1) * D.s n :=
          sum_le_sum fun k hk => hl k (mem_range.mp hk)
      _ = (D.K n : ℝ) * (D.s n * (p.κ * p.L + 1)) := by rw [sum_const, card_range]; ring
  exact tendsto_natCast_atTop_iff.mp h2

/-- Paper: "uniform partial Riemann sums". -/
theorem partial_approx (h : D.Middle p) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ D.K n,
    |(∑ k' ∈ range k, D.len n k' / D.s n) / D.K n - ∫ u in (0 : ℝ)..(k / D.K n), p.B u| ≤ ε := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := riemann_partial p.continuous_B.continuousOn (ε / 2) (half_pos hε)
  filter_upwards [len_approx h (ε / 2) (half_pos hε), (tendsto_K h).eventually_ge_atTop K₀,
    D.eventually_K_pos] with n h1 h2 hK k hk
  have hK0 : (0 : ℝ) < D.K n := by exact_mod_cast hK
  have h3 := hK₀ (D.K n) h2 k hk
  have h4 : |(∑ k' ∈ range k, D.len n k' / D.s n) / D.K n -
      (∑ k' ∈ range k, p.B (k' / D.K n)) / D.K n| ≤ ε / 2 := by
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k' ∈ range k, |D.len n k' / D.s n - p.B (k' / D.K n)| ≤ ∑ k' ∈ range k, ε / 2 :=
          sum_le_sum fun k' hk' => h1 k' (by have := mem_range.mp hk'; omega)
      _ = k * (ε / 2) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ε / 2 * D.K n := by
          have : (k : ℝ) ≤ D.K n := by exact_mod_cast hk
          nlinarith
  calc _ ≤ |(∑ k' ∈ range k, D.len n k' / D.s n) / D.K n -
        (∑ k' ∈ range k, p.B (k' / D.K n)) / D.K n| +
        |(∑ k' ∈ range k, p.B (k' / D.K n)) / D.K n - ∫ u in (0 : ℝ)..(k / D.K n), p.B u| :=
        abs_sub_le _ _ _
    _ ≤ ε := by linarith

/-- Paper: "`H/(Ks) → ∫_0^1 B`", written as `sK/N → Y / ∫_0^1 B`. -/
theorem tendsto_sK (h : D.Middle p) :
    Tendsto (fun n => D.s n * D.K n / D.N n) atTop (𝓝 p.Z) := by
  obtain ⟨hα0, hα1⟩ := α_mem h
  have hβ := MidParams.β_pos h.hκ h.hL hα0 hα1
  have hR : Tendsto (fun n => (∑ k ∈ range (D.K n), D.len n k / D.s n) / D.K n) atTop
      (𝓝 p.β) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((partial_approx h (ε / 2) (half_pos hε)).and
      D.eventually_K_pos)
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨h1, hK⟩ := hn₀ n hn
    have h2 := h1 (D.K n) le_rfl
    have hK0 : (D.K n : ℝ) ≠ 0 := by exact_mod_cast (show D.K n ≠ 0 by omega)
    rw [div_self hK0] at h2
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h2 (half_lt_self hε)
  have hlim := h.lim_H.div hR hβ.ne'
  refine hlim.congr' ?_
  filter_upwards [D.eventually_K_pos, D.tendsto_s.eventually_gt_atTop 0, D.eventually_N_pos,
    D.tendsto_H.eventually_gt_atTop 0] with n hK hs hN hH
  have hK0 : (0 : ℝ) < D.K n := by exact_mod_cast hK
  rw [H_eq_len] at hH
  show D.H n / D.N n / ((∑ k ∈ range (D.K n), D.len n k / D.s n) / D.K n) = _
  rw [H_eq_len, ← sum_div]
  field_simp

end OrdSeq

end

end GelfondSarnak.Morphic
