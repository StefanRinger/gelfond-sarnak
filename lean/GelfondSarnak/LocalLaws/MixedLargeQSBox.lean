import GelfondSarnak.LocalLaws.MixedLargeQSHyp

/-!
# Mixed character bounds, case Q: the local representation in one box

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, "These replacements
and exclusions are made before adaptive translations" (as in the proof of
`c:ostrowski-sampling`): given the weighted translation with step `B₀D₀u` and the tests of case Q
on the data measure of the retained points of a box `[A₀, A₀ + L)`, the normalized sum of the
actual summands has the local representation `MixedCharLocalRepQ` with error
`e₀ + 2 #(grid-bad or smoothing-bad points)/Y + W_max #(high-word changes)/Y`.

* `mixedQCS`: the shape constants of case Q (two families, `C₀ = 0`, `c_grid = 1/2`,
  `L_b = L_* + 1`, `υ ≤ 1/20`, slope bound one);
* `mixedQGt_congr`, `mixedQGz_eq_low`, `mixedQGz_smooth`: the smoothed lower functions;
* `mixedQ_box_rep`: the representation in one box (both types).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- The shape constants of case Q: the root exponent `0 < υ ≤ 1/20`, slope bound one, two
families (ordinary and Zeckendorf), `C₀ = 0`, the band constant `C_A`, `c_grid = 1/2`,
`L_b = L_* + 1`. -/
def mixedQCS (υ : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 20) (CA Lstar : ℝ) (hCA : 0 ≤ CA)
    (hL : 0 < Lstar + 1) : MixedShapeConsts where
  υ := υ
  υ_pos := hυ.1
  υ_le := by linarith [hυ.2]
  slopeBound := 1
  C₁ := 0
  nfam := 2
  C₀ := 0
  C₀_nonneg := le_rfl
  CA := CA
  CA_nonneg := hCA
  cgrid := 1 / 2
  cgrid_pos := by norm_num
  Lb := Lstar + 1
  Lb_pos := hL

/-! ## Monotonicity and the empty representation -/

theorem mixedQ_rep_mono {sh : MixedQShape} {ε N : ℝ} {k : ℕ} {α Y : ℝ} {G : ℕ → ℂ}
    {J : Finset ℕ} {err err' : ℝ} (h : MixedCharLocalRepQ sh ε N k α Y G J err)
    (hle : err ≤ err') : MixedCharLocalRepQ sh ε N k α Y G J err' := by
  obtain ⟨fr, hfr, data, hd, tw, htw, f, hf, Gz, hGz, term, hterm, hb⟩ := h
  exact ⟨fr, hfr, data, hd, tw, htw, f, hf, Gz, hGz, term, hterm, hb.trans hle⟩

/-- Short intervals: the empty data measure, error `#J/Y`. -/
theorem mixedQ_rep_empty {sh : MixedQShape} {ε N : ℝ} {k : ℕ} {α Y : ℝ} {G : ℕ → ℂ}
    {J : Finset ℕ} (fr : MixedFrame sh.ng sh.cs.nfam)
    (hfr : MixedFrameOK fr N (mixedQRadix sh.q ε N : ℝ) ε sh.cs.C₀ sh.cs.CA sh.cs.cgrid
      sh.cs.Lb)
    (hmB : 0 ≤ sh.massBound) (hsl : 0 ≤ sh.cs.slopeBound) (Gz : Fin sh.ng → ℝ → ℂ)
    (hGz : MixedQZeckSmooth sh.s N Gz) (hY : 0 < Y) (hG : ∀ n, ‖G n‖ ≤ 1) :
    MixedCharLocalRepQ sh ε N k α Y G J (J.card / Y) := by
  refine ⟨fr, hfr, mixedQEmpty sh, mixedQ_hyp_empty sh fr ε N hmB hsl, fun ι => Fin.elim0 ι,
    fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, Gz, hGz,
    fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, ?_⟩
  have h0 : ∀ (F : Fin (mixedQEmpty sh).count → ℂ), ∑ ι, F ι = 0 := fun F =>
    Finset.sum_eq_zero fun ι _ => Fin.elim0 ι
  rw [h0, sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc Y⁻¹ * ‖∑ y ∈ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hG y))
          (by positivity)
    _ = J.card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp

section smooth

variable {sh : MixedQShape} (pp : MixedQSPoly sh) (θ α : ℝ) (D : Polynomial ℝ) (Lstar ε N : ℝ)
  (Jz : ℕ)

/-- The grid version depends on the lower Zeckendorf functions only at the values `R_i(z)`. -/
theorem mixedQGt_congr {Gz Gz' : Fin sh.ng → ℝ → ℂ}
    (hne : Nonempty (MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N) (mixedQnZ sh.q sh.s Lstar ε N)))
    (z : ℤ) (h : ∀ i, Gz i (mixedQVR pp i z) = Gz' i (mixedQVR pp i z)) :
    mixedQGt pp θ α D Lstar ε N Jz Gz hne z = mixedQGt pp θ α D Lstar ε N Jz Gz' hne z := by
  unfold mixedQGt mixedQLower
  simp only [h]

/-- Off the smoothing-bad points the smoothed lower functions are the exact ones. -/
theorem mixedQGz_eq_low (hS : MixedQZSmoothStatement) {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (z : ℤ) (hz : ¬ mixedQSmoothBad pp ε N ρ z) (i : Fin sh.ng) :
    mixedQGz θ ε N ρ i (mixedQVR pp i z) = mixedQGz0 θ ε N i (mixedQVR pp i z) := by
  unfold mixedQGz mixedQGz0
  refine (hS _ _ ρ hρ hρ4).2.2.2 _ fun u hu => ?_
  by_contra hc
  push Not at hc
  exact hz ⟨i, u, hu, hc⟩

/-- The smoothed lower functions of radius `ρ ≥ N^{-A_*}/2` satisfy `MixedQZeckSmooth`. -/
theorem mixedQGz_smooth (hS : MixedQZSmoothStatement) {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hρN : ρ⁻¹ ≤ 2 * N ^ mixedAstar sh.s) :
    MixedQZeckSmooth sh.s N (mixedQGz (sh := sh) θ ε N ρ) := by
  intro i
  obtain ⟨h1, h2, h3, -⟩ := hS (ccharSign i * θ) (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N)) ρ
    hρ hρ4
  refine ⟨mixedQZSmooth (ccharSign i * θ) (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N)) ρ, h1, h2,
    fun x x' => (h3 x x').trans (mul_le_mul_of_nonneg_right hρN (abs_nonneg _)), fun v => rfl⟩

end smooth

/-! ## One box -/

open Classical in
set_option maxHeartbeats 1000000 in
/-- Paper: `cllt:mixed-translation`, case Q (as in `c:ostrowski-sampling`): one box. Given the
weighted translation of every bounded summand, the tests of case Q on the data measure of the
retained points, natural values `R_i(z) < Q^J` on the box and the shift bound
`N² + B₀D₀UT ≤ Z`, the actual summands have the local representation with error
`e₀ + 2 #(grid-bad or smoothing-bad)/Y + W_max #(high-word changes within Z)/Y`. -/
theorem mixedQ_box_rep {s : ℕ} {hs : 1 ≤ s} {q : ℕ} {hq : 2 ≤ q} {ng : ℕ} {hng : ng = 1 ∨ ng = 2}
    {υ : ℝ} {hυ : 0 < υ ∧ υ ≤ 1 / 20} {CA Lstar : ℝ} {hCA : 0 ≤ CA} {hL : 0 < Lstar + 1}
    (pp : MixedQSPoly (mixedQShapeOf s hs q hq ng hng (mixedQCS υ hυ CA Lstar hCA hL)))
    (θ α : ℝ) (D : Polynomial ℝ) (k : ℕ) (hD : D.natDegree ≤ k) {ε N Y : ℝ} (hY : 0 < Y)
    (Jz : ℕ) (hidx : MixedQIdxOK q s Lstar ε N Jz)
    (hne : Nonempty (MixedQLab ng (mixedQnO q s Lstar ε N) (mixedQnZ q s Lstar ε N)))
    (hfr : MixedFrameOK (mixedQFrame ng q s Lstar ε N hne) N (mixedQRadix q ε N : ℝ) ε 0 CA
      (1 / 2) (Lstar + 1))
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hHyp : MixedLocalHypQ (mixedQShapeOf s hs q hq ng hng (mixedQCS υ hυ CA Lstar hCA hL))
      (mixedQFrame ng q s Lstar ε N hne) ε N
      (mixedQDataOf pp (csmp3Jg A₀ L bad) U Y hY.le w hw))
    {e₀ : ℝ}
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (mixedQT q ε N) (pp.B₀ * pp.D₀) (w (A₀ + n)) F
            (A₀ + n)‖ ≤ e₀)
    (hS : MixedQZSmoothStatement) {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hρN : ρ⁻¹ ≤ 2 * N ^ mixedAstar s)
    (hVN : ∀ n < L, ∀ i, ((mixedQVN pp i (A₀ + n) : ℕ) : ℝ) = mixedQVR pp i ((A₀ + n : ℤ) : ℝ))
    (hcov : ∀ n < L, ∀ i, ((mixedQVN pp i (A₀ + n) : ℕ) : ℤ) <
      (mixedQRadix q ε N : ℤ) ^ mixedQJtop q Lstar ε N)
    (Z : ℕ) (hZ : ∀ u : ℕ, u ≤ U → ∀ x : ℕ, x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, t ≤ mixedQT q ε N →
      x + pp.B₀ * pp.D₀ * u * t ≤ Z)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat = mixedQAct pp θ α D (A₀ + n)) :
    MixedCharLocalRepQ (mixedQShapeOf s hs q hq ng hng (mixedQCS υ hυ CA Lstar hCA hL)) ε N k α Y
      G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * ((((Finset.range L).filter (fun n : ℕ =>
          mixedQGridBad pp Lstar ε N Jz (A₀ + n))).card : ℝ) +
        (((Finset.range L).filter (fun n : ℕ => mixedQSmoothBad pp ε N ρ (A₀ + n))).card : ℝ)) /
          Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ =>
          mixedQTermChange pp (mixedQZh q ε N Jz) Z (A₀ + n))).card : ℝ) / Y) := by
  set Gz := mixedQGz (sh := mixedQShapeOf s hs q hq ng hng (mixedQCS υ hυ CA Lstar hCA hL)) θ ε N
    ρ with hGzd
  set Gt : ℤ → ℂ := mixedQGt pp θ α D Lstar ε N Jz Gz hne with hGtd
  have hGzn : ∀ i v, ‖Gz i v‖ ≤ 1 := fun i v => by
    simp only [hGzd, mixedQGz]
    exact (hS _ _ ρ hρ hρ4).2.1 _
  have hGt : ∀ z, ‖Gt z‖ ≤ 1 := fun z => mixedQGt_norm pp θ α D Lstar ε N Jz hGzn hne z
  set E : Finset ℤ := ((Finset.range L).filter (fun n : ℕ =>
    mixedQTermChange pp (mixedQZh q ε N Jz) Z (A₀ + n))).image (fun n : ℕ => A₀ + n) with hE
  have hEmem : ∀ n : ℕ, (A₀ + (n : ℤ) ∈ E) ↔ (n < L ∧
      mixedQTermChange pp (mixedQZh q ε N Jz) Z (A₀ + n)) := by
    intro n
    rw [hE, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, hmn⟩
      have : m = n := by omega
      subst this
      exact (Finset.mem_filter.mp hm).imp (fun h => Finset.mem_range.mp h) id
    · rintro ⟨hn, hc⟩
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hc⟩, rfl⟩
  have hrep := mixedQ_rep_core (k := k) (α := α) hY.le pp (mixedQFrame ng q s Lstar ε N hne) hfr
    A₀ hA₀ L bad E U w hw hWmax hHyp Gt hGt (htr Gt hGt)
    (fun y => mixedQTerm pp θ ε N Jz y) (fun y => mixedQTerm_norm pp θ ε N Jz y)
    (fun y u => csmp4Twist D ccharSign (fun i => (pp.mm i : ℝ)) (y : ℝ)
      ((pp.B₀ * pp.D₀ * u : ℕ) : ℝ))
    (fun y u => (csmp4_twist_degree _ _ _ _ _).trans hD)
    (mixedQFup (sh := mixedQShapeOf s hs q hq ng hng (mixedQCS υ hυ CA Lstar hCA hL)) θ α Lstar ε N
      Jz)
    (mixedQFup_ok (sh := mixedQShapeOf s hs q hq ng hng (mixedQCS υ hυ CA Lstar hCA hL)) θ α Lstar ε N
      Jz hne) Gz
    (mixedQGz_smooth (sh := mixedQShapeOf s hs q hq ng hng (mixedQCS υ hυ CA Lstar hCA hL)) θ ε N hS
      hρ hρ4 hρN)
    (fun y hy hyE u hu1 huU x hx1 hxN t ht1 htT => by
      obtain ⟨n, hn, -, rfl⟩ := csmp3Jg_mem hy
      have hnE : ¬ mixedQTermChange pp (mixedQZh q ε N Jz) Z (A₀ + n) := fun hc =>
        hyE ((hEmem n).mpr ⟨hn, hc⟩)
      have e1 : A₀ + (n : ℤ) + (x : ℤ) + ((pp.B₀ * pp.D₀ : ℕ) : ℤ) * (u : ℤ) * (t : ℤ) =
          A₀ + (n : ℤ) + (x : ℤ) + ((pp.B₀ * pp.D₀ * u : ℕ) : ℤ) * (t : ℤ) := by
        push_cast; ring
      rw [e1]
      refine mixedQ_Gt_factor pp θ α D Lstar ε N Jz Gz hne (A₀ + n) x t (pp.B₀ * pp.D₀ * u)
        (fun i => ?_)
      have e2 : A₀ + (n : ℤ) + (x : ℤ) + ((pp.B₀ * pp.D₀ * u : ℕ) : ℤ) * (t : ℤ) =
          A₀ + (n : ℤ) + ((x + pp.B₀ * pp.D₀ * u * t : ℕ) : ℤ) := by
        push_cast; ring
      rw [e2]
      exact mixedQ_high_const pp (mixedQZh q ε N Jz) Z (A₀ + n) hnE _
        (hZ u huU x hxN t htT) i)
    G hG
  -- the error terms
  refine mixedQ_rep_mono hrep ?_
  have hY0 : 0 < Y := hY
  have hcardE : (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) =
      (((Finset.range L).filter (fun n : ℕ =>
        mixedQTermChange pp (mixedQZh q ε N Jz) Z (A₀ + n))).card : ℝ) := by
    congr 2
    refine Finset.filter_congr fun n hn => ?_
    rw [hEmem n]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp hn, h⟩⟩
  rw [hcardE]
  have hsub : (Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n)) ⊆
      (Finset.range L).filter (fun n : ℕ => mixedQGridBad pp Lstar ε N Jz (A₀ + n)) ∪
        (Finset.range L).filter (fun n : ℕ => mixedQSmoothBad pp ε N ρ (A₀ + n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnL, hne'⟩ := hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hc
    push Not at hc
    have hg : ¬ mixedQGridBad pp Lstar ε N Jz (A₀ + n) := fun h => (hc.1 hnL) h
    have hsm : ¬ mixedQSmoothBad pp ε N ρ (A₀ + n) := fun h => (hc.2 hnL) h
    apply hne'
    have hnL' := Finset.mem_range.mp hnL
    rw [hGact n hnL', hGtd, mixedQGt_congr pp θ α D Lstar ε N Jz hne (A₀ + n)
      (fun i => mixedQGz_eq_low pp θ ε N hS hρ hρ4 (A₀ + n) hsm i)]
    refine (mixedQ_Gt0_eq_act pp θ α D Lstar ε N Jz hidx hne (A₀ + n) (hVN n hnL')
      (hcov n hnL') fun i k hk hin => hg ⟨i, k, hk, hin⟩).symm
  have hc1 : (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) ≤
      (((Finset.range L).filter (fun n : ℕ => mixedQGridBad pp Lstar ε N Jz (A₀ + n))).card : ℝ) +
        (((Finset.range L).filter (fun n : ℕ => mixedQSmoothBad pp ε N ρ (A₀ + n))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have : 2 * (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) /
      Y ≤ 2 * ((((Finset.range L).filter (fun n : ℕ =>
          mixedQGridBad pp Lstar ε N Jz (A₀ + n))).card : ℝ) +
        (((Finset.range L).filter (fun n : ℕ => mixedQSmoothBad pp ε N ρ (A₀ + n))).card : ℝ)) /
          Y := by
    gcongr
  linarith

end GelfondSarnak.LocalLaws
