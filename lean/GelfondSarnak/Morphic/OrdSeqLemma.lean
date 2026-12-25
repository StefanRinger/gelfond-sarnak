import GelfondSarnak.Morphic.OrdMiddle

/-!
# Ordered lists: the sequential lemma and its uniform forms

Paper, Appendix E, proof of Lemma `d:ordered-lists`: "take limits `a/b → α ∈ [0,1]`,
`b^d/s → L ∈ [0,∞]` … take `A_0/N → X ∈ [δ,1]`, `H/N → Y`". Every subsequence of a sequence of
placed ordered lists has a further subsequence along which these parameters (and the sign of `t`)
converge; the three cases `L = 0`, `L = ∞`, `0 < L < ∞` are `OrdSeq.tendsto_short`,
`OrdSeq.tendsto_long` and `OrdSeq.tendsto_middle`. Hence the phase sum is `o(H)` along the whole
sequence (`OrdSeq.tendsto_zero`), provided `H ≥ εN` (third alternative) or the lists are initial
(`a = 0`, first alternative, used with `H/s → ∞`).

The uniform forms: `ordList_eps` (third alternative) and `ordList_initial` (first alternative,
with a threshold `R s`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

variable {Q : MorphicPresentation}

/-- Paper, Appendix E, hypothesis of Lemma `d:ordered-lists` ("every fixed complete word … has
phase sum `o(L_i)` whenever `L_i/s → ∞`, uniformly in admissible placements"), for one word `v`
and a fixed `δ`. -/
def CWBound (Q : MorphicPresentation) (v : List Q.Letter) (δ : ℝ) : Prop :=
  ∀ (N : ℕ → ℕ) (t : ℕ → ℝ), ScaleSeq N t → ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ j in atTop, ∀ i : ℕ,
    R * ((N j : ℝ) / |t j|) ≤ (Q.tileW i v).length →
      PhaseBound (t j) δ (N j) (η * (Q.tileW i v).length) (Q.tileW i v)

namespace OrdSeq

variable {v : List Q.Letter} {δ : ℝ}

/-- The parameter vector `(e^d/(s+e^d), b/e, A/N, H/N, sign t)`. -/
def params (D : OrdSeq Q v δ) (d : ℕ) (n : ℕ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((D.e n : ℝ) ^ d / (D.s n + (D.e n : ℝ) ^ d), (D.b n : ℝ) / D.e n, D.A n / D.N n,
    D.H n / D.N n, D.t n / |D.t n|)

/-- The compact parameter box. -/
def box : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 2 ×ˢ Set.Icc 0 2 ×ˢ Set.Icc (-1) 1

theorem isCompact_box : IsCompact box :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))

theorem params_mem (D : OrdSeq Q v δ) (hδ : 0 < δ) (d : ℕ) :
    ∀ᶠ n in atTop, D.params d n ∈ box := by
  filter_upwards [D.eventually_K_pos, D.tendsto_s.eventually_gt_atTop 0, D.eventually_N_pos]
    with n hK hs hN
  have hN1 : (1 : ℝ) ≤ D.N n := by
    have : 0 < D.N n := by exact_mod_cast hN
    exact_mod_cast this
  have hA0 : 0 ≤ D.A n := le_trans (mul_nonneg hδ.le (Nat.cast_nonneg _)) (D.lo n)
  have hhi : D.A n + D.H n ≤ D.N n + 1 := D.hi n
  have hH0 := D.H_nonneg n
  have hed : 0 ≤ (D.e n : ℝ) ^ d := by positivity
  have hb : 0 ≤ (D.b n : ℝ) / D.e n := by positivity
  simp only [params, box, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨div_nonneg hed (by linarith), ?_⟩, ⟨hb, ?_⟩, ⟨div_nonneg hA0 (by linarith), ?_⟩,
    ⟨div_nonneg hH0 (by linarith), ?_⟩, ?_, ?_⟩
  · rw [div_le_one (by linarith)]; linarith
  · rcases Nat.eq_zero_or_pos (D.e n) with h0 | h0
    · rw [h0]; simp
    · have he : (0 : ℝ) < D.e n := by exact_mod_cast h0
      rw [div_le_one he]
      have : D.b n ≤ D.e n := by unfold e; omega
      exact_mod_cast this
  · rw [div_le_iff₀ hN]; linarith
  · rw [div_le_iff₀ hN]; linarith
  · have := abs_le.mp (show abs (D.t n / abs (D.t n)) ≤ 1 by
      rw [abs_div, abs_abs]; exact div_self_le_one _)
    exact this.1
  · have := abs_le.mp (show abs (D.t n / abs (D.t n)) ≤ 1 by
      rw [abs_div, abs_abs]; exact div_self_le_one _)
    exact this.2

/-- Along a subsequence on which the parameters converge, the phase sum is `o(H)`. -/
theorem tendsto_of_params (D : OrdSeq Q v δ) (hδ : 0 < δ) (hob : Q.OneBounded) {d : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hg : GrowthLim (fun i => ((Q.tileW i v).length : ℝ)) d 1 κ) {m : ℂ}
    (hm : Tendsto (fun i => (Q.tileW i v).sum / ((Q.tileW i v).length : ℂ)) atTop (𝓝 m))
    (hCS : FourierCS fun i => Q.tileW i v) (hCW : CWBound Q v δ)
    (hres : (∃ ε : ℝ, 0 < ε ∧ ∀ n, ε * D.N n ≤ D.H n) ∨ ∀ n, D.b n = 0)
    {P : ℝ × ℝ × ℝ × ℝ × ℝ} (hP : P ∈ box) (hlim : Tendsto (D.params d) atTop (𝓝 P)) :
    Tendsto (fun n => ‖D.S n‖ / D.H n) atTop (𝓝 0) := by
  obtain ⟨g, a, x, y, σ⟩ := P
  simp only [box, Set.mem_prod, Set.mem_Icc] at hP
  obtain ⟨⟨hg0, hg1⟩, ⟨ha0, ha1⟩, -, -, -⟩ := hP
  have hG : Tendsto (fun n => (D.e n : ℝ) ^ d / (D.s n + (D.e n : ℝ) ^ d)) atTop (𝓝 g) :=
    (continuous_fst.tendsto _).comp hlim
  have hA : Tendsto (fun n => (D.b n : ℝ) / D.e n) atTop (𝓝 a) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hX : Tendsto (fun n => D.A n / D.N n) atTop (𝓝 x) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hY : Tendsto (fun n => D.H n / D.N n) atTop (𝓝 y) :=
    ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto
      _).comp hlim
  have hSg : Tendsto (fun n => D.t n / |D.t n|) atTop (𝓝 σ) :=
    ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto
      _).comp hlim
  have hs := D.tendsto_s
  -- `e^d/s = g/(1-g)`
  have hratio : ∀ᶠ n in atTop, (D.e n : ℝ) ^ d / D.s n =
      ((D.e n : ℝ) ^ d / (D.s n + (D.e n : ℝ) ^ d)) /
        (1 - (D.e n : ℝ) ^ d / (D.s n + (D.e n : ℝ) ^ d)) := by
    filter_upwards [hs.eventually_gt_atTop 0] with n hsn
    have hsum : 0 < D.s n + (D.e n : ℝ) ^ d := by positivity
    have h1 : 1 - (D.e n : ℝ) ^ d / (D.s n + (D.e n : ℝ) ^ d) = D.s n / (D.s n + (D.e n : ℝ) ^ d) := by
      field_simp; ring
    rw [h1, div_div_div_cancel_right₀ hsum.ne']
  -- `d = 0` forces `g = 0`
  have hd0 : d = 0 → g = 0 := by
    intro hd
    subst hd
    have h1 : Tendsto (fun n => (D.e n : ℝ) ^ 0 / (D.s n + (D.e n : ℝ) ^ 0)) atTop (𝓝 0) := by
      simp only [pow_zero]
      exact (tendsto_atTop_add_const_right _ 1 hs).inv_tendsto_atTop.congr fun n => by
        rw [Pi.inv_apply, one_div]
    exact tendsto_nhds_unique hG h1
  rcases hg0.lt_or_eq with hgpos | hgzero
  · rcases hg1.lt_or_eq with hglt | hgone
    · -- `0 < L < ∞`
      have hd : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · exact absurd (hd0 h) hgpos.ne'
        · exact h
      -- the sign of `t`
      have hσmem : σ = 1 ∨ σ = -1 := by
        have hmem : ∀ᶠ n in atTop, D.t n / |D.t n| ∈ ({1, -1} : Set ℝ) := by
          filter_upwards [D.eventually_t_pos] with n ht
          rcases le_or_gt 0 (D.t n) with h | h
          · left; rw [abs_of_nonneg h]; exact div_self (by rw [abs_of_nonneg h] at ht; exact ht.ne')
          · right; rw [abs_of_neg h, div_neg, div_self h.ne]; exact Set.mem_singleton _
        have hcl : IsClosed ({1, -1} : Set ℝ) := (Set.finite_singleton _ |>.insert 1).isClosed
        exact hcl.mem_of_tendsto hSg hmem
      have hsign : ∀ᶠ n in atTop, D.t n = σ * |D.t n| := by
        have hev : ∀ᶠ n in atTop, D.t n / |D.t n| = σ := by
          filter_upwards [hSg.eventually (Metric.ball_mem_nhds σ one_pos), D.eventually_t_pos]
            with n hn ht
          rw [Real.dist_eq] at hn
          rcases le_or_gt 0 (D.t n) with h | h
          · have e1 : D.t n / |D.t n| = 1 := by
              rw [abs_of_nonneg h]; exact div_self (by rw [abs_of_nonneg h] at ht; exact ht.ne')
            rw [e1] at hn ⊢
            rcases hσmem with hσ | hσ
            · exact hσ.symm
            · rw [hσ] at hn; norm_num at hn
          · have e1 : D.t n / |D.t n| = -1 := by rw [abs_of_neg h, div_neg, div_self h.ne]
            rw [e1] at hn ⊢
            rcases hσmem with hσ | hσ
            · rw [hσ] at hn; norm_num at hn
            · exact hσ.symm
        filter_upwards [hev, D.eventually_t_pos] with n hn ht
        rw [← hn]; field_simp
      have hL : Tendsto (fun n => (D.e n : ℝ) ^ d / D.s n) atTop (𝓝 (g / (1 - g))) :=
        (hG.div (tendsto_const_nhds.sub hG) (by linarith)).congr' (hratio.mono fun n h => h.symm)
      set p : MidParams := ⟨D.dec, d, κ, g / (1 - g), a, x, y, σ⟩ with hp
      have hmid : D.Middle p := {
        dec := rfl
        hd := hd
        hκ := hκ
        hL := div_pos hgpos (by linarith)
        growth := hg
        lim_e := hL
        lim_b := hA
        lim_A := hX
        lim_H := hY
        sign := hsign
        hσ := by rcases hσmem with h | h <;> simp [p, h] }
      have hres' : p.α ≠ 1 ∨ 0 < p.Y := by
        rcases hres with ⟨ε, hε, hεH⟩ | hb
        · right
          show 0 < y
          refine lt_of_lt_of_le hε (ge_of_tendsto hY ?_)
          filter_upwards [D.eventually_N_pos] with n hN
          rw [le_div_iff₀ hN]; exact hεH n
        · left
          show a ≠ 1
          have : a = 0 := tendsto_nhds_unique hA (by simp [hb])
          rw [this]; norm_num
      exact tendsto_middle hδ hob hmid hCS hres'
    · -- `L = ∞`
      have hd : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · exact absurd (hd0 h) (by rw [hgone]; norm_num)
        · exact h
      subst hgone
      -- `s/e^d → 0`
      have hinv : Tendsto (fun n => D.s n / (D.e n : ℝ) ^ d) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (1 - (D.e n : ℝ) ^ d / (D.s n + (D.e n : ℝ) ^ d)) /
            ((D.e n : ℝ) ^ d / (D.s n + (D.e n : ℝ) ^ d))) atTop (𝓝 0) := by
          have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hG).div hG one_ne_zero
          rw [sub_self, zero_div] at h0
          exact h0
        refine h1.congr' ?_
        filter_upwards [hs.eventually_gt_atTop 0, hG.eventually (lt_mem_nhds
          (show (1 / 2 : ℝ) < 1 by norm_num))] with n hsn hgn
        have hed : 0 < (D.e n : ℝ) ^ d := by
          by_contra hle
          push Not at hle
          have : (D.e n : ℝ) ^ d = 0 := le_antisymm hle (by positivity)
          rw [this, zero_div] at hgn; norm_num at hgn
        have : 0 < D.s n + (D.e n : ℝ) ^ d := by positivity
        field_simp
        ring
      have hedpos : ∀ᶠ n in atTop, 0 < (D.e n : ℝ) ^ d := by
        filter_upwards [hG.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with n hgn
        by_contra hle
        push Not at hle
        have : (D.e n : ℝ) ^ d = 0 := le_antisymm hle (by positivity)
        rw [this, zero_div] at hgn; norm_num at hgn
      have hbig : Tendsto (fun n => (D.e n : ℝ) ^ d / D.s n) atTop atTop := by
        have h2 : Tendsto (fun n => D.s n / (D.e n : ℝ) ^ d) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hinv, by
            filter_upwards [hs.eventually_gt_atTop 0, hedpos] with n hsn hed
            exact div_pos hsn hed⟩
        refine h2.inv_tendsto_nhdsGT_zero.congr fun n => ?_
        simp only [Pi.inv_apply, inv_div]
      have hlow := low_mass_eventually (l := fun i => ((Q.tileW i v).length : ℝ))
        (fun i => Nat.cast_nonneg _) hd hκ hg D.eventually_K_pos hbig hs
      refine tendsto_long D hob (hCW D.N D.t D.scale) (fun R η hη => ?_)
      filter_upwards [hlow R η hη] with n hn
      rw [H_eq]
      exact hn
  · -- `L = 0`
    subst hgzero
    obtain ⟨C₀, hC₀, hCb⟩ := exists_growth_bound hκ.le hg
    have hed : Tendsto (fun n => (D.e n : ℝ) ^ d / D.s n) atTop (𝓝 0) := by
      have := (hG.div (tendsto_const_nhds.sub hG) (by norm_num : (1 : ℝ) - 0 ≠ 0))
      simp only [sub_zero, div_one] at this
      exact this.congr' (hratio.mono fun n h => h.symm)
    have hCs : Tendsto (fun n => C₀ / D.s n) atTop (𝓝 0) := hs.const_div_atTop C₀
    refine tendsto_short D hδ hob hm fun θ hθ => ?_
    have hsum : Tendsto (fun n => C₀ / D.s n + (κ + 1) * ((D.e n : ℝ) ^ d / D.s n)) atTop
        (𝓝 0) := by simpa using hCs.add (hed.const_mul (κ + 1))
    filter_upwards [hsum.eventually (Iic_mem_nhds hθ), hs.eventually_gt_atTop 0] with n hn hsn k hk
    have hik : ordIdx D.dec (D.b n) (D.K n) k ≤ D.e n := by
      have := (ordIdx_mem (dec := D.dec) (b := D.b n) hk).2; unfold e; omega
    have h1 := hCb _ _ hik
    have h2 : D.len n k ≤ C₀ + (κ + 1) * (D.e n : ℝ) ^ d := h1
    have h3 : C₀ / D.s n + (κ + 1) * ((D.e n : ℝ) ^ d / D.s n) =
        (C₀ + (κ + 1) * (D.e n : ℝ) ^ d) / D.s n := by ring
    rw [h3, div_le_iff₀ hsn] at hn
    linarith

/-- Paper, Appendix E, Lemma `d:ordered-lists`, sequential form: along any sequence of
admissibly placed ordered lists with `H/s → ∞` and either `H ≥ εN` or `a = 0`, the phase sum is
`o(H)`. -/
theorem tendsto_zero (D : OrdSeq Q v δ) (hδ : 0 < δ) (hob : Q.OneBounded) {d : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hg : GrowthLim (fun i => ((Q.tileW i v).length : ℝ)) d 1 κ) {m : ℂ}
    (hm : Tendsto (fun i => (Q.tileW i v).sum / ((Q.tileW i v).length : ℂ)) atTop (𝓝 m))
    (hCS : FourierCS fun i => Q.tileW i v) (hCW : CWBound Q v δ)
    (hres : (∃ ε : ℝ, 0 < ε ∧ ∀ n, ε * D.N n ≤ D.H n) ∨ ∀ n, D.b n = 0) :
    Tendsto (fun n => ‖D.S n‖ / D.H n) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  set D₁ := D.comp ns hns
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (D₁.params_mem hδ d)
  set D₂ := D₁.comp (· + n₀) (tendsto_add_atTop_nat n₀)
  obtain ⟨P, hP, φ, hφ, hlim⟩ := isCompact_box.tendsto_subseq
    (x := D₂.params d) fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  set D₃ := D₂.comp φ hφ.tendsto_atTop
  refine ⟨fun n => φ n + n₀, ?_⟩
  have hres₃ : (∃ ε : ℝ, 0 < ε ∧ ∀ n, ε * D₃.N n ≤ D₃.H n) ∨ ∀ n, D₃.b n = 0 := by
    rcases hres with ⟨ε, hε, h⟩ | h
    · exact Or.inl ⟨ε, hε, fun n => h _⟩
    · exact Or.inr fun n => h _
  exact tendsto_of_params D₃ hδ hob hκ hg hm hCS hCW hres₃ hP hlim

end OrdSeq

end

end GelfondSarnak.Morphic
