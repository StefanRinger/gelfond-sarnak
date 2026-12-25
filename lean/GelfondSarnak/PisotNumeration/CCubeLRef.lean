import GelfondSarnak.PisotNumeration.CCubeLCert

/-!
# The reference vertices of a progression (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "For each of its finitely many
progressions, prescribe the variables near `x_* + p(y₀), p(u), …, p(u)`. The vertex of weight `i`
is then near `x_* + p(y₀ + iu)`. The certificates for its color provide strict interior lower and
upper guards for both the original and changed words."

`ccubeL_ref`: for a progression `y₀ + iu`, `0 ≤ i ≤ J`, inside the open domain of the increment
`R = ccarryR β Δ`, and every lower bound for the scale, there are a scale `K'`, reference changes
`ref i = (J₀ + |w|, win(l_i), win(l'_i))` (guarded, shift `Δ/β^{J₀+K'}`, colour `R(y₀ + iu)`), a
chart point `ξ` and a radius `r₀ > 0` such that every point whose chart coordinate is within
`(J+1) r₀` of `ξ + physPoint(−iu/β^{K'+J₀})` carries the window `win(l_i)` in all its codings.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeL_exists_pow_gt (hβ : 1 < β) (X : ℝ) : ∃ n : ℕ, X < β ^ n :=
  pow_unbounded_of_one_lt X hβ

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeL_aux1 {x S p ε : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (hp : 1 ≤ p)
    (h : x < ε / (4 * (S + 1))) : x / p * S < ε / 4 := by
  have h1 : x / p ≤ x := div_le_self hx hp
  have h2 : x / p * S ≤ x * (S + 1) := by nlinarith [div_nonneg hx (by linarith : (0:ℝ) ≤ p)]
  have h3 : x * (S + 1) < ε / (4 * (S + 1)) * (S + 1) := mul_lt_mul_of_pos_right h (by linarith)
  have h4 : ε / (4 * (S + 1)) * (S + 1) = ε / 4 := by field_simp
  linarith

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeL_aux2 {ε J : ℝ} (hε : 0 ≤ ε) (hJ : 0 < J) (z : ℝ) :
    J * min (ε / (4 * J)) z ≤ ε / 4 := by
  calc J * min (ε / (4 * J)) z ≤ J * (ε / (4 * J)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hJ.le
    _ = ε / 4 := by field_simp

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeL_aux3 {C J g : ℝ} (hC : 0 ≤ C) (hJ : 0 < J) (hg : 0 < g) (z : ℝ) :
    C * (J * min z (g / (2 * (C + 1) * J))) < g := by
  have h1 : C * (J * min z (g / (2 * (C + 1) * J))) ≤ C * (J * (g / (2 * (C + 1) * J))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hJ.le) hC
  have h2 : C * (J * (g / (2 * (C + 1) * J))) = C / (2 * (C + 1)) * g := by field_simp
  have h3 : C / (2 * (C + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Paper: c:cube (reference windows of a progression). -/
theorem ccubeL_ref (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) (hε : 0 < ε) {Δ y₀ u : ℝ}
    {J : ℕ} (hdom : ∀ i : Fin (J + 1), y₀ + (i : ℕ) * u ∈ ccarryDom β Δ) (Kmin : ℕ) :
    ∃ (K' len : ℕ) (ref : Fin (J + 1) → ℕ × List ℕ × List ℕ) (ξ : Fin (dimP β) → ℝ) (r₀ : ℝ),
      Kmin ≤ K' ∧ 0 < r₀ ∧
      (∀ i, CCubeKChange β len (ref i) ∧ ccubeKDelta β (ref i) = Δ / β ^ (J₀ + K') ∧
        J₀ ≤ (ref i).1 ∧
        (((ref i).2.2.sum : ℕ) : ℤ) - ((ref i).2.1.sum : ℕ) = ccarryR β Δ (y₀ + (i : ℕ) * u)) ∧
      ∀ i : Fin (J + 1), ∀ (q : CTorV β) (m n : ℕ) (yy : Fin (dimP β) → ℝ),
        (∀ k, |yy k - (ξ k + physPoint β (-((i : ℕ) * u / β ^ (K' + J₀))) k)| < (J + 1) * r₀) →
        (ctorA β)^[m] q = ctorProj yy → m + len ≤ n →
        ∀ w ∈ ccubeWords n q, CCubeHas (m + (ref i).1) (ref i).2.1 w := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  -- certificates
  have hcert : ∀ i : Fin (J + 1), ∃ (t : ℝ) (A : ℤ) (l l' : List ℕ), Legal β l ∧ Legal β l' ∧
      t = hornerR β l * β ^ (A + (g0 β : ℤ)) ∧ t + Δ = hornerR β l' * β ^ (A + (g0 β : ℤ)) ∧
      t < y₀ + (i : ℕ) * u ∧ y₀ + (i : ℕ) * u < t + β ^ A := by
    intro i
    obtain ⟨r, t, A, l, l', hl, hl', ht, htΔ, h1, h2, -⟩ := hdom i
    exact ⟨t, A, l, l', hl, hl', ht, htΔ, h1, h2⟩
  choose t A l l' hl hl' ht htΔ hy1 hy2 using hcert
  set y : Fin (J + 1) → ℝ := fun i => y₀ + (i : ℕ) * u with hydef
  -- constants
  have ha : a ∈ ctorBox a ε := fun k => by simp [hε]
  obtain ⟨hρa0, hρa1⟩ := ccubeK_rem_lt_one hmark ha
  set ρa := ccubeKRem β J₀ c₀ a with hρa
  set Ss : ℝ := ∑ k : Fin (dimP β), |eta β k| with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun k _ => abs_nonneg _
  set Clip : ℝ := β ^ J₀ * (∑ k : Fin (dimP β), β ^ (k : ℕ)) with hClip
  have hClip0 : 0 ≤ Clip := by positivity
  set Y : ℝ := ∑ i, |y i| with hY
  have hYi : ∀ i, |y i| ≤ Y := fun i =>
    Finset.single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => abs_nonneg _
  set gap : Fin (J + 1) → ℝ := fun i => min (y i - t i) (t i + β ^ A i - y i) with hgap
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image gap Finset.univ_nonempty
  set gmin := gap i₀ with hgmin
  have hgmin0 : 0 < gmin := lt_min (by linarith [hy1 i₀]) (by linarith [hy2 i₀])
  have hgmin_le : ∀ i, gmin ≤ gap i := fun i => hi₀ i (Finset.mem_univ i)
  -- the context
  obtain ⟨nw, hnw⟩ := ccubeL_exists_pow_gt hβ (8 * (Ss + 1) / ε)
  set w := ccubeGreedy β nw ρa with hw
  have hwlen : w.length = nw := ccube_length_greedy nw ρa
  have hwleg : Legal β w := legalFrom_greedy hβ nw ρa 1 hρa0.le hρa1 le_rfl
  set ctx := hornerR β w / β ^ nw with hctx
  have hpre : hornerR β w + (betaMap β)^[nw] ρa = β ^ nw * ρa :=
    pre_add_iterate hβ0.le hρa0.le hρa1 nw
  have hpnw : 0 < β ^ nw := pow_pos hβ0 _
  have hctx1 : ctx ≤ ρa := by
    have : hornerR β w ≤ β ^ nw * ρa := by
      have h0 := (iterate_betaMap_mem (β := β) hρa0.le hρa1 nw).1
      linarith
    rw [hctx, div_le_iff₀ hpnw]; linarith
  have hctx2 : ρa - ctx < 1 / β ^ nw := by
    have h1 := (iterate_betaMap_mem (β := β) hρa0.le hρa1 nw).2
    rw [hctx, sub_div' (hpnw.ne'), div_lt_div_iff_of_pos_right hpnw]
    linarith
  -- the height
  set H₁ : ℕ := Finset.univ.sup fun i => ((A i + g0 β + (l i).length).toNat +
    (A i + g0 β + (l' i).length).toNat) with hH₁
  obtain ⟨H₂, hH₂⟩ := ccubeL_exists_pow_gt hβ (8 * (Y + 1) * (Ss + 1) / ε)
  set H := max (max H₁ H₂) Kmin with hH
  set K' := nw + g0 β + H with hK'
  have hHl : ∀ i, A i + g0 β + (l i).length ≤ H := by
    intro i
    have h1 : ((A i + g0 β + (l i).length).toNat + (A i + g0 β + (l' i).length).toNat) ≤ H₁ :=
      Finset.le_sup (f := fun i => ((A i + g0 β + (l i).length).toNat +
        (A i + g0 β + (l' i).length).toNat)) (Finset.mem_univ i)
    have h2 : H₁ ≤ H := le_trans (le_max_left _ _) (le_max_left _ _)
    have := Int.self_le_toNat (A i + g0 β + (l i).length)
    omega
  have hHl' : ∀ i, A i + g0 β + (l' i).length ≤ H := by
    intro i
    have h1 : ((A i + g0 β + (l i).length).toNat + (A i + g0 β + (l' i).length).toNat) ≤ H₁ :=
      Finset.le_sup (f := fun i => ((A i + g0 β + (l i).length).toNat +
        (A i + g0 β + (l' i).length).toNat)) (Finset.mem_univ i)
    have h2 : H₁ ≤ H := le_trans (le_max_left _ _) (le_max_left _ _)
    have := Int.self_le_toNat (A i + g0 β + (l' i).length)
    omega
  have hpK : 0 < β ^ K' := pow_pos hβ0 _
  have hK'H₂ : β ^ H₂ ≤ β ^ K' :=
    pow_le_pow_right₀ hβ.le (by omega)
  -- the window data
  set win : Fin (J + 1) → List ℕ := fun i => ccubeLWin β H (A i) (l i) with hwin
  set win' : Fin (J + 1) → List ℕ := fun i => ccubeLWin β H (A i) (l' i) with hwin'
  set len : ℕ := Finset.univ.sup fun i => J₀ + nw + (win i).length with hlen
  set ref : Fin (J + 1) → ℕ × List ℕ × List ℕ := fun i => (J₀ + nw, win i, win' i) with href
  set ρi : Fin (J + 1) → ℝ := fun i => ctx + y i / β ^ K' with hρi
  set ξ : Fin (dimP β) → ℝ := a + physPoint β (-((ρi 0 - ρa) / β ^ J₀)) with hξ
  have hξi : ∀ i : Fin (J + 1), ξ + physPoint β (-((i : ℕ) * u / β ^ (K' + J₀))) =
      a + physPoint β (-((ρi i - ρa) / β ^ J₀)) := by
    intro i
    rw [hξ, add_assoc, ccubeK_physPoint_add]
    congr 2
    simp only [hρi, hydef, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, pow_add]
    field_simp
    ring
  have hremi : ∀ i, ccubeKRem β J₀ c₀ (a + physPoint β (-((ρi i - ρa) / β ^ J₀))) = ρi i := by
    intro i
    rw [ccubeK_rem_add_physPoint]
    field_simp
    ring
  set r₀ : ℝ := min (ε / (4 * (J + 1))) (gmin / β ^ K' / (2 * (Clip + 1) * (J + 1))) with hr₀
  have hJ1 : (0 : ℝ) < J + 1 := by positivity
  have hr₀0 : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hKmin : Kmin ≤ K' := by
    have : Kmin ≤ H := le_max_right _ _
    omega
  refine ⟨K', len, ref, ξ, r₀, hKmin, hr₀0, ?_, ?_⟩
  · intro i
    obtain ⟨hlen', hdelta⟩ := ccubeL_win_delta (J₀ := J₀) hβ (hHl i) (hHl' i) (ht i) (htΔ i) w
    refine ⟨⟨ccubeL_win_guarded hβ (hl i) H (A i), ccubeL_win_guarded hβ (hl' i) H (A i),
      hlen', ?_⟩, ?_, by simp [href], ?_⟩
    · exact Finset.le_sup (f := fun i => J₀ + nw + (win i).length) (Finset.mem_univ i)
    · rw [hwlen] at hdelta; exact hdelta
    · exact ccubeL_win_colour hP (hl i) (hl' i) (ht i) (htΔ i) (hy1 i) (hy2 i)
  · intro i q m n yy hyy hqy hmn
    set zi := a + physPoint β (-((ρi i - ρa) / β ^ J₀)) with hzi
    replace hyy : ∀ k, |yy k - zi k| < (J + 1) * r₀ := by
      intro k
      have := hyy k
      rwa [show ξ k + physPoint β (-((i : ℕ) * u / β ^ (K' + J₀))) k =
        (ξ + physPoint β (-((i : ℕ) * u / β ^ (K' + J₀)))) k from rfl, hξi i] at this
    have hpJ : 1 ≤ β ^ J₀ := one_le_pow₀ hβ.le
    -- closeness of the chart point to `a`
    have hρdist : |ρi i - ρa| < ε / (4 * (Ss + 1)) := by
      have e1 : |ρi i - ρa| ≤ (ρa - ctx) + |y i| / β ^ K' := by
        simp only [hρi]
        rw [show ctx + y i / β ^ K' - ρa = -(ρa - ctx) + y i / β ^ K' by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (by linarith), abs_div, abs_of_pos hpK]
      have e2 : 1 / β ^ nw < ε / (8 * (Ss + 1)) := by
        rw [div_lt_div_iff₀ hpnw (by positivity)]
        rw [div_lt_iff₀ hε] at hnw
        linarith
      have e3 : |y i| / β ^ K' < ε / (8 * (Ss + 1)) := by
        rw [div_lt_div_iff₀ hpK (by positivity)]
        rw [div_lt_iff₀ hε] at hH₂
        have : (Y + 1) * (8 * (Ss + 1)) ≤ ε * β ^ K' := by nlinarith
        nlinarith [hYi i]
      have : ε / (8 * (Ss + 1)) + ε / (8 * (Ss + 1)) = ε / (4 * (Ss + 1)) := by
        field_simp; ring
      linarith
    have hzibox : ∀ k, |zi k - a k| < ε / 4 := by
      intro k
      simp only [hzi, Pi.add_apply, add_sub_cancel_left]
      refine (ccubeL_physPoint_abs _ k).trans_lt ?_
      rw [abs_neg, abs_div, abs_of_pos (pow_pos hβ0 _)]
      exact ccubeL_aux1 (abs_nonneg _) hSs0 hpJ hρdist
    have hr₀1 : (J + 1) * r₀ ≤ ε / 4 := ccubeL_aux2 hε.le hJ1 _
    have hr₀2 : Clip * ((J + 1) * r₀) < gmin / β ^ K' :=
      ccubeL_aux3 (C := Clip) (J := (J : ℝ) + 1) (g := gmin / β ^ K') hClip0 hJ1
        (div_pos hgmin0 hpK) (ε / (4 * (J + 1)))
    have hyybox : yy ∈ ctorBox a ε := by
      intro k
      have h1 := hyy k
      have h2 := hzibox k
      calc |yy k - a k| ≤ |yy k - zi k| + |zi k - a k| := by
            rw [show yy k - a k = (yy k - zi k) + (zi k - a k) by ring]; exact abs_add_le _ _
        _ < ε := by linarith only [h1, h2, hr₀1, hε]
    have hlip := ccubeL_rem_lip hP J₀ c₀ yy zi (r := (J + 1) * r₀) (fun k => (hyy k).le)
    have hz : ccubeKRem β J₀ c₀ zi = ρi i := hremi i
    rw [hz] at hlip
    have hlo := ccubeL_win_lo hβ (hHl i) w
    have hhi := ccubeL_win_hi hβ (hHl i) w
    rw [hwlen, ← hctx, ← hK', ← ht i] at hlo hhi
    have hgi := hgmin_le i
    have hgi1 : gmin ≤ y i - t i := le_trans hgi (min_le_left _ _)
    have hgi2 : gmin ≤ t i + β ^ A i - y i := le_trans hgi (min_le_right _ _)
    have hu : Legal β (w ++ win i) := by
      unfold Legal
      rw [legalFrom_append]
      exact ⟨hwleg, (ccube_guarded_cap hP (ccubeL_win_guarded hβ (hl i) H (A i))
        (capAfter_mem_caps (one_mem_caps β) hwleg)).1⟩
    have hcap : capAfter β 1 (w ++ win i) = 1 := by
      rw [capAfter_append]
      exact (ccube_guarded_cap hP (ccubeL_win_guarded hβ (hl i) H (A i))
        (capAfter_mem_caps (one_mem_caps β) hwleg)).2
    have hdiv1 : gmin / β ^ K' ≤ (y i - t i) / β ^ K' := div_le_div_of_nonneg_right hgi1 hpK.le
    have hdiv2 : gmin / β ^ K' ≤ (t i + β ^ A i - y i) / β ^ K' :=
      div_le_div_of_nonneg_right hgi2 hpK.le
    have hρi_def : ρi i = ctx + y i / β ^ K' := rfl
    have h0 : hornerR β (w ++ win i) / β ^ (w ++ win i).length < ccubeKRem β J₀ c₀ yy := by
      rw [hlo]
      have : ctx + t i / β ^ K' = ρi i - (y i - t i) / β ^ K' := by rw [hρi_def]; ring
      rw [this]
      have := (abs_le.1 hlip).1
      linarith
    have h1 : ccubeKRem β J₀ c₀ yy < (hornerR β (w ++ win i) + 1) / β ^ (w ++ win i).length := by
      rw [hhi]
      have : ctx + (t i + β ^ A i) / β ^ K' = ρi i + (t i + β ^ A i - y i) / β ^ K' := by
        rw [hρi_def]; ring
      rw [this]
      have := (abs_le.1 hlip).2
      linarith
    have hn : m + J₀ + (w ++ win i).length ≤ n := by
      have : J₀ + nw + (win i).length ≤ len :=
        Finset.le_sup (f := fun i => J₀ + nw + (win i).length) (Finset.mem_univ i)
      rw [List.length_append, hwlen]; omega
    intro x hx
    have := ccubeL_has_right (ccubeL_marker_reads hP hmark hyybox hqy hu hcap h0 h1 hn x hx)
    rw [hwlen, add_assoc] at this
    exact this

end GelfondSarnak.PisotNumeration
