import GelfondSarnak.Pisot.LowerMain

/-!
# A vanishing lower-boundary proportion (Appendix E, Lemma `d:low-boundary`)

For a fixed slope `a` and a fixed finite set of cuts `𝒟`, the lower remainder `r₀(an + b)` is
`ε`-close to `𝒟` only on a proportion of the inputs that tends to zero with `ε`, uniformly in the
shift `b`.

The proof follows the paper: a low marker (Lemma `c:marker`, here `marker'`) passes at one of
finitely many trial levels except on a small proportion (`trials_fail`); at the passed level
`h` the remainder `r_{h−J₀}(an+b)` is the chart remainder of the trial point, and
`r₀ = T^{h−J₀}(r_{h−J₀})` is affine with slope `β^{h−J₀}` on each greedy cylinder of depth
`h − J₀`, so closeness of `r₀` to `𝒟` forces the chart remainder near a fixed finite cut set
(`lowCuts`). The ray-torus count `class_visits_le'` bounds these visits on each residue class.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset GelfondSarnak.Automata

noncomputable section

variable {β : ℝ}

/-- The values of the greedy digit prefixes of length `m`. -/
def wordVals (β : ℝ) (m : ℕ) : Finset ℝ :=
  (univ : Finset (Fin m → Fin (⌊β⌋₊ + 1))).image fun w => hornerR β (List.ofFn fun k => (w k : ℕ))

theorem pre_mem_wordVals (hβ : 0 ≤ β) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    pre β m s ∈ wordVals β m := by
  refine Finset.mem_image.2 ⟨fun k => ⟨dg β s k, Nat.lt_succ_of_le (dg_le hβ hs0 hs1 k)⟩,
    Finset.mem_univ _, ?_⟩
  unfold pre
  congr 1
  apply List.ext_getElem <;> simp

/-- The cut points of depth `m` for the cut set `𝒟`: the points `(w + d)/β^m` with `w` a prefix
value of length `m` and `d ∈ 𝒟`. -/
def lowCuts (β : ℝ) (Dc : Finset ℝ) (m : ℕ) : Finset ℝ :=
  (wordVals β m ×ˢ Dc).image fun p => (p.1 + p.2) / β ^ m

/-- `T^m s` is `ε`-close to `d ∈ 𝒟` only if `s` is `ε`-close to a cut point of depth `m`
(indeed `εβ^{−m}`-close). -/
theorem near_lowCuts (hβ : 1 < β) (Dc : Finset ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (m : ℕ)
    {d ε : ℝ} (hd : d ∈ Dc) (hε : |(betaMap β)^[m] s - d| < ε) :
    ∃ q ∈ lowCuts β Dc m, |s - q| < ε := by
  have hβ0 : 0 < β := by linarith
  have hpm : 0 < β ^ m := pow_pos hβ0 _
  have h1 : 1 ≤ β ^ m := one_le_pow₀ hβ.le
  refine ⟨(pre β m s + d) / β ^ m, Finset.mem_image.2 ⟨(pre β m s, d),
    Finset.mem_product.2 ⟨pre_mem_wordVals hβ0.le hs0 hs1 m, hd⟩, rfl⟩, ?_⟩
  have e := pre_add_iterate hβ0.le hs0 hs1 m
  have h2 : s - (pre β m s + d) / β ^ m = ((betaMap β)^[m] s - d) / β ^ m := by
    rw [eq_div_iff hpm.ne', sub_mul, div_mul_cancel₀ _ hpm.ne']
    linarith
  rw [h2, abs_div, abs_of_pos hpm, div_lt_iff₀ hpm]
  have := abs_nonneg ((betaMap β)^[m] s - d)
  nlinarith

/-- `r₀ = T^m(r_m)`. -/
theorem rh_zero_eq_iterate (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    rh β x 0 = (betaMap β)^[m] (rh β x m) := by
  have h := rh_sub hβ hx (le_refl m)
  rwa [Nat.sub_self] at h

variable [Fact (IsIntegral ℤ β)]

/-- With `D = 1`: if the marker determines `Y_{h−J₀}(x)` from the box vector, the remainder
`r_{h−J₀}(x)` is the chart remainder of `p_h(x)`. -/
theorem rh_eq_chartRem_one (hβ0 : 0 < β) {x : ℝ} {h J₀ : ℕ} (hJh : J₀ ≤ h)
    (P : Fin (dimP β) → ℝ) (t : ℝ)
    (hY : Yh β x (h - J₀) = β ^ J₀ *
      (t - ∑ k, (boxVec 1 P (physPoint β (-(x / β ^ h))) k : ℝ) * β ^ (k : ℕ))) :
    rh β x (h - J₀) = chartRem β 1 P J₀ t (physPoint β (-(x / β ^ h))) := by
  set y := physPoint β (-(x / β ^ h)) with hy
  set c := boxVec 1 P y with hc
  unfold rh chartRem
  rw [hY]
  have e : phys β (fun k => ((1 : ℕ) : ℝ) * y k - (c k : ℝ)) =
      phys β y - ∑ k, (c k : ℝ) * β ^ (k : ℕ) := by
    unfold phys; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [e, hy, phys_physPoint]
  have hp : β ^ h = β ^ (h - J₀) * β ^ J₀ := by rw [← pow_add, Nat.sub_add_cancel hJh]
  have hx : x / β ^ (h - J₀) = β ^ J₀ * (x / β ^ h) := by
    rw [hp]; field_simp
  rw [hx]
  ring


set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, Appendix E, Lemma `d:low-boundary` (a vanishing lower-boundary proportion): for a
fixed positive integer `a` and a finite set of cuts `𝒟`, for every `η > 0` there is `ε > 0` such
that for all large `N` and all shifts `b ≥ 0` at most `ηN` inputs `n < N` have
`dist(r₀(an + b), 𝒟) < ε`. (This is the paper's `lim_{ε↓0} limsup_N sup_b = 0`; the count is
monotone in `ε`.) -/
theorem lowBoundary (hW : WeakFiniteness) (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    {a : ℕ} (ha : 0 < a) (Dc : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ b : ℕ,
      (((range N).filter fun n : ℕ =>
        ∃ d ∈ Dc, |rh β ((a * n + b : ℕ) : ℝ) 0 - d| < ε).card : ℝ) ≤ η * N := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  -- the marker
  obtain ⟨cmin, hcmin, hcle⟩ := exists_cmin hP
  set v : ℝ := cmin / 4 with hvdef
  have hv0 : 0 < v := by positivity
  have hvc : ∀ c ∈ caps β, 2 * v < c := fun c hc => by
    have := hcle c hc; rw [hvdef]; linarith
  obtain ⟨J₀, t, εm, -, hεm, -, hmk⟩ := marker' hW hP v hv0 hvc v hv0
  set P := physPoint β (-(t + v / β ^ J₀)) with hPdef
  set ε0 : ℝ := min εm (1 / 8) with hε0def
  have hε00 : 0 < ε0 := lt_min hεm (by norm_num)
  have hε08 : ε0 ≤ 1 / 8 := min_le_right _ _
  have hε0m : ε0 ≤ εm := min_le_left _ _
  set Sβ : ℝ := ∑ k : Fin (dimP β), β ^ (k : ℕ) with hSβ
  have hSβ0 : 0 < Sβ :=
    Finset.sum_pos (fun k _ => pow_pos hβ0 _) ⟨⟨0, dimP_pos⟩, Finset.mem_univ _⟩
  have hpJ : 0 < β ^ J₀ := pow_pos hβ0 _
  -- the trial levels
  obtain ⟨T, g0, H0, htf⟩ := trials_fail hβ (a := (a : ℝ)) (by exact_mod_cast ha) P hε00
    (by linarith) (show (0 : ℝ) < η / 3 by positivity)
  obtain ⟨H1, hH1⟩ := exists_level_irr hP hint
  set Hs := H0 + H1 + J₀ with hHs
  set lev : Fin T → ℕ := fun i => Hs + (i : ℕ) * g0 with hlev
  have hgap : ∀ i j : Fin T, i < j → lev i + g0 ≤ lev j := by
    intro i j hij
    simp only [hlev]
    have : (i : ℕ) + 1 ≤ j := hij
    nlinarith
  have hlevHs : ∀ i, Hs ≤ lev i := fun i => Nat.le_add_right _ _
  obtain ⟨N0₁, hN0₁⟩ := htf lev hgap (fun i => le_trans (by omega) (hlevHs i))
  -- the ray data
  obtain ⟨Mm, V, hM, hV⟩ := rayDirection_levels (β := β) 1 lev
  have hrow : ∀ x : Fin T × Fin (dimP β), ∃ p, V x.1 (succI p) x.2 ≠ 0 := fun x =>
    ray_rows_nonzero hP hint hH1 Nat.one_pos lev (fun i => le_trans (by omega) (hlevHs i)) hM hV
      x.1 x.2
  choose prow hprow using hrow
  set pcol : Fin T → Fin (dimP β - 1) := fun i => prow (i, ⟨0, dimP_pos⟩) with hpcoldef
  have hpcol : ∀ i, phys β (fun k => (V i (succI (pcol i)) k : ℝ)) ≠ 0 := by
    intro i hzero
    have h0 := int_coords_eq_zero (fun k => V i (succI (pcol i)) k) (by
      unfold phys at hzero; exact hzero)
    exact hprow (i, ⟨0, dimP_pos⟩) (congrFun h0 ⟨0, dimP_pos⟩)
  -- the cut sets
  set Cs : Fin T → Finset ℝ := fun i => lowCuts β Dc (lev i - J₀) with hCsdef
  set Lsum : ℝ := ∑ x : Fin T × Fin (dimP β), ∑ p, |(V x.1 (succI p) x.2 : ℝ)| with hLsumdef
  have hLsum0 : 0 ≤ Lsum := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => abs_nonneg _
  have hLsum : ∀ x : Fin T × Fin (dimP β), ∑ p, |(V x.1 (succI p) x.2 : ℝ)| ≤ Lsum := fun x =>
    Finset.single_le_sum (f := fun x : Fin T × Fin (dimP β) => ∑ p, |(V x.1 (succI p) x.2 : ℝ)|)
      (fun _ _ => by positivity) (Finset.mem_univ x)
  set c1 := gridC1 1 V prow pcol Cs with hc1def
  set c2 := gridC2 1 V prow pcol Cs with hc2def
  have hc1 : 0 ≤ c1 := gridC1_nonneg _ _ _ _ _ hβ0
  have hc2 : 0 ≤ c2 := gridC2_nonneg _ _ _ _ _
  -- the radius
  set ρ : ℝ := min (1 / 8) (η / (24 * (c1 + 1))) with hρdef
  have hρ0 : 0 < ρ := lt_min (by norm_num) (div_pos hη (by linarith))
  have hDρ : ((1 : ℕ) : ℝ) * ρ ≤ 1 / 8 := by
    rw [Nat.cast_one, one_mul]; exact min_le_left _ _
  have hρc1 : ρ * c1 ≤ η / 24 := by
    have h1 : ρ ≤ η / (24 * (c1 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  set ρ' : ℝ := ρ / (2 * (Lsum + 1)) with hρ'def
  have hρ'0 : 0 < ρ' := div_pos hρ0 (by linarith)
  have hρρ' : Lsum * ρ' < ρ := by
    rw [hρ'def, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  -- the Fejér degree and the grid
  set nX : ℝ := (Fintype.card (Fin (dimP β - 1)) : ℝ) with hnX
  have hnX0 : 0 ≤ nX := Nat.cast_nonneg _
  have hρ'2 : 0 < 4 * ρ' ^ 2 := mul_pos (by norm_num) (pow_pos hρ'0 2)
  obtain ⟨Kf, hτ1, -⟩ := exists_fejer_degree (div_nonneg hnX0 hρ'2.le) (le_refl (0 : ℝ)) hη
  have hτe : nX / (4 * (Kf + 1) * ρ' ^ 2) = nX / (4 * ρ' ^ 2) / (Kf + 1) := by
    have hK1 : (0 : ℝ) < Kf + 1 := by have : (0 : ℝ) ≤ Kf := Nat.cast_nonneg _; linarith
    field_simp
  rw [← hτe] at hτ1
  obtain ⟨Gf, hGf⟩ := exists_nat_gt ((Kf : ℝ) + 24 * (c2 + 1) / η)
  have h24 : 0 ≤ 24 * (c2 + 1) / η := div_nonneg (by linarith) hη.le
  have hKG : Kf < Gf := by
    have : (Kf : ℝ) < Gf := by linarith
    exact_mod_cast this
  have hGf0 : (0 : ℝ) < Gf := by exact_mod_cast (show 0 < Gf by omega)
  have hc2G : c2 / Gf ≤ η / 24 := by
    rw [div_le_iff₀ hGf0]
    have hK0 : (0 : ℝ) ≤ Kf := Nat.cast_nonneg _
    have h1 : 24 * (c2 + 1) / η ≤ Gf := by linarith
    rw [div_le_iff₀ hη] at h1
    nlinarith
  set θp := thetaP (β := β) a with hθp
  set Cr := Cres Kf θp with hCr
  obtain ⟨N0₂, hN0₂⟩ := exists_nat_gt ((Mm * (η / 6) + 2 * Mm * |Cr|) * 2 / η)
  set δ : ℝ := β ^ J₀ * (((1 : ℕ) : ℝ) * ρ * Sβ) with hδdef
  have hδ0 : 0 < δ := by
    rw [hδdef, Nat.cast_one, one_mul]; positivity
  refine ⟨δ, hδ0, max N0₁ N0₂, fun N hN b => ?_⟩
  have hN1 : N0₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N0₂ ≤ N := le_trans (le_max_right _ _) hN
  set E1 := (range N).filter (fun n : ℕ =>
    ∀ i, ∃ j, ε0 ≤ dZ (-(((a : ℝ) * n + (b : ℝ)) / β ^ lev i) * eta β j - P j)) with hE1
  set E2 := (range N).filter (fun n : ℕ =>
    e2Bad 1 P ε0 J₀ t Cs ρ δ (trialPt β 1 lev a b n)) with hE2
  -- the bad inputs lie in `E1 ∪ E2`
  have hsub : ((range N).filter fun n : ℕ =>
      ∃ d ∈ Dc, |rh β ((a * n + b : ℕ) : ℝ) 0 - d| < δ) ⊆ E1 ∪ E2 := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnr, d, hd, hdist⟩ := hn
    by_cases h1 : n ∈ E1
    · exact Finset.mem_union_left _ h1
    refine Finset.mem_union_right _ ?_
    rw [hE1, Finset.mem_filter] at h1
    push Not at h1
    obtain ⟨i, hi⟩ := h1 hnr
    refine Finset.mem_filter.2 ⟨hnr, Or.inr ⟨i,
      (boxTest_trialPt hβ Nat.one_pos lev a b n P ε0 i).2 hi, ?_⟩⟩
    set x : ℝ := ((a * n + b : ℕ) : ℝ) with hx
    have hx0 : 0 ≤ x := Nat.cast_nonneg _
    set y := physPoint β (-(x / β ^ lev i)) with hy
    have hrowy : (fun k => trialPt β 1 lev a b n (i, k)) = y := by
      funext k
      simp only [trialPt, hy, hx, physPoint]
      push_cast
      ring
    have hJh : J₀ ≤ lev i := le_trans (by omega) (hlevHs i)
    have hbc : ∀ k, |physPoint β (-(x / β ^ lev i)) k - P k - (boxVec 1 P y k : ℝ)| < εm := by
      intro k
      have e : ((1 : ℕ) : ℝ) * y k - P k =
          -(((a : ℝ) * n + (b : ℝ)) / β ^ lev i) * eta β k - P k := by
        simp only [hy, hx, physPoint]; push_cast; ring
      have hik := hi k
      unfold dZ at hik
      rw [← e] at hik
      unfold boxVec
      have e2 : physPoint β (-(x / β ^ lev i)) k - P k -
          ((round (((1 : ℕ) : ℝ) * y k - P k) : ℤ) : ℝ) =
          ((1 : ℕ) : ℝ) * y k - P k - ((round (((1 : ℕ) : ℝ) * y k - P k) : ℤ) : ℝ) := by
        rw [Nat.cast_one, one_mul]
      rw [e2]
      exact hik.trans_le hε0m
    obtain ⟨hY, -, -⟩ := hmk x hx0 (lev i) hJh (boxVec 1 P y) hbc
    have hrc := rh_eq_chartRem_one hβ0 hJh P t hY
    have hr := rh_mem hβ hx0 (lev i - J₀)
    rw [rh_zero_eq_iterate hβ hx0 (lev i - J₀)] at hdist
    obtain ⟨q, hq, hsq⟩ := near_lowCuts hβ Dc hr.1 hr.2 (lev i - J₀) hd hdist
    refine ⟨q, hq, ?_⟩
    rw [hrowy, ← hrc]
    exact hsq.le
  -- the count
  have h1 : (E1.card : ℝ) ≤ η / 3 * N := hN0₁ N hN1 b
  have hclass : ∀ r : Fin Mm, (((range (N / Mm + 1)).filter fun n' =>
      e2Bad 1 P ε0 J₀ t Cs ρ δ (trialPt β 1 lev a b (Mm * n' + r))).card : ℝ) ≤
      2 * (((N / Mm + 1 : ℕ) : ℝ) * (η / 12) + |Cr|) := by
    intro r
    have hv := class_visits_le' hβ hint Nat.one_pos P hε08 J₀ t Cs V (trialPt β 1 lev a b r)
      hρ'0 hρ0 hLsum hρρ' hDρ hKG ha prow hprow pcol hpcol (N / Mm + 1)
    have heq : ((range (N / Mm + 1)).filter fun n' =>
        e2Bad 1 P ε0 J₀ t Cs ρ δ (trialPt β 1 lev a b (Mm * n' + r))) =
        (range (N / Mm + 1)).filter fun n' : ℕ => e2Bad 1 P ε0 J₀ t Cs ρ
          (β ^ J₀ * (((1 : ℕ) : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)))
          (fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x + trialPt β 1 lev a b r x) := by
      refine Finset.filter_congr fun n' _ => ?_
      rw [trialPt_class lev hV hM a b n' r]
      exact e2Bad_add_int (fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x +
        trialPt β 1 lev a b r x) (fun x => ((a * n' : ℕ) : ℤ) * V x.1 ⟨0, dimP_pos⟩ x.2)
    rw [heq]
    set X := (((range (N / Mm + 1)).filter fun n' : ℕ => e2Bad 1 P ε0 J₀ t Cs ρ
          (β ^ J₀ * (((1 : ℕ) : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)))
          (fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x +
            trialPt β 1 lev a b r x)).card : ℝ) with hX
    have hX0 : 0 ≤ X := Nat.cast_nonneg _
    have hN'0 : (0 : ℝ) ≤ ((N / Mm + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 : X * (1 / 2) ≤ (1 - nX / (4 * (Kf + 1) * ρ' ^ 2)) * X := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hX0
    have e2 : ((N / Mm + 1 : ℕ) : ℝ) * (ρ * c1 + c2 / Gf) ≤
        ((N / Mm + 1 : ℕ) : ℝ) * (η / 12) :=
      mul_le_mul_of_nonneg_left (by linarith) hN'0
    have e3 := le_abs_self Cr
    linarith
  have hE2c : (E2.card : ℝ) ≤ ∑ r : Fin Mm, (((range (N / Mm + 1)).filter fun n' =>
      e2Bad 1 P ε0 J₀ t Cs ρ δ (trialPt β 1 lev a b (Mm * n' + r))).card : ℝ) := by
    exact_mod_cast card_filter_le_classes hM
      (fun n => e2Bad 1 P ε0 J₀ t Cs ρ δ (trialPt β 1 lev a b n)) N
  have hsum : ∑ r : Fin Mm, (((range (N / Mm + 1)).filter fun n' =>
      e2Bad 1 P ε0 J₀ t Cs ρ δ (trialPt β 1 lev a b (Mm * n' + r))).card : ℝ) ≤
      Mm * (2 * (((N / Mm + 1 : ℕ) : ℝ) * (η / 12) + |Cr|)) := by
    refine (Finset.sum_le_sum fun r _ => hclass r).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMN : (Mm : ℝ) * ((N / Mm + 1 : ℕ) : ℝ) ≤ N + Mm := by
    have : Mm * (N / Mm) ≤ N := Nat.mul_div_le N Mm
    have h' : ((Mm * (N / Mm) : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at h' ⊢
    nlinarith
  have hN0 : (Mm * (η / 6) + 2 * Mm * |Cr|) * 2 / η < N := by
    have : (N0₂ : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  rw [div_lt_iff₀ hη] at hN0
  have h2 : (E2.card : ℝ) ≤ 2 * η / 3 * N := by
    have hMr : (0 : ℝ) ≤ Mm := Nat.cast_nonneg _
    have := hMN
    nlinarith [abs_nonneg Cr]
  calc _ ≤ ((E1 ∪ E2).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ E1.card + E2.card := by exact_mod_cast card_union_le _ _
    _ ≤ η * N := by linarith

end

end GelfondSarnak.Pisot
