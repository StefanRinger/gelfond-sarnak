import GelfondSarnak.PisotNumeration.CCubeLExtAux

/-!
# The external success set (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "For a Haar-random point `q`, compare
the full codings of `q` and `q + π(Δ')` … The strings agree outside `[−U/2, U/2]` except on mass
tending to zero. … Separated trials give a common zero run in each outer band … Between these
runs the forward replacement is unique and injective by greedy uniqueness."

`ccubeL_ext`: for a displacement `Δ ∈ ℤ[1/β]_{>0}` and any `a₀ > 0` there are a shift
`s₀ = Δ/β^{k₀}`, a depth `n₀`, a finite set `E₀` of valid changes with the shift `s₀`, a radius
`σ > 0` and an open set `O` with `vol(Oᶜ) ≤ a₀` such that every point of `O` carries some change
of `E₀` robustly: all codings of all points within `σ` contain its old window.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:cube (the external success set). -/
theorem ccubeL_ext (hW : WeakFiniteness) (hP : IsPisot β) {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔz : Δ ∈ ZInv β) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ (k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ)) (O : Set (CTorV β)) (σ : ℝ),
      0 < σ ∧ IsOpen O ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧
      (∀ e ∈ E₀, CCubeKChange β n₀ e ∧ ccubeKDelta β e = Δ / β ^ k₀) ∧
      ∀ p ∈ O, ∃ e ∈ E₀, ∀ p' : CTorV β, (∀ i, dist (p' i) (p i) < σ) →
        ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set g := g0 β with hg
  set Ss : ℝ := ∑ k : Fin (dimP β), |eta β k| with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨J₀, a, ε, c₀, -, hε, -, -, hmark⟩ := ccubeK_marker_of (ctor_marker hW hP)
  obtain ⟨ξz, rz, nz, hrz, hzbox⟩ := ccubeL_zero_box hP hmark hε
  set Bz : Set (CTorV β) := ctorProj '' ctorBox ξz rz with hBz
  obtain ⟨ch, Ch, hch, Uh, hUh⟩ := ccubeL_hits hP Bz (ctorTor_box_isOpen ξz rz)
    (ctorTor_box_measure_pos ξz hrz)
  obtain ⟨cw, Cw, hcw, Uw, hUw⟩ := ctor_window_a hW hP 1 zero_le_one
  obtain ⟨N, B', ρ, hB'0, hρ0, hρ1, hvec⟩ := ccubeL_zinv_vec hP hΔz
  obtain ⟨m₁, hm₁0, hm₁⟩ := ccubeL_int_small (β := β) (2 * ccubeLBc β)
  obtain ⟨m₂, hm₂0, hm₂⟩ := ccubeL_int_small (β := β) (2 * ccubeLBc β + B')
  obtain ⟨NΔ, hNΔ⟩ := pow_unbounded_of_one_lt (Δ * Ss) hβ
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (max (2 / m₁) (1 / m₂)) hβ
  obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (2 * Δ / m₁) hβ
  have hpos5 : 0 < a₀ / 5 := by positivity
  obtain ⟨U₁, hU₁⟩ := ccubeL_eventually_small hβ Cw cw hcw hpos5
  obtain ⟨U₂, hU₂⟩ := ccubeL_eventually_small hβ Ch ch hch hpos5
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = Uh + Uw + U₁ + U₂ + 4 * (J₀ + nz + g) + 4 + 2 * n₁ + n₂ :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := ccubeL_exists_M hρ0 hρ1 hB'0 (ccubeL_dual_nonneg (β := β))
    (by positivity : (0 : ℝ) < 1 / β ^ (10 * U))
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℕ, u₁ = 11 * U + NΔ + N + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = u₁ - U := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = u₁ + 9 * U + NΔ := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d' : ℕ, d' = k₀ + N + M := ⟨_, rfl⟩
  set s₀ : ℝ := Δ / β ^ k₀ with hs₀d
  have hs₀ : 0 ≤ s₀ := by positivity
  set σ : ℝ := ((β : ℝ) ^ u₁) ^ (-10 : ℝ) with hσd
  have hσ : 0 < σ := Real.rpow_pos_of_pos (pow_pos hβ0 _) _
  -- the bad sets
  obtain ⟨E₁, hE₁, hE₁r⟩ := hUw u₁ (by omega)
  obtain ⟨E₂, hE₂, hE₂r⟩ := hUw U (by omega)
  set Z₁ : Set (CTorV β) := {q | ∀ k : ℕ, k ≤ U / 4 → (ctorA β)^[(u₁ + U / 2) + k] q ∉ Bz}
    with hZ₁d
  set Z₂ : Set (CTorV β) := {q | ∀ k : ℕ, k ≤ U / 4 → (ctorA β)^[(d' + U) + k] q ∉ Bz}
    with hZ₂d
  have hZ₁ := hUh U (by omega) (u₁ + U / 2)
  have hZ₂ := hUh U (by omega) (d' + U)
  set Bad : Set (CTorV β) := E₁ ∪ ((ctorA β)^[d] ⁻¹' E₂) ∪ ((ctorA β)^[d'] ⁻¹' E₂) ∪ Z₁ ∪ Z₂
    with hBad
  set O : Set (CTorV β) := ⋃ q ∈ Badᶜ, {p : CTorV β | ∀ i, dist (p i) (q i) < σ / 2} with hO
  refine ⟨k₀, 2 * u₁, ccubeLAllCh β (2 * u₁) s₀, O, σ / 2, by positivity,
    isOpen_biUnion fun q _ => ccubeL_nbhd_isOpen q _, ?_, fun e he => ccubeL_allCh_spec he, ?_⟩
  · -- the measure of the complement
    have hsub : Oᶜ ⊆ Bad := by
      intro p hp
      by_contra hpb
      exact hp (Set.mem_iUnion₂.2 ⟨p, hpb, fun i => by rw [dist_self]; positivity⟩)
    have h1 : volume E₁ ≤ ENNReal.ofReal (a₀ / 5) :=
      hE₁.trans (ENNReal.ofReal_le_ofReal (hU₁ u₁ (by omega)))
    have h2 : volume ((ctorA β)^[d] ⁻¹' E₂) ≤ ENNReal.ofReal (a₀ / 5) :=
      ccubeL_window_pre hP d (hE₂.trans (ENNReal.ofReal_le_ofReal (hU₁ U (by omega))))
    have h3 : volume ((ctorA β)^[d'] ⁻¹' E₂) ≤ ENNReal.ofReal (a₀ / 5) :=
      ccubeL_window_pre hP d' (hE₂.trans (ENNReal.ofReal_le_ofReal (hU₁ U (by omega))))
    have h4 : volume Z₁ ≤ ENNReal.ofReal (a₀ / 5) :=
      hZ₁.trans (ENNReal.ofReal_le_ofReal (hU₂ U (by omega)))
    have h5 : volume Z₂ ≤ ENNReal.ofReal (a₀ / 5) :=
      hZ₂.trans (ENNReal.ofReal_le_ofReal (hU₂ U (by omega)))
    have hsum : ENNReal.ofReal (a₀ / 5) + ENNReal.ofReal (a₀ / 5) + ENNReal.ofReal (a₀ / 5) +
        ENNReal.ofReal (a₀ / 5) + ENNReal.ofReal (a₀ / 5) = ENNReal.ofReal a₀ := by
      rw [← ENNReal.ofReal_add hpos5.le hpos5.le, ← ENNReal.ofReal_add (by positivity) hpos5.le,
        ← ENNReal.ofReal_add (by positivity) hpos5.le,
        ← ENNReal.ofReal_add (by positivity) hpos5.le]
      congr 1; ring
    calc volume Oᶜ ≤ volume Bad := measure_mono hsub
      _ ≤ volume E₁ + volume ((ctorA β)^[d] ⁻¹' E₂) + volume ((ctorA β)^[d'] ⁻¹' E₂) +
          volume Z₁ + volume Z₂ := by
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        exact measure_union_le _ _
      _ ≤ _ := by gcongr
      _ = ENNReal.ofReal a₀ := hsum
  · -- every point of `O` succeeds
    intro p hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 hp
    simp only [hBad, Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_preimage] at hq
    obtain ⟨⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩, hq5⟩ := hq
    -- the robust lower half at the scale `u₁`
    obtain ⟨wr, hwr⟩ := hE₁r q hq1
    have hrob : ∀ q' : CTorV β, (∀ i, dist (q' i) (q i) ≤ σ) →
        ∀ κ : CTorCoding β q' (2 * u₁), κ.word.drop u₁ = wr :=
      fun q' hq' => hwr q' fun i => by rw [one_mul]; exact hq' i
    set t : CTorV β := ctorProj (physPoint β (-s₀)) with ht
    -- the upper stretch
    obtain ⟨w₂, hw₂⟩ := hE₂r _ hq2
    have hup : ∀ (κ : CTorCoding β q (2 * u₁)) (κ' : CTorCoding β (q + t) (2 * u₁)),
        (κ.word.drop u₁).take U = (κ'.word.drop u₁).take U := by
      intro κ κ'
      have hag := ccubeL_agree_of_window hP (q := q) (q₂ := q + t) (d := d) (U := U)
        (n := 2 * u₁) (by omega) (w := w₂)
        (hw₂ _ fun i => by rw [dist_self]; positivity)
        (hw₂ _ fun i => by
          rw [ht, ctorTor_iter_add_proj, Amul_iterate_physPoint]
          refine (ccubeL_dist_proj _ _ i).trans ((ccubeL_physPoint_abs _ i).trans ?_)
          rw [hs₀d, show k₀ = d + 10 * U + NΔ by omega, mul_neg]
          exact ccubeL_aux_up hβ hΔ.le hSs0 hNΔ) κ κ'
      rwa [show d + U = u₁ by omega] at hag
    -- the lower stretch
    obtain ⟨w₃, hw₃⟩ := hE₂r _ hq3
    obtain ⟨cl, hcl, hclc⟩ := hvec (N + M) (by omega)
    obtain ⟨vl, hvl, hvlb⟩ := ccubeL_stable_vec cl (B := B' * ρ ^ M) (by positivity)
      (fun σ' hσ' => by simpa using hclc σ' hσ')
    have hlow : ∀ (κ : CTorCoding β q (2 * u₁)) (κ' : CTorCoding β (q + t) (2 * u₁)),
        (κ.word.drop (d' + U)).take U = (κ'.word.drop (d' + U)).take U := by
      intro κ κ'
      refine ccubeL_agree_of_window hP (q := q) (q₂ := q + t) (d := d') (U := U)
        (n := 2 * u₁) (by omega) (w := w₃)
        (hw₃ _ fun i => by rw [dist_self]; positivity)
        (hw₃ _ fun i => ?_) κ κ'
      rw [ht, ctorTor_iter_add_proj, Amul_iterate_physPoint, hs₀d, hd',
        mul_neg, show k₀ + N + M = k₀ + (N + M) by omega, ccubeL_pow_div hβ0 Δ k₀ (N + M), ← hcl,
        hvl]
      refine (ccubeL_dist_proj _ _ i).trans ((hvlb i).trans ?_)
      rw [one_mul, ccubeL_rpow10 hβ0]
      exact hM
    -- the zero runs
    simp only [hZ₁d, hZ₂d, Set.mem_ofPred_eq, not_forall, not_not] at hq4 hq5
    obtain ⟨k₁, hk₁, hk₁B⟩ := hq4
    obtain ⟨k₂, hk₂, hk₂B⟩ := hq5
    have hz1 := hzbox q (u₁ + U / 2 + k₁) (2 * u₁) hk₁B (by omega)
    have hz2 := hzbox q (d' + U + k₂) (2 * u₁) hk₂B (by omega)
    set o := u₁ + U / 2 + k₁ + J₀ + nz with ho
    set o₂ := d' + U + k₂ + J₀ + nz with ho₂
    -- the integer vector of the lower cut
    obtain ⟨cs, hcs, hcsc⟩ := hvec (o₂ + g - k₀) (by omega)
    have hcs' : phys β (fun k => (cs k : ℝ)) = β ^ (o₂ + g0 β) * s₀ := by
      have := ccubeL_pow_div hβ0 Δ k₀ (o₂ + g - k₀)
      rw [show k₀ + (o₂ + g - k₀) = o₂ + g0 β by omega] at this
      rw [hcs, hs₀d, this]
    have hBs : ∀ σ' : Emb β, σ' ≠ realEmb β → ‖conjF β σ' (fun k => (cs k : ℝ))‖ ≤ B' :=
      fun σ' hσ' => (hcsc σ' hσ').trans (mul_le_of_le_one_right hB'0 (pow_le_one₀ hρ0 hρ1.le))
    have hsm₁ : β ^ u₁ * s₀ + 1 / β ^ (o - u₁) < m₁ := by
      rw [hs₀d, show k₀ = u₁ + (9 * U + NΔ) by omega, ccubeL_pow_div' hβ0]
      exact ccubeL_aux_sm hβ hm₁0 hΔ.le (by omega) (show n₁ ≤ o - u₁ by omega)
        (lt_of_le_of_lt (le_max_left _ _) hn₁) hn₂
    have hsm₂ : 1 / β ^ (d' + U + U - (o₂ + g0 β)) < m₂ :=
      ccubeL_aux_sm2 hβ hm₂0 (show n₁ ≤ d' + U + U - (o₂ + g0 β) by omega)
        (lt_of_le_of_lt (le_max_right _ _) hn₁)
    obtain ⟨e, heE, he⟩ := ccubeL_ext_pt hP hs₀ (σ := σ) (u₁ := u₁) (U := U) (d' := d')
      (o := o) (o₂ := o₂) q hrob hup hlow hz1 hz2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) cs hcs' B' hBs m₁ m₂ hm₁ hm₂ hsm₁ hsm₂
    refine ⟨e, heE, fun p' hp' w hw => he p' (fun i => ?_) w hw⟩
    have h1 := hp' i
    have h2 := hpq i
    linarith [dist_triangle (p' i) (p i) (q i)]

end GelfondSarnak.PisotNumeration
