import GelfondSarnak.PisotNumeration.CCubeLExt

/-!
# The external success set, uniformly in the displacement (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "Choose the contact edges at
separated sites … the `a`-change below `η β^m` acts below the `τ`-window, separated by a reset."

The external windows of `ccubeL_ext` lie at a bounded distance above the depth of the shift as
long as the displacement `Δ ≥ 1` lies in `ℤ[β]` with bounded nonreal conjugates
(`cmatK_ext_unif`); `cmatK_ext_pt` is `ccubeL_ext_pt` with the window top.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:matrix-cube (a successful external point, with the window top). -/
theorem cmatK_ext_pt (hP : IsPisot β) {s₀ σ : ℝ} (hs₀ : 0 ≤ s₀) {u₁ U d' o o₂ : ℕ}
    (q : CTorV β) {wr : List ℕ}
    (hrob : ∀ q' : CTorV β, (∀ i, dist (q' i) (q i) ≤ σ) →
      ∀ κ : CTorCoding β q' (2 * u₁), κ.word.drop u₁ = wr)
    (hup : ∀ (κ : CTorCoding β q (2 * u₁))
      (κ' : CTorCoding β (q + ctorProj (physPoint β (-s₀))) (2 * u₁)),
      (κ.word.drop u₁).take U = (κ'.word.drop u₁).take U)
    (hlow : ∀ (κ : CTorCoding β q (2 * u₁))
      (κ' : CTorCoding β (q + ctorProj (physPoint β (-s₀))) (2 * u₁)),
      (κ.word.drop (d' + U)).take U = (κ'.word.drop (d' + U)).take U)
    (hz1 : ∀ w ∈ ccubeWords (2 * u₁) q, CCubeHas o (List.replicate (g0 β) 0) w)
    (hz2 : ∀ w ∈ ccubeWords (2 * u₁) q, CCubeHas o₂ (List.replicate (g0 β) 0) w)
    (h1 : u₁ ≤ o) (h2 : o + g0 β ≤ u₁ + U) (h3 : d' + U ≤ o₂) (h4 : o + g0 β ≤ o₂)
    (h5 : o₂ + g0 β ≤ d' + U + U) (h6 : d' + U + U ≤ 2 * u₁)
    (cs : Fin (dimP β) → ℤ)
    (hcs : phys β (fun k => (cs k : ℝ)) = β ^ (o₂ + g0 β) * s₀) (Bs : ℝ)
    (hBs : ∀ σ' : Emb β, σ' ≠ realEmb β → ‖conjF β σ' (fun k => (cs k : ℝ))‖ ≤ Bs)
    (m₁ m₂ : ℝ)
    (hm₁ : ∀ c : Fin (dimP β) → ℤ,
      (∀ σ' : Emb β, σ' ≠ realEmb β → ‖conjF β σ' (fun k => (c k : ℝ))‖ ≤ 2 * ccubeLBc β) →
      |phys β (fun k => (c k : ℝ))| < m₁ → c = 0)
    (hm₂ : ∀ c : Fin (dimP β) → ℤ,
      (∀ σ' : Emb β, σ' ≠ realEmb β → ‖conjF β σ' (fun k => (c k : ℝ))‖ ≤ 2 * ccubeLBc β + Bs) →
      |phys β (fun k => (c k : ℝ))| < m₂ → c = 0)
    (hsm₁ : β ^ u₁ * s₀ + 1 / β ^ (o - u₁) < m₁)
    (hsm₂ : 1 / β ^ (d' + U + U - (o₂ + g0 β)) < m₂) :
    ∃ e ∈ ccubeLAllCh β (2 * u₁) s₀, e.1 = o ∧ ∀ q' : CTorV β, (∀ i, dist (q' i) (q i) ≤ σ) →
      ∀ w ∈ ccubeWords (2 * u₁) q', CCubeHas e.1 e.2.1 w := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set g := g0 β with hg
  obtain ⟨w₀, ⟨κ, rfl⟩⟩ := ccubeK_codings_exist hP (2 * u₁) q
  obtain ⟨w₁, ⟨κ', rfl⟩⟩ := ccubeK_codings_exist hP (2 * u₁) (q + ctorProj (physPoint β (-s₀)))
  have hup' := hup κ κ'
  have hlow' := hlow κ κ'
  -- the zero runs of both words
  have hz1κ := hz1 _ ⟨κ, rfl⟩
  have hz2κ := hz2 _ ⟨κ, rfl⟩
  have hz1κ' : CCubeHas o (List.replicate g 0) κ'.word :=
    ccubeL_has_of_agree hup' h1 (by simpa using h2) hz1κ
  have hz2κ' : CCubeHas o₂ (List.replicate g 0) κ'.word :=
    ccubeL_has_of_agree hlow' h3 (by simpa using h5) hz2κ
  have hlenκ : κ.word.length = 2 * u₁ := κ.length_word
  have hlenκ' : κ'.word.length = 2 * u₁ := κ'.length_word
  set ℓ := o₂ + g - o with hℓ
  set I := (κ.word.drop o).take ℓ with hI
  set I' := (κ'.word.drop o).take ℓ with hI'
  have hgI : CCubeGuarded β I :=
    ccubeL_guarded_of hβ0 κ.legal_word h4 hz1κ hz2κ (by omega)
  have hgI' : CCubeGuarded β I' :=
    ccubeL_guarded_of hβ0 κ'.legal_word h4 hz1κ' hz2κ' (by omega)
  have hIlen : I.length = ℓ := by simp [hI, hlenκ]; omega
  have hI'len : I'.length = ℓ := by simp [hI', hlenκ']; omega
  -- the restricted codings at the depth `u₁`
  obtain ⟨κr, -, hκrw⟩ := CTorCoding.restrict' hP (j := u₁) (k := 2 * u₁ - u₁) (by omega) κ
  obtain ⟨κr', -, hκr'w⟩ := CTorCoding.restrict' hP (j := u₁) (k := 2 * u₁ - u₁) (by omega) κ'
  have hpt : (ctorA β)^[u₁] (q + ctorProj (physPoint β (-s₀))) =
      (ctorA β)^[u₁] q + ctorProj (physPoint β (-(β ^ u₁ * s₀))) := by
    rw [ctorTor_iter_add_proj, Amul_iterate_physPoint, mul_neg]
  obtain ⟨κr'', -, hκr''w⟩ := CTorCoding.castPt hpt κr'
  have hval := ccubeL_window_val hP (s := β ^ u₁ * s₀) (o := o - u₁) (ℓ := ℓ)
    (L := d' + U + U - (o₂ + g)) (by positivity) κr κr''
    (by
      rw [hκr''w, hκr'w, hκrw]
      have e : ∀ x : List ℕ, (x.drop u₁).take (o - u₁) = ((x.drop u₁).take U).take (o - u₁) := by
        intro x; rw [List.take_take, min_eq_left (by omega)]
      rw [e κ'.word, e κ.word, hup'])
    (by
      rw [hκr''w, hκr'w, hκrw, List.drop_drop, List.drop_drop,
        show u₁ + (o - u₁ + ℓ) = o₂ + g by omega]
      have e : ∀ x : List ℕ, (x.drop (o₂ + g)).take (d' + U + U - (o₂ + g)) =
          ((x.drop (d' + U)).take U).drop (o₂ + g - (d' + U)) := by
        intro x
        rw [List.drop_take, List.drop_drop, show d' + U + (o₂ + g - (d' + U)) = o₂ + g by omega]
        congr 1; omega
      rw [e κ'.word, e κ.word, hlow'])
    (by omega) cs
    (by rw [hcs, ← mul_assoc, ← pow_add]; congr 2; omega) Bs hBs m₁ m₂ hm₁ hm₂ hsm₁
    (by rwa [show d' + U + U - (o₂ + g) = d' + U + U - (o₂ + g0 β) from rfl])
  rw [hκr''w, hκr'w, hκrw, List.drop_drop, List.drop_drop, show u₁ + (o - u₁) = o by omega]
    at hval
  -- the change
  set e : ℕ × List ℕ × List ℕ := (o, I, I') with he
  have hch : CCubeKChange β (2 * u₁) e := ⟨hgI, hgI', by rw [hIlen, hI'len], by
    simp only [he]; rw [hIlen]; omega⟩
  have hdelta : ccubeKDelta β e = s₀ := by
    unfold ccubeKDelta
    simp only [he]
    rw [hIlen, hval, ← mul_assoc, ← pow_add, show o - u₁ + ℓ + u₁ = o + ℓ by omega]
    field_simp
  refine ⟨e, ccubeL_mem_allCh hP hch hdelta, rfl, fun q' hq' w hw => ?_⟩
  obtain ⟨κ'', rfl⟩ := hw
  have hd := hrob q' hq' κ''
  have hσ0 : 0 ≤ σ := le_trans dist_nonneg (hq' ⟨0, dimP_pos⟩)
  have hd₀ := hrob q (fun i => by rw [dist_self]; exact hσ0) κ
  unfold CCubeHas
  simp only [he]
  rw [hIlen]
  have e : ∀ x : List ℕ, (x.drop o).take ℓ = ((x.drop u₁).drop (o - u₁)).take ℓ := by
    intro x; rw [List.drop_drop, show u₁ + (o - u₁) = o by omega]
  rw [e, hd, ← hd₀, ← e]

omit [Fact (IsIntegral ℤ β)] in
/-- A minimal exponent: `X < β^N ≤ max 1 (β X)`. -/
theorem cmatK_min_pow (hβ : 1 < β) (X : ℝ) :
    ∃ N : ℕ, X < β ^ N ∧ β ^ N ≤ max 1 (β * X) := by
  classical
  have hex : ∃ N : ℕ, X < β ^ N := pow_unbounded_of_one_lt X hβ
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, pow_zero]; exact le_max_left _ _
  · have hlt := Nat.find_min hex (Nat.sub_lt h one_pos)
    push Not at hlt
    have e : β ^ Nat.find hex = β * β ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left hlt (by linarith))

/-- Paper: c:matrix-cube (the external success set, uniformly in the displacement). For
displacements `Δ ≥ 1` in `ℤ[β]` with nonreal conjugates at most `B₀`, the window top of every
admissible change lies at most `U'` places above the depth of the shift: `β^{k₀} ≤ Δ β^{p + U'}`. -/
theorem cmatK_ext_unif (hW : WeakFiniteness) (hP : IsPisot β) {a₀ : ℝ} (ha₀ : 0 < a₀)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ U' : ℕ, ∀ (Δ : ℝ), 1 ≤ Δ → ∀ cz : Fin (dimP β) → ℤ, phys β (fun k => (cz k : ℝ)) = Δ →
      (∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (cz k : ℝ))‖ ≤ B₀) →
    ∃ (k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ)) (O : Set (CTorV β)) (σ : ℝ),
      0 < σ ∧ IsOpen O ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧
      (∀ e ∈ E₀, CCubeKChange β n₀ e ∧ ccubeKDelta β e = Δ / β ^ k₀ ∧
        β ^ k₀ ≤ Δ * β ^ (e.1 + U')) ∧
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
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := ccubeL_conj_rate hP
  set B' := B₀ with hB'
  have hB'0 : 0 ≤ B' := hB₀
  obtain ⟨m₁, hm₁0, hm₁⟩ := ccubeL_int_small (β := β) (2 * ccubeLBc β)
  obtain ⟨m₂, hm₂0, hm₂⟩ := ccubeL_int_small (β := β) (2 * ccubeLBc β + B')
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (max (2 / m₁) (1 / m₂)) hβ
  obtain ⟨c₂, hc₂⟩ := pow_unbounded_of_one_lt (2 / m₁) hβ
  obtain ⟨c₃, hc₃⟩ := pow_unbounded_of_one_lt (β * (Ss + 1)) hβ
  have hpos5 : 0 < a₀ / 5 := by positivity
  obtain ⟨U₁, hU₁⟩ := ccubeL_eventually_small hβ Cw cw hcw hpos5
  obtain ⟨U₂, hU₂⟩ := ccubeL_eventually_small hβ Ch ch hch hpos5
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = Uh + Uw + U₁ + U₂ + 4 * (J₀ + nz + g) + 4 + 2 * n₁ + c₂ :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := ccubeL_exists_M hρ0 hρ1 hB'0 (ccubeL_dual_nonneg (β := β))
    (by positivity : (0 : ℝ) < 1 / β ^ (10 * U))
  refine ⟨9 * U + c₃, fun Δ hΔ1 cz hcz hczb => ?_⟩
  have hΔ : 0 < Δ := by linarith
  set N : ℕ := 0 with hN
  have hvec : ∀ m : ℕ, N ≤ m → ∃ c : Fin (dimP β) → ℤ,
      phys β (fun k => (c k : ℝ)) = β ^ m * Δ ∧
      ∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (c k : ℝ))‖ ≤ B' * ρ ^ (m - N) := by
    intro m _
    obtain ⟨c', hc'⟩ := ctorTor_Amul_iter_intVec (β := β) m cz
    refine ⟨c', ?_, fun σ hσ => ?_⟩
    · rw [← hc', ctorTor_phys_Amul_iter, hcz]
    · rw [← hc', ctorTor_conjF_Amul_iter, norm_mul, norm_pow, mul_comm, hN, Nat.sub_zero]
      exact mul_le_mul (hczb σ hσ) (pow_le_pow_left₀ (norm_nonneg _) (hρ σ hσ) _)
        (by positivity) hB₀
  obtain ⟨NΔ, hNΔ', hNΔle⟩ := cmatK_min_pow hβ (Δ * (Ss + 1))
  have hNΔ : Δ * Ss < β ^ NΔ := lt_of_le_of_lt (by nlinarith) hNΔ'
  set n₂ := NΔ + c₂ with hn₂d
  have hn₂ : 2 * Δ / m₁ < β ^ n₂ := by
    rw [hn₂d, pow_add]
    have h1 : Δ ≤ β ^ NΔ := by nlinarith
    have h2 : 0 < 2 / m₁ := by positivity
    calc 2 * Δ / m₁ = Δ * (2 / m₁) := by ring
      _ ≤ β ^ NΔ * (2 / m₁) := mul_le_mul_of_nonneg_right h1 h2.le
      _ < β ^ NΔ * β ^ c₂ := mul_lt_mul_of_pos_left hc₂ (pow_pos hβ0 _)
  have hNtop : β ^ NΔ ≤ Δ * β ^ c₃ := by
    refine hNΔle.trans (max_le ?_ ?_)
    · nlinarith [one_le_pow₀ (n := c₃) hβ.le]
    · nlinarith [hc₃.le]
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
  refine ⟨k₀, 2 * u₁, (ccubeLAllCh β (2 * u₁) s₀).filter (fun e => u₁ ≤ e.1), O, σ / 2,
    by positivity, isOpen_biUnion fun q _ => ccubeL_nbhd_isOpen q _, ?_, fun e he => ?_, ?_⟩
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
  · rw [Finset.mem_filter] at he
    obtain ⟨h1, h2⟩ := ccubeL_allCh_spec he.1
    refine ⟨h1, h2, ?_⟩
    have e1 : k₀ ≤ e.1 + 9 * U + NΔ := by omega
    calc β ^ k₀ ≤ β ^ (e.1 + 9 * U + NΔ) := pow_le_pow_right₀ hβ.le e1
      _ = β ^ (e.1 + 9 * U) * β ^ NΔ := by rw [pow_add]
      _ ≤ β ^ (e.1 + 9 * U) * (Δ * β ^ c₃) :=
          mul_le_mul_of_nonneg_left hNtop (pow_nonneg hβ0.le _)
      _ = Δ * β ^ (e.1 + (9 * U + c₃)) := by rw [← add_assoc, pow_add]; ring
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
    obtain ⟨e, heE, heo, he⟩ := cmatK_ext_pt hP hs₀ (σ := σ) (u₁ := u₁) (U := U) (d' := d')
      (o := o) (o₂ := o₂) q hrob hup hlow hz1 hz2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) cs hcs' B' hBs m₁ m₂ hm₁ hm₂ hsm₁ hsm₂
    refine ⟨e, Finset.mem_filter.2 ⟨heE, by rw [heo]; omega⟩, fun p' hp' w hw => he p' (fun i => ?_) w hw⟩
    have h1 := hp' i
    have h2 := hpq i
    linarith [dist_triangle (p' i) (p i) (q i)]

end GelfondSarnak.PisotNumeration
