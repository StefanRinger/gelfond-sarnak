import GelfondSarnak.PisotNumeration.CCubeKMarker

/-!
# The orbit of one cube vertex under the window translations (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Translation of the base by
`p(β^kΔ)` maps it bijectively onto the changed domain … Different centers have disjoint windows,
so their changes commute and preserve applicability."

`ccubeK_vertex_orbit`: let `z` be a point read below a marker at the depth `m` (all its coding
words are `u ++ greedy(ρ)` below the cut `m + J₀`, `ccubeK_marker_reads`). Let `E_v`, `v ∈ S`,
be guarded window changes below the cut whose original words are present in all coding words of
`z`, with pairwise disjoint windows. Then after the translation by
`π(physPoint(−∑_v δ(E_v)))` all coding words carry the changed words, and every other window below
the cut that is disjoint from the changed ones is read exactly as before. The translation stays in
the marker box (`hsmall`), the forced remainder moves by `β^{m+J₀} ∑ δ(E_v)`, and the greedy word
changes window by window (`ccubeK_multi_shift`), which also keeps the final remainder and hence
the genericity.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_has_drop {k p : ℕ} {P w g : List ℕ} (hw : w.drop k = g) (hkp : k ≤ p) :
    CCubeHas p P w ↔ CCubeHas (p - k) P g := by
  unfold CCubeHas
  rw [← hw, List.drop_drop, Nat.add_sub_cancel' hkp]

/-- The change `E` moved up by `k` places. -/
def ccubeKUp (k : ℕ) (E : ℕ × List ℕ × List ℕ) : ℕ × List ℕ × List ℕ := (E.1 - k, E.2.1, E.2.2)

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_delta_up (hβ : 0 < β) {k : ℕ} {E : ℕ × List ℕ × List ℕ} (hk : k ≤ E.1) :
    ccubeKDelta β (ccubeKUp k E) = β ^ k * ccubeKDelta β E := by
  unfold ccubeKDelta ccubeKUp
  simp only
  have hpow : β ^ (E.1 + E.2.1.length) = β ^ k * β ^ (E.1 - k + E.2.1.length) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  have : β ^ k ≠ 0 := (pow_pos hβ _).ne'
  have : β ^ (E.1 - k + E.2.1.length) ≠ 0 := (pow_pos hβ _).ne'
  field_simp

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_iterate_ne_zero {ρ : ℝ} {n : ℕ} (h : (betaMap β)^[n] ρ ≠ 0) :
    ∀ j, j ≤ n → (betaMap β)^[j] ρ ≠ 0 := by
  intro j hj hz
  apply h
  rw [show n = (n - j) + j by omega, Function.iterate_add_apply, hz]
  exact ctorTor_betaMap_iterate_zero (n - j)

/-- Paper: c:cube (the orbit of a vertex). -/
theorem ccubeK_vertex_orbit (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {m n' : ℕ}
    (hex : ∀ q : CTorV β, (ccubeWords (m + J₀ + n') q).Nonempty) {z : CTorV β}
    {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox a (ε / 2)) (hzy : (ctorA β)^[m] z = ctorProj y)
    (hgen : (betaMap β)^[n'] (ccubeKRem β J₀ c₀ y) ≠ 0) {N : ℕ} (S : Finset (Fin N))
    (E : Fin N → ℕ × List ℕ × List ℕ)
    (hE : ∀ v ∈ S, CCubeKChange β (m + J₀ + n') (E v) ∧ m + J₀ ≤ (E v).1 ∧
      ∀ w ∈ ccubeWords (m + J₀ + n') z, CCubeHas (E v).1 (E v).2.1 w)
    (hdisj : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → CCubeKDisj (E v).1 (E v).2.1 (E v').1 (E v').2.1)
    (hsmall : ∀ k, |physPoint β (-(β ^ m * ∑ v ∈ S, ccubeKDelta β (E v))) k| < ε / 2) :
    (∀ v ∈ S, ∀ w ∈ ccubeWords (m + J₀ + n')
        (z + ctorProj (physPoint β (-∑ v ∈ S, ccubeKDelta β (E v)))),
        CCubeHas (E v).1 (E v).2.2 w) ∧
      ∀ (q : ℕ) (Q : List ℕ), m + J₀ ≤ q → q + Q.length ≤ m + J₀ + n' →
        (∀ v ∈ S, CCubeKDisj (E v).1 (E v).2.1 q Q) →
        ((∀ w ∈ ccubeWords (m + J₀ + n')
            (z + ctorProj (physPoint β (-∑ v ∈ S, ccubeKDelta β (E v)))), CCubeHas q Q w) ↔
          ∀ w ∈ ccubeWords (m + J₀ + n') z, CCubeHas q Q w) := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  set k := m + J₀ with hk
  set ρ := ccubeKRem β J₀ c₀ y with hρ
  have hybig : y ∈ ctorBox a ε := fun i => by
    have := hy i; have : 0 < ε := by linarith [abs_nonneg (y i - a i)]
    linarith
  obtain ⟨hρ0, hρ1⟩ := ccubeK_rem_lt_one hmark hybig
  -- the words of `z`
  have hreadz : ∀ w ∈ ccubeWords (k + n') z, w.drop k = ccubeGreedy β n' ρ := by
    rintro w ⟨κ, rfl⟩
    exact ccubeK_marker_reads hP hmark hybig hzy
      (fun j h1 h2 => ccubeK_iterate_ne_zero hgen j h2) κ
  obtain ⟨w₀, hw₀⟩ := hex z
  -- the moved changes on the greedy word
  set L := S.toList.map fun v => ccubeKUp k (E v) with hL
  have hLch : ∀ e ∈ L, CCubeKChange β n' e ∧ CCubeHas e.1 e.2.1 (ccubeGreedy β n' ρ) := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
    rw [Finset.mem_toList] at hv
    obtain ⟨⟨hg, hg', hlen, hpn⟩, hkv, hall⟩ := hE v hv
    refine ⟨⟨hg, hg', hlen, by simp only [ccubeKUp]; omega⟩, ?_⟩
    exact (ccubeK_has_drop (hreadz w₀ hw₀) hkv).1 (hall w₀ hw₀)
  have hLpw : L.Pairwise fun e e' => CCubeKDisj e.1 e.2.1 e'.1 e'.2.1 := by
    rw [hL, List.pairwise_map]
    refine (Finset.nodup_toList S).pairwise_of_forall_ne fun v hv v' hv' hne => ?_
    rw [Finset.mem_toList] at hv hv'
    have h := hdisj v hv v' hv' hne
    have h1 := (hE v hv).2.1
    have h2 := (hE v' hv').2.1
    unfold CCubeKDisj at h ⊢
    simp only [ccubeKUp]
    omega
  obtain ⟨h0', h1', hnew, hother, hrem⟩ := ccubeK_multi_shift hP L ρ hρ0.le hρ1 hLch hLpw
  set D := ∑ v ∈ S, ccubeKDelta β (E v) with hD
  have hsum : (L.map (ccubeKDelta β)).sum = β ^ k * D := by
    rw [hL, List.map_map, hD, Finset.mul_sum, ← Finset.sum_map_toList]
    congr 1
    refine List.map_congr_left fun v hv => ?_
    rw [Finset.mem_toList] at hv
    exact ccubeK_delta_up hβ0 (hE v hv).2.1
  rw [hsum] at h0' h1' hnew hother hrem
  -- the words of the moved point
  have hreadz' : ∀ w ∈ ccubeWords (k + n') (z + ctorProj (physPoint β (-D))),
      w.drop k = ccubeGreedy β n' (ρ + β ^ k * D) := by
    rintro w ⟨κ, rfl⟩
    have hgen' : (betaMap β)^[n'] (ρ + β ^ k * D) ≠ 0 := by rw [hrem]; exact hgen
    exact ccubeK_marker_reads_shift hP hmark hy hzy hsmall
      (fun j h1 h2 => ccubeK_iterate_ne_zero hgen' j h2) κ
  obtain ⟨w₁, hw₁⟩ := hex (z + ctorProj (physPoint β (-D)))
  refine ⟨fun v hv w hw => ?_, fun q Q hq hqn hqd => ?_⟩
  · have hkv := (hE v hv).2.1
    refine (ccubeK_has_drop (hreadz' w hw) hkv).2 ?_
    have := hnew (ccubeKUp k (E v)) (List.mem_map.2 ⟨v, Finset.mem_toList.2 hv, rfl⟩)
    exact this
  · have hiff := hother (q - k) Q (by omega) (by
      intro e he
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
      rw [Finset.mem_toList] at hv
      have h := hqd v hv
      have h1 := (hE v hv).2.1
      unfold CCubeKDisj at h ⊢
      simp only [ccubeKUp]
      omega)
    constructor
    · intro h w hw
      refine (ccubeK_has_drop (hreadz w hw) hq).2 ?_
      exact hiff.1 ((ccubeK_has_drop (hreadz' w₁ hw₁) hq).1 (h w₁ hw₁))
    · intro h w hw
      refine (ccubeK_has_drop (hreadz' w hw) hq).2 ?_
      exact hiff.2 ((ccubeK_has_drop (hreadz w₀ hw₀) hq).1 (h w₀ hw₀))

end GelfondSarnak.PisotNumeration
