import GelfondSarnak.PisotNumeration.CMatKBox
import GelfondSarnak.PisotNumeration.CCubeLExt

/-!
# Robust resets (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "Put a reset in every window
word". Outside a set of small measure a point of the torus has, in all codings of all nearby
points, a given guarded word (a reset) at one of finitely many places.

* `cmatK_reset_fam`: robust resets: for a guarded word `X` and `a₀ > 0` there are a depth `n₀`,
  finitely many places, an open set `O` with `vol Oᶜ ≤ a₀` and a radius `σ` such that for every
  `p ∈ O` some place carries `X` in all codings of depth `n₀` of all points `σ`-close to `p`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:matrix-cube (robust resets). -/
theorem cmatK_reset_fam (hW : WeakFiniteness) (hP : IsPisot β) {X : List ℕ}
    (hX : CCubeGuarded β X) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ (n₀ : ℕ) (Rq : Finset ℕ) (O : Set (CTorV β)) (σ : ℝ),
      0 < σ ∧ IsOpen O ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧ (∀ q ∈ Rq, q + X.length ≤ n₀) ∧
      ∀ p ∈ O, ∃ q ∈ Rq, ∀ p' : CTorV β, (∀ i, dist (p' i) (p i) < σ) →
        ∀ w ∈ ccubeWords n₀ p', CCubeHas q X w := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨J₀, a, ε, c₀, -, hε, -, -, hmark⟩ := ccubeK_marker_of (ctor_marker hW hP)
  obtain ⟨ξz, rz, nz, hrz, hzbox⟩ := cmatK_word_box hP hmark hε hX
  set Bz : Set (CTorV β) := ctorProj '' ctorBox ξz rz with hBz
  obtain ⟨ch, Ch, hch, Uh, hUh⟩ := ccubeL_hits hP Bz (ctorTor_box_isOpen ξz rz)
    (ctorTor_box_measure_pos ξz hrz)
  obtain ⟨cw, Cw, hcw, Uw, hUw⟩ := ctor_window_a hW hP 1 zero_le_one
  have hpos2 : 0 < a₀ / 2 := by positivity
  obtain ⟨U₁, hU₁⟩ := ccubeL_eventually_small hβ Cw cw hcw hpos2
  obtain ⟨U₂, hU₂⟩ := ccubeL_eventually_small hβ Ch ch hch hpos2
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = Uh + Uw + U₁ + U₂ + 4 * (J₀ + nz + X.length) + 4 := ⟨_, rfl⟩
  set σ : ℝ := ((β : ℝ) ^ U) ^ (-10 : ℝ) with hσd
  have hσ : 0 < σ := Real.rpow_pos_of_pos (pow_pos hβ0 _) _
  obtain ⟨E₁, hE₁, hE₁r⟩ := hUw U (by omega)
  set Z : Set (CTorV β) := {q | ∀ k : ℕ, k ≤ U / 4 → (ctorA β)^[U + k] q ∉ Bz} with hZd
  have hZ := hUh U (by omega) U
  set Bad : Set (CTorV β) := E₁ ∪ Z with hBad
  set O : Set (CTorV β) := ⋃ q ∈ Badᶜ, {p : CTorV β | ∀ i, dist (p i) (q i) < σ / 2} with hO
  refine ⟨2 * U, (Finset.range (U / 4 + 1)).image fun k => U + k + J₀ + nz, O, σ / 2,
    by positivity, isOpen_biUnion fun q _ => ccubeL_nbhd_isOpen q _, ?_, ?_, ?_⟩
  · have hsub : Oᶜ ⊆ Bad := by
      intro p hp
      by_contra hpb
      exact hp (Set.mem_iUnion₂.2 ⟨p, hpb, fun i => by rw [dist_self]; positivity⟩)
    have h1 : volume E₁ ≤ ENNReal.ofReal (a₀ / 2) :=
      hE₁.trans (ENNReal.ofReal_le_ofReal (hU₁ U (by omega)))
    have h2 : volume Z ≤ ENNReal.ofReal (a₀ / 2) :=
      hZ.trans (ENNReal.ofReal_le_ofReal (hU₂ U (by omega)))
    calc volume Oᶜ ≤ volume Bad := measure_mono hsub
      _ ≤ volume E₁ + volume Z := measure_union_le _ _
      _ ≤ ENNReal.ofReal (a₀ / 2) + ENNReal.ofReal (a₀ / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal a₀ := by
        rw [← ENNReal.ofReal_add hpos2.le hpos2.le]; congr 1; ring
  · intro q hq
    simp only [Finset.mem_image, Finset.mem_range] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    omega
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 hp
    simp only [hBad, Set.mem_compl_iff, Set.mem_union, not_or] at hq
    obtain ⟨hq1, hq2⟩ := hq
    simp only [hZd, Set.mem_ofPred_eq, not_forall, not_not] at hq2
    obtain ⟨k, hk, hkB⟩ := hq2
    have hz := hzbox q (U + k) (2 * U) hkB (by omega)
    obtain ⟨wr, hwr⟩ := hE₁r q hq1
    refine ⟨U + k + J₀ + nz, Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩,
      fun p' hp' w hw => ?_⟩
    obtain ⟨κ', rfl⟩ := hw
    obtain ⟨w₀, κ₀, rfl⟩ := ccubeK_codings_exist hP (2 * U) q
    have hd' : κ'.word.drop U = wr := hwr p' (fun i => by
      rw [one_mul]
      have h1 := hp' i
      have h2 := hpq i
      have h3 := dist_triangle (p' i) (p i) (q i)
      linarith) κ'
    have hd₀ : κ₀.word.drop U = wr := hwr q (fun i => by rw [dist_self]; positivity) κ₀
    refine ccubeL_has_of_agree (u := U) (U := U) (w := κ₀.word) ?_ (by omega) (by omega)
      (hz _ ⟨κ₀, rfl⟩)
    rw [hd₀, hd']

end GelfondSarnak.PisotNumeration
