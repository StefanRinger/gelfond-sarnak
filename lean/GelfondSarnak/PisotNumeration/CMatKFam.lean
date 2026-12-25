import GelfondSarnak.PisotNumeration.CMatKReset
import GelfondSarnak.PisotNumeration.CMatKExt
import GelfondSarnak.PisotNumeration.CCubeLNorm
import GelfondSarnak.Pisot.CodeFormula

/-!
# Robust change families (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: for every elementary
displacement of the class (the `a`- and the `τ`-change of a slot) and for the resets, outside a
set of small measure every point of the torus contains, robustly, a guarded change realizing the
displacement.

* `CMatKRob`: a robust family of changes with displacement `d`.
* `cmatK_rob_reset`: robust resets as changes `(q, X, X)` of displacement `0`.
* `cmatK_diffVec`: the integer vector of a difference of digit-word values, with conjugates
  bounded by `2 ccubeLBc`.
* `cmatK_rob_has`: a robust family applied at a point of a chart.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- A robust family of changes with displacement `d`: the changes are guarded and of depth at
most `n₀`, and every point of the open set `O` has a change of the family, robustly within
`σ`. -/
def CMatKRob (n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ)) (O : Set (CTorV β)) (σ d : ℝ) :
    Prop :=
  0 < σ ∧ IsOpen O ∧ (∀ e ∈ E₀, CCubeKChange β n₀ e ∧ ccubeKDelta β e = d) ∧
    ∀ p ∈ O, ∃ e ∈ E₀, ∀ p' : CTorV β, (∀ i, dist (p' i) (p i) < σ) →
      ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w

theorem cmatK_rob_reset (hW : WeakFiniteness) (hP : IsPisot β) {X : List ℕ}
    (hX : CCubeGuarded β X) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ (n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ)) (O : Set (CTorV β)) (σ : ℝ),
      CMatKRob β n₀ E₀ O σ 0 ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧ ∀ e ∈ E₀, e.2.1 = X := by
  classical
  obtain ⟨n₀, Rq, O, σ, hσ, hO, hOc, hRq, hp⟩ := cmatK_reset_fam hW hP hX ha₀
  refine ⟨n₀, Rq.image fun q => (q, X, X), O, σ, ⟨hσ, hO, fun e he => ?_, fun p hp' => ?_⟩, hOc,
    fun e he => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    exact ⟨⟨hX, hX, rfl, hRq q hq⟩, by simp [ccubeKDelta]⟩
  · obtain ⟨q, hq, h⟩ := hp p hp'
    exact ⟨(q, X, X), Finset.mem_image.2 ⟨q, hq, rfl⟩, h⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he
    rfl

/-- A shifted robust family. -/
theorem cmatK_rob_delta_sh (hβ0 : 0 < β) {n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)}
    {O : Set (CTorV β)} {σ d : ℝ} (hR : CMatKRob β n₀ E₀ O σ d) (h : ℕ) :
    ∀ ch ∈ E₀.image (ccubeLSh h), CCubeGuarded β ch.2.1 ∧ CCubeGuarded β ch.2.2 ∧
      ch.2.2.length = ch.2.1.length ∧ h ≤ ch.1 ∧ ch.1 + ch.2.1.length ≤ h + n₀ ∧
      ccubeKDelta β ch = d / β ^ h := by
  classical
  intro ch hch
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hch
  obtain ⟨⟨g1, g2, g3, g4⟩, hd⟩ := hR.2.2.1 e he
  refine ⟨g1, g2, g3, by simp [ccubeLSh], by simp [ccubeLSh]; omega, ?_⟩
  rw [ccubeL_delta_sh hβ0, hd]

/-- A robust family applied at a point of a chart: if `A^m q` is close to a point of `O`, all
codings of `q` contain the shifted change. -/
theorem cmatK_rob_has (hP : IsPisot β) {n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)}
    {O : Set (CTorV β)} {σ d : ℝ} (hR : CMatKRob β n₀ E₀ O σ d) {p q : CTorV β} (hp : p ∈ O)
    {m n : ℕ} (hmn : m + n₀ ≤ n) (hq : ∀ i, dist (((ctorA β)^[m] q) i) (p i) < σ) :
    ∃ e ∈ E₀, ∀ w ∈ ccubeWords n q, CCubeHas (m + e.1) e.2.1 w := by
  obtain ⟨e, he, h⟩ := hR.2.2.2 p hp
  refine ⟨e, he, ccubeL_has_of_restrict hP hmn (hR.2.2.1 e he).1.2.2.2 (h _ hq)⟩

/-- The integer vector of a difference of digit-word values. -/
theorem cmatK_diffVec (hP : IsPisot β) {w w' : List ℕ} (hw : ∀ d ∈ w, d ≤ ⌊β⌋₊)
    (hw' : ∀ d ∈ w', d ≤ ⌊β⌋₊) :
    ∃ cz : Fin (dimP β) → ℤ, phys β (fun k => (cz k : ℝ)) = hornerR β w - hornerR β w' ∧
      ∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (cz k : ℝ))‖ ≤ 2 * ccubeLBc β := by
  obtain ⟨c, hc⟩ := ctorTor_hornerK_coords (β := β) w
  obtain ⟨c', hc'⟩ := ctorTor_hornerK_coords (β := β) w'
  refine ⟨c - c', ?_, fun σ hσ => ?_⟩
  · have h1 : phys β (fun k => ((c - c') k : ℝ)) =
        phys β (fun k => (c k : ℝ)) - phys β (fun k => (c' k : ℝ)) := by
      rw [phys_intVec, phys_intVec, phys_intVec, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
    rw [h1, phys_intVec, phys_intVec, ← coe_ofCoords, ← coe_ofCoords, hc, hc', coe_hornerK,
      coe_hornerK]
  · have h1 : conjF β σ (fun k => ((c - c') k : ℝ)) =
        conjF β σ (fun k => (c k : ℝ)) - conjF β σ (fun k => (c' k : ℝ)) := by
      rw [← conjF_sub]; congr 1; funext k; simp
    rw [h1, conjF_intVec, conjF_intVec, hc, hc']
    have hB : ∀ l : List ℕ, (∀ d ∈ l, d ≤ ⌊β⌋₊) → ‖σ (hornerK β l)‖ ≤ ccubeLBc β := by
      intro l hl
      refine (norm_emb_hornerK_le hP σ hσ hl).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun σ : Emb β => |(⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
    calc ‖σ (hornerK β w) - σ (hornerK β w')‖ ≤ ‖σ (hornerK β w)‖ + ‖σ (hornerK β w')‖ :=
          norm_sub_le _ _
      _ ≤ ccubeLBc β + ccubeLBc β := add_le_add (hB w hw) (hB w' hw')
      _ = 2 * ccubeLBc β := by ring

omit [Fact (IsIntegral ℤ β)] in
theorem cmatK_hornerR_zeros (w : List ℕ) (j : ℕ) :
    hornerR β (w ++ List.replicate j 0) = β ^ j * hornerR β w := by
  rw [hornerR_append', hornerR_replicate_zero, List.length_replicate]
  ring

/-- Paper: c:matrix-cube (uniform robust families of changes for normalized displacements). -/
theorem cmatK_rob_unif (hW : WeakFiniteness) (hP : IsPisot β) {a₀ : ℝ} (ha₀ : 0 < a₀) {B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) :
    ∃ U' : ℕ, ∀ Δ : ℝ, 1 ≤ Δ → ∀ cz : Fin (dimP β) → ℤ, phys β (fun k => (cz k : ℝ)) = Δ →
      (∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (cz k : ℝ))‖ ≤ B₀) →
      ∃ (k₀ n₀ : ℕ) (E₀ : Finset (ℕ × List ℕ × List ℕ)) (O : Set (CTorV β)) (σ : ℝ),
        CMatKRob β n₀ E₀ O σ (Δ / β ^ k₀) ∧ volume Oᶜ ≤ ENNReal.ofReal a₀ ∧
        ∀ e ∈ E₀, β ^ k₀ ≤ Δ * β ^ (e.1 + U') := by
  obtain ⟨U', hU'⟩ := cmatK_ext_unif hW hP ha₀ hB₀
  refine ⟨U', fun Δ hΔ cz hcz hconj => ?_⟩
  obtain ⟨k₀, n₀, E₀, O, σ, hσ, hO, hOc, hE, hp⟩ := hU' Δ hΔ cz hcz hconj
  exact ⟨k₀, n₀, E₀, O, σ, ⟨hσ, hO, fun e he => ⟨(hE e he).1, (hE e he).2.1⟩, hp⟩, hOc,
    fun e he => (hE e he).2.2⟩

/-- Normalization of a displacement `δ > 0` with `β^M δ ∈ ℤ[β]`: an integer vector of `β^j δ ≥ 1`.
-/
theorem cmatK_norm_vec (hβ : 1 < β) {δ : ℝ} (hδ : 0 < δ) {M : ℕ}
    (hM : β ^ M * δ ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    ∃ (j : ℕ) (cz : Fin (dimP β) → ℤ) (B : ℝ), 1 ≤ β ^ j * δ ∧
      phys β (fun k => (cz k : ℝ)) = β ^ j * δ ∧ 0 ≤ B ∧
      ∀ σ : Emb β, σ ≠ realEmb β → ‖conjF β σ (fun k => (cz k : ℝ))‖ ≤ B := by
  classical
  have hβ0 : 0 < β := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (β ^ M * δ)) hβ
  have hpos : 0 < β ^ M * δ := by positivity
  have hb : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.self_mem_adjoin_singleton ℤ β
  have hmem : β ^ (n + M) * δ ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
    have e : β ^ (n + M) * δ = β ^ n * (β ^ M * δ) := by rw [pow_add]; ring
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb n) hM
  obtain ⟨c, hc⟩ := exists_int_coords (β := β) hmem
  refine ⟨n + M, c, ∑ σ : Emb β, ‖conjF β σ (fun k => (c k : ℝ))‖, ?_, by rw [phys_intVec, hc],
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun σ _ => Finset.single_le_sum
      (f := fun σ : Emb β => ‖conjF β σ (fun k => (c k : ℝ))‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ σ)⟩
  rw [pow_add, mul_assoc]
  have h1 : 1 / (β ^ M * δ) * (β ^ M * δ) = 1 := by field_simp
  nlinarith

end GelfondSarnak.PisotNumeration
