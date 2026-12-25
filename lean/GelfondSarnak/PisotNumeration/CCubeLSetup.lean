import GelfondSarnak.PisotNumeration.CCubeLElemGeom

/-!
# The local structure of one list element (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: for one element `(Δ, y₀, u)` of the
list of order-`J` differences, the local structure placed at every centre: the reference windows
of the `J + 1` vertex weights (`ccubeL_ref`), the external changes `E₀` shifted to the common
shift, a chart radius `r₁` and the reference point `ξ` with the direction `υ`, such that the
forward-centre lemma `ccubeL_fw` applies (reading, margin).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:cube (the local structure of one list element). -/
theorem ccubeL_setup (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) (hε : 0 < ε) {J : ℕ}
    {Δ y₀ u : ℝ} (hΔ : 0 < Δ) (hdom : ∀ i : Fin (J + 1), y₀ + (i : ℕ) * u ∈ ccarryDom β Δ)
    {k₀ n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)} {σ : ℝ} (hσ : 0 < σ)
    (hE₀ : ∀ e ∈ E₀, CCubeKChange β n₀ e ∧ ccubeKDelta β e = Δ / β ^ k₀)
    (hu : (J : ℝ) * |u| * (∑ k, |eta β k|) ≤ σ / 2 * β ^ k₀) :
    ∃ (Lc : CCubeLLoc J) (ξ υ : Fin (dimP β) → ℝ) (r₁ : ℝ) (h : ℕ),
      0 < r₁ ∧ CCubeLLocValid β Lc ∧ Lc.ext = E₀.image (ccubeLSh h) ∧ h + n₀ ≤ Lc.len ∧
      (∀ i : Fin (J + 1), (((Lc.ref i).2.2.sum : ℕ) : ℤ) - ((Lc.ref i).2.1.sum : ℕ) =
        ccarryR β Δ (y₀ + (i : ℕ) * u)) ∧
      (∀ i : Fin (J + 1), ∀ (q : CTorV β) (m n : ℕ) (yy : Fin (dimP β) → ℝ),
        (∀ k, |yy k - (ξ k + ((i : ℕ) • υ) k)| < (J + 1) * r₁) →
        (ctorA β)^[m] q = ctorProj yy → m + Lc.len ≤ n →
        ∀ w ∈ ccubeWords n q, CCubeHas (m + (Lc.ref i).1) (Lc.ref i).2.1 w) ∧
      ∀ e : Fin (dimP β) → ℝ, (∀ k, |e k| < (J + 1) * r₁) → ∀ n : ℕ, n ≤ J →
        ∀ k, |(Amul^[h] (e + n • υ)) k| < σ := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨K', len, ref, ξ, r₀, hK', hr₀, hrefc, hread⟩ := ccubeL_ref hP hmark hε hdom k₀
  set h := J₀ + K' - k₀ with hh
  have hkh : k₀ + h = J₀ + K' := by omega
  set lenT := len + h + n₀ with hlenT
  set Lc : CCubeLLoc J := ⟨Δ / β ^ (J₀ + K'), lenT, ref, E₀.image (ccubeLSh h)⟩ with hLc
  obtain ⟨CA, hCA, hCAb⟩ := ctorTor_Amul_iter_bound hP
  set D : ℝ := dimP β * (CA * β ^ h) with hD
  have hD0 : 0 ≤ D := by positivity
  set r₁ := min r₀ (σ / (4 * (J + 1) * (D + 1))) with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr₀ (by positivity)
  set υ : Fin (dimP β) → ℝ := physPoint β (-(u / β ^ (K' + J₀))) with hυ
  refine ⟨Lc, ξ, υ, r₁, h, hr₁0, ⟨by positivity, fun i => ?_, fun e he => ?_⟩, rfl,
    by simp [hLc, hlenT], fun i => (hrefc i).2.2.2, ?_, ?_⟩
  · exact ⟨ccubeL_change_mono (hrefc i).1 (by simp only [hLc, hlenT]; omega), (hrefc i).2.1⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨⟨g1, g2, g3, g4⟩, hd⟩ := hE₀ e' he'
    refine ⟨⟨g1, g2, g3, ?_⟩, ?_⟩
    · simp only [ccubeLSh, hLc, hlenT]; omega
    · simp only [hLc]
      rw [ccubeL_delta_sh hβ0, hd, div_div, ← pow_add, hkh]
  · intro i q m n yy hyy hq hmn
    refine hread i q m n yy (fun k => ?_) hq (by simp [hLc, hlenT] at hmn; omega)
    have e1 : ((i : ℕ) • υ) k = physPoint β (-((i : ℕ) * u / β ^ (K' + J₀))) k := by
      rw [hυ, ccubeL_nsmul_physPoint]; congr 2; ring
    have := hyy k
    rw [e1] at this
    have hJ : (J + 1 : ℝ) * r₁ ≤ (J + 1) * r₀ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    linarith
  · intro e he n hn k
    rw [ctorTor_Amul_iter_add, hυ, ccubeL_nsmul_physPoint, Amul_iterate_physPoint]
    have h1 : |(Amul^[h] e) k| ≤ D * ((J + 1) * r₁) :=
      by simpa [hD, mul_assoc] using hCAb h e ((J + 1) * r₁) (fun k => (he k).le) k
    have h2 : D * ((J + 1) * r₁) ≤ σ / 4 := by
      have : r₁ ≤ σ / (4 * (J + 1) * (D + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have h3 : |physPoint β (β ^ h * (n * -(u / β ^ (K' + J₀)))) k| ≤ σ / 2 := by
      have hpk : 0 < β ^ k₀ := pow_pos hβ0 _
      have e2 : β ^ h * ((n : ℝ) * -(u / β ^ (K' + J₀))) = -(n * u / β ^ k₀) := by
        rw [show K' + J₀ = k₀ + h by omega, pow_add]
        field_simp
      rw [e2]
      refine (ccubeL_physPoint_abs _ k).trans ?_
      rw [abs_neg, abs_div, abs_of_pos hpk, abs_mul, Nat.abs_cast]
      have hn' : (n : ℝ) ≤ J := by exact_mod_cast hn
      have hS0 : 0 ≤ ∑ k, |eta β k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      rw [div_mul_eq_mul_div, div_le_iff₀ hpk]
      have : (n : ℝ) * |u| * (∑ k, |eta β k|) ≤ J * |u| * (∑ k, |eta β k|) := by
        gcongr
      linarith
    calc |(Amul^[h] e + physPoint β (β ^ h * (n * -(u / β ^ (K' + J₀))))) k|
        ≤ |(Amul^[h] e) k| + |physPoint β (β ^ h * (n * -(u / β ^ (K' + J₀)))) k| :=
          abs_add_le _ _
      _ < σ := by linarith

end GelfondSarnak.PisotNumeration
