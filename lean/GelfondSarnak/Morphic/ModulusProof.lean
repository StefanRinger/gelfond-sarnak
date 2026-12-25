import GelfondSarnak.Morphic.ModulusLinear

/-!
# Lemma d:local-modulus

Paper, subsection d:returns, Lemma d:local-modulus: for `ρ > 1`, `θ = log ρ / log Λ` and `z ∈ Z`
there is `A(z) > 0` such that for every active `a` and `0 ≤ α < β ≤ r_a`
`limsup_{u↓0} u^{-θ}∫_α^{β−u}|F_{z,a}(x+u) − F_{z,a}(x)|dx = (β − α)A(z)`.

Here `A(z)` is the upper limit of the ratio `h_{z,a₀}(t) = t^{-θ}∫_0^{r_{a₀}−t}|ΔF|/r_{a₀}` of the
reference letter; the vector convergence of the ratios (`osc_small`) and the inner cells give
`t^{-θ}∫_α^{β−t}|ΔF_{z,a}| = (β − α)h_{z,a₀}(t) + o(1)` (`modH_linear`), so the upper limit of the
left side is `(β − α)A(z)` in the form of `LocalModulus` (an eventual upper bound and arbitrarily
small near-attainers). Positivity is `ratio_pos`.

* `localModulus_holds`: `LocalModulus`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {D : MorphicPresentation}

section Modulus

variable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
  {v : Fin n → D.Letter → ℂ} {C₀ : ℝ}

/-- Inside `[0, r_a)` the graph and its truncation agree, so the modulus integral is an integral
of `incrG`. -/
theorem modH_eq {a : D.Letter} {z : Fin n → ℂ} {α β u : ℝ} (hα : 0 ≤ α) (hβ : β ≤ r a)
    (hu : 0 < u) (huβ : u ≤ β - α) :
    modH (D.graphF a₀ Λ r ρ ζ v a z) (modExp Λ ρ) α β u =
      (u ^ modExp Λ ρ)⁻¹ * ∫ x in α..(β - u), D.incrG a₀ Λ r ρ ζ v a z u x := by
  unfold modH
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  have e1 := graphG_of_mem (a₀ := a₀) (Λ := Λ) (r := r) (ρ := ρ) (ζ := ζ) (v := v) (a := a)
    (z := z) (x := x + u) (by linarith) (by linarith)
  have e2 := graphG_of_mem (a₀ := a₀) (Λ := Λ) (r := r) (ρ := ρ) (ζ := ζ) (v := v) (a := a)
    (z := z) (x := x) (by linarith) (by linarith)
  unfold incrG
  rw [e1, e2]

/-- Paper, proof of Lemma d:local-modulus: `u^{-θ}∫_α^{β−u}|ΔF_{z,a}| = (β − α)h_{z,a₀}(u) + o(1)`
(the difference of the prefix integrals at `β` and `α`, and a boundary piece of length `u`). -/
theorem modH_linear (hG : D.GraphData a₀ Λ r ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ r a) :
    ∀ ε > 0, ∃ τ > 0, ∀ u, 0 < u → u < τ →
      |modH (D.graphF a₀ Λ r ρ ζ v a z) (modExp Λ ρ) α β u -
        (β - α) * D.hRat a₀ Λ r ρ ζ v a₀ z u| ≤ ε := by
  intro ε hε
  set K := D.gBound ρ C₀ v with hKdef
  have hK : 0 ≤ K := gBound_nonneg hG.one_lt
  obtain ⟨τ₁, hτ₁, h₁⟩ := prefix_linear hG ha hz (by linarith) hβ (ε / 3) (by positivity)
  obtain ⟨τ₂, hτ₂, h₂⟩ := prefix_linear hG ha hz hα (by linarith) (ε / 3) (by positivity)
  obtain ⟨τ₃, hτ₃, h₃⟩ := exists_rpow_small hG (c := ε / (3 * (2 * K + 1))) (by positivity)
  refine ⟨min (min τ₁ τ₂) (min τ₃ (β - α)), by
    have : 0 < β - α := by linarith
    positivity, fun u hu0 hu => ?_⟩
  have hu1 : u < τ₁ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu2 : u < τ₂ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hu3 : u < τ₃ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu4 : u < β - α := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [modH_eq hα hβ hu0 hu4.le]
  have hint := fun p q => intervalIntegrable_incrG hG.perron hG.one_lt hG.unit hG.err ha hz u p q
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (α - u)) (hint (α - u) α)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 α) (hint α (β - u))
  have hc0 := integral_incrG_nonneg (a₀ := a₀) (Λ := Λ) (r := r) (ρ := ρ) (ζ := ζ) (v := v)
    (a := a) (z := z) (t := u) (show α - u ≤ α by linarith)
  have hc1 := integral_incrG_le hG.perron hG.one_lt hG.unit hG.err ha hz (t := u)
    (show α - u ≤ α by linarith)
  set A := ∫ x in α..(β - u), D.incrG a₀ Λ r ρ ζ v a z u x with hA
  set Pβ := ∫ x in (0 : ℝ)..(β - u), D.incrG a₀ Λ r ρ ζ v a z u x with hPβ
  set Pα := ∫ x in (0 : ℝ)..(α - u), D.incrG a₀ Λ r ρ ζ v a z u x with hPα
  set Cα := ∫ x in (α - u)..α, D.incrG a₀ Λ r ρ ζ v a z u x with hCα
  set P0 := ∫ x in (0 : ℝ)..α, D.incrG a₀ Λ r ρ ζ v a z u x with hP0
  have hsplit : A = Pβ - Pα - Cα := by linarith
  have hb := h₁ u hu0 hu1
  have ha' := h₂ u hu0 hu2
  rw [← hPβ] at hb
  rw [← hPα] at ha'
  set s := (u ^ modExp Λ ρ)⁻¹ with hs
  have hs0 : 0 ≤ s := inv_nonneg.2 (Real.rpow_nonneg hu0.le _)
  have hq := h₃ u hu0 hu3
  rw [lt_div_iff₀ (by positivity)] at hq
  have hC1 : s * Cα ≤ ε / 3 := by
    have h1 : s * Cα ≤ s * (2 * K * (α - (α - u))) := mul_le_mul_of_nonneg_left hc1 hs0
    have h2 : s * (2 * K * (α - (α - u))) = 2 * K * (s * u) := by ring
    have h3 : 0 ≤ s * u := mul_nonneg hs0 hu0.le
    have h4 : 2 * K * (s * u) ≤ (2 * K + 1) * (s * u) := mul_le_mul_of_nonneg_right (by linarith) h3
    rw [h2] at h1
    linarith
  have hC0 : 0 ≤ s * Cα := mul_nonneg hs0 hc0
  rw [hsplit]
  have e : s * (Pβ - Pα - Cα) - (β - α) * D.hRat a₀ Λ r ρ ζ v a₀ z u =
      (s * Pβ - β * D.hRat a₀ Λ r ρ ζ v a₀ z u) - (s * Pα - α * D.hRat a₀ Λ r ρ ζ v a₀ z u) -
        s * Cα := by ring
  rw [e]
  rw [abs_le] at hb ha' ⊢
  constructor <;> linarith [hb.1, hb.2, ha'.1, ha'.2]

end Modulus

end MorphicPresentation

open MorphicPresentation

/-- Paper, subsection d:returns, Lemma d:local-modulus: for `ρ > 1` and `z ∈ Z` there is
`A(z) > 0` with `limsup_{u↓0} u^{-θ}∫_α^{β−u}|F_{z,a}(x+u) − F_{z,a}(x)|dx = (β − α)A(z)` for every
active `a` and `0 ≤ α < β ≤ r_a`. Here `A(z) = limsup_{t↓0} h_{z,a₀}(t)`; the identity is
`modH_linear` and `A(z) > 0` is `ratio_pos` (the non-vanishing of `g(z)` on the return rows). -/
theorem localModulus_holds : LocalModulus := by
  intro D hD ν _ hν a₀ hgr hmass hpred Λ hΛ r hr0 hr ρ n ζ v hdata hρ z hz
  obtain ⟨heig0, -, hrpos⟩ := D.eigen_of_limit hD ν hν hgr hmass hpred hΛ hr0 hr
  have hP : D.PerronVec a₀ Λ r := ⟨hΛ.1, hrpos, hr0, heig0⟩
  have hT := hν.toMeasurePreserving
  have ha₀ : D.Active a₀ a₀ :=
    D.active_self_of_mass hD ν hT (D.ae_noPred ν hT a₀ hpred) hmass
  obtain ⟨-, hρΛ, hζ, -, heig, ⟨C₀, hC₀⟩, hnv⟩ := hdata
  have hG : D.GraphData a₀ Λ r ρ ζ v C₀ := ⟨hP, hρ, hρΛ, hζ, hC₀, hD, ha₀⟩
  obtain ⟨V, hV, hVz⟩ := hnv z hz
  obtain ⟨κ, hκ, hfreq⟩ := ratio_pos hG heig hz hV hVz
  obtain ⟨U, τU, hτU, -, hUb⟩ := hRat_bounded hG
  have hra₀ := hP.pos a₀ ha₀
  set h : ℝ → ℝ := fun t => D.hRat a₀ Λ r ρ ζ v a₀ z t with hh
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) h :=
    ⟨U, (nhdsGT_basis (0 : ℝ)).eventually_iff.2 ⟨τU, hτU, fun t ht =>
      hUb z hz t ht.1 ht.2.le a₀ ha₀⟩⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) h :=
    isCoboundedUnder_le_of_eventually_le _ (x := 0)
      ((nhdsGT_basis (0 : ℝ)).eventually_iff.2 ⟨r a₀, hra₀, fun t ht =>
        hRat_nonneg hG ha₀ ht.1 ht.2.le⟩)
  set Am := limsup h (𝓝[>] (0 : ℝ)) with hAmdef
  have hAm : κ ≤ Am := by
    refine le_limsup_of_frequently_le ?_ hbdd
    refine (nhdsGT_basis (0 : ℝ)).frequently_iff.2 fun τ hτ => ?_
    obtain ⟨t, ht0, htτ, hκt⟩ := hfreq τ hτ
    exact ⟨t, ⟨ht0, htτ⟩, hκt⟩
  have eθ : Real.log ρ / Real.log Λ = modExp Λ ρ := rfl
  refine ⟨Am, hκ.trans_le hAm, fun a ha α β hα hαβ hβ ε hε => ⟨?_, fun η hη => ?_⟩⟩
  · have hba : 0 < β - α := by linarith
    have hε' : 0 < ε / (2 * (β - α)) := by positivity
    have hev := eventually_lt_of_limsup_lt (show Am < Am + ε / (2 * (β - α)) by linarith) hbdd
    obtain ⟨τ, hτ, hτh⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev
    obtain ⟨τ', hτ', hlin⟩ := modH_linear hG ha hz hα hαβ hβ (ε / 2) (by positivity)
    refine ⟨min τ τ', lt_min hτ hτ', fun u hu0 hu => ?_⟩
    rw [eθ]
    have h1 := hlin u hu0 (hu.trans_le (min_le_right _ _))
    have h2 := hτh ⟨hu0, hu.trans_le (min_le_left _ _)⟩
    simp only [hh] at h2
    have h3 : (β - α) * D.hRat a₀ Λ r ρ ζ v a₀ z u ≤
        (β - α) * (Am + ε / (2 * (β - α))) := mul_le_mul_of_nonneg_left h2.le hba.le
    have h4 : (β - α) * (ε / (2 * (β - α))) = ε / 2 := by field_simp
    rw [abs_le] at h1
    nlinarith [h1.2]
  · have hba : 0 < β - α := by linarith
    have hε' : 0 < ε / (2 * (β - α)) := by positivity
    have hfr := frequently_lt_of_lt_limsup hcobdd (show Am - ε / (2 * (β - α)) < Am by linarith)
    obtain ⟨τ', hτ', hlin⟩ := modH_linear hG ha hz hα hαβ hβ (ε / 2) (by positivity)
    obtain ⟨u, ⟨hu0, hu⟩, hhu⟩ :=
      (nhdsGT_basis (0 : ℝ)).frequently_iff.1 hfr (min η τ') (lt_min hη hτ')
    refine ⟨u, hu0, hu.trans_le (min_le_left _ _), ?_⟩
    rw [eθ]
    have h1 := hlin u hu0 (hu.trans_le (min_le_right _ _))
    simp only [hh] at hhu
    have h3 : (β - α) * (Am - ε / (2 * (β - α))) ≤
        (β - α) * D.hRat a₀ Λ r ρ ζ v a₀ z u := mul_le_mul_of_nonneg_left hhu.le hba.le
    have h4 : (β - α) * (ε / (2 * (β - α))) = ε / 2 := by field_simp
    rw [abs_le] at h1
    nlinarith [h1.1]

end

end GelfondSarnak.Morphic
