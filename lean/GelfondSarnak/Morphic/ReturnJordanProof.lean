import GelfondSarnak.Morphic.ReturnJordanDecomp
import GelfondSarnak.Morphic.DominantGrowth
import GelfondSarnak.Morphic.PerronCells

/-!
# Proof of `ReturnJordan`

Paper, subsection d:returns: "For the remaining roots, write the dominant part of the
recurrence as `VL_m = Λ^m Vr + m^h ρ^m Σ_i ζ_i^m g_i(V) + o(m^hρ^m)` with the `ζ_i` distinct of
modulus one and `g_i ≠ 0` on `𝓡`."

* `returnSpaceC_support`: `𝓡_ℂ` lives on letters reachable from `a₀`;
* `tendsto_seqC_sub`: `Λ^{-m}(VL_m − Λ^m Vr) → 0` on `𝓡_ℂ` (d:tile-growth on the
  active letters, d:dominant-component in growth form on the strict descendants);
* `returnJordan_core`: the Jordan analysis on `𝓡_ℂ` (`Λ` simple and dominant, `ρ` the
  largest modulus of the other roots, `h` the largest Jordan index at modulus `ρ`, the
  eigenfunctionals `g_i`);
* `returnJordan_holds : ReturnJordan`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset Polynomial

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {D : MorphicPresentation}

theorem returnSpaceC_support {a₀ : D.Letter} {x : D.Letter → ℂ} (hx : x ∈ D.returnSpaceC a₀)
    (c : D.Letter) (hc : ¬ D.Reaches a₀ c) : x c = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨V, hV, rfl⟩ := hy
    simp [castC, D.returnSpace_support (Submodule.subset_span hV) c hc]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- `V ↦ Vr` on `𝓡_ℂ`. -/
def rDot (a₀ : D.Letter) (r : D.Letter → ℝ) (x : D.returnSpaceC a₀) : ℂ :=
  ∑ c, (x : D.Letter → ℂ) c * (r c : ℂ)

theorem tendsto_seqC_sub {a₀ : D.Letter} {Λ : ℝ} (hΛ : 1 < Λ) {r : D.Letter → ℝ}
    (hlet : ∀ c, D.Reaches a₀ c →
      Tendsto (fun m : ℕ => ((D.tile m c).length : ℝ) / Λ ^ m) atTop (𝓝 (r c)))
    (x : D.returnSpaceC a₀) :
    Tendsto (fun m : ℕ => (D.seqC a₀ x m - (Λ : ℂ) ^ m * rDot a₀ r x) / (Λ : ℂ) ^ m)
      atTop (𝓝 0) := by
  have hΛ0 : (Λ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Λ ≠ 0)
  have hterm : ∀ c, Tendsto (fun m : ℕ => (x : D.Letter → ℂ) c *
      ((((D.tile m c).length : ℝ) / Λ ^ m - r c : ℝ) : ℂ)) atTop (𝓝 0) := by
    intro c
    by_cases hxc : (x : D.Letter → ℂ) c = 0
    · simp only [hxc, zero_mul]
      exact tendsto_const_nhds
    · have hreach : D.Reaches a₀ c := by
        by_contra hn
        exact hxc (returnSpaceC_support x.2 c hn)
      have h1 := (hlet c hreach).sub_const (r c)
      rw [sub_self] at h1
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      have h3 := h2.const_mul ((x : D.Letter → ℂ) c)
      rw [mul_zero] at h3
      exact h3
  have hsum := tendsto_finsetSum (Finset.univ : Finset D.Letter) fun c _ => hterm c
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr fun m => ?_
  have hpow : (Λ : ℂ) ^ m ≠ 0 := pow_ne_zero _ hΛ0
  rw [seqC, rDot, sub_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  field_simp

set_option maxHeartbeats 2000000 in
/-- The Jordan analysis of `VL_m` on `𝓡_ℂ`. -/
theorem returnJordan_core (a₀ : D.Letter) {Λ : ℝ} (hΛ : 1 < Λ) (r : D.Letter → ℝ)
    (hlim : ∀ x : D.returnSpaceC a₀, Tendsto (fun m : ℕ =>
      (D.seqC a₀ x m - (Λ : ℂ) ^ m * rDot a₀ r x) / (Λ : ℂ) ^ m) atTop (𝓝 0))
    (hroot : ∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) :
    ∃ (ρ : ℝ) (h n : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ),
      1 ≤ ρ ∧ ρ < Λ ∧ 0 < n ∧ (∀ i, ‖ζ i‖ = 1) ∧ Function.Injective ζ ∧
      (∀ V ∈ D.returnRows a₀, ∀ i,
        ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c =
          ρ * ζ i * ∑ c, (V c : ℂ) * v i c) ∧
      (∀ i, ∃ V ∈ D.returnRows a₀, ∑ c, (V c : ℂ) * v i c ≠ 0) ∧
      ∀ V ∈ D.returnRows a₀,
        Tendsto (fun m : ℕ =>
          (((∑ c, (V c : ℝ) * ((D.tile m c).length : ℝ) - Λ ^ m * ∑ c, (V c : ℝ) * r c) /
            ((m : ℝ) ^ h * ρ ^ m) : ℝ) : ℂ) -
          ∑ i, ζ i ^ m * ∑ c, (V c : ℂ) * v i c) atTop (𝓝 0) := by
  classical
  set S := (D.decomp a₀).support with hS
  set K := D.jdim a₀ with hK
  set S' := insert (Λ : ℂ) S with hS'
  have hΛpos : 0 < Λ := by linarith
  have hnormΛ : ‖(Λ : ℂ)‖ = Λ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛpos]
  -- the coefficients of `VL_m − Λ^m Vr`
  set cx : D.returnSpaceC a₀ → ℂ → ℕ → ℂ := fun x α j =>
    D.coef a₀ α j x - (if α = (Λ : ℂ) ∧ j = 0 then rDot a₀ r x else 0) with hcx
  have hident : ∀ x m, ∑ α ∈ S', ∑ j ∈ range (K + 1),
      ((m.choose j : ℕ) : ℂ) * α ^ (m - j) * cx x α j =
        D.seqC a₀ x m - (Λ : ℂ) ^ m * rDot a₀ r x := by
    intro x m
    have ha : ∑ α ∈ S', ∑ j ∈ range (K + 1),
        ((m.choose j : ℕ) : ℂ) * α ^ (m - j) * D.coef a₀ α j x = D.seqC a₀ x m := by
      rw [seqC_expand]
      symm
      refine Finset.sum_subset (Finset.subset_insert _ _) fun α _ hα => ?_
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coef_of_not_mem hα, LinearMap.zero_apply, mul_zero]
    have hb : ∑ α ∈ S', ∑ j ∈ range (K + 1), ((m.choose j : ℕ) : ℂ) * α ^ (m - j) *
        (if α = (Λ : ℂ) ∧ j = 0 then rDot a₀ r x else 0) = (Λ : ℂ) ^ m * rDot a₀ r x := by
      rw [Finset.sum_eq_single_of_mem (Λ : ℂ) (Finset.mem_insert_self _ _)]
      · rw [Finset.sum_eq_single_of_mem 0 (by simp)]
        · simp
        · intro j _ hj
          simp [hj]
      · intro α _ hα
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hα]
    rw [← ha, ← hb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hcx]
    ring
  -- `Λ` is simple and dominant
  have hvan : ∀ x, ∀ α ∈ S', Λ ≤ ‖α‖ → ∀ j < K + 1, cx x α j = 0 := by
    intro x
    refine coeff_vanish hΛpos (cx x) ?_
    exact (hlim x).congr fun m => by rw [hident]
  have hΛzero : ∀ x, ∀ j < K + 1, cx x (Λ : ℂ) j = 0 := fun x j hj =>
    hvan x (Λ : ℂ) (Finset.mem_insert_self _ _) (by rw [hnormΛ]) j hj
  have hsmall : ∀ α ∈ S, α ≠ (Λ : ℂ) → ‖α‖ < Λ := by
    intro α hα hαΛ
    by_contra hge
    push Not at hge
    have h0 : D.decomp a₀ α = 0 := by
      refine LinearMap.ext fun x => ?_
      have := hvan x α (Finset.mem_insert_of_mem hα) hge 0 (Nat.succ_pos _)
      simp only [hcx, hαΛ, false_and, ite_false, sub_zero, coef_zero] at this
      simpa using this
    exact (Finsupp.mem_support_iff.mp hα) h0
  -- `ρ`: the largest modulus of the other roots
  obtain ⟨z, hzR, hzΛ, hz1⟩ := hroot
  have hzS : z ∈ S := mem_support_of_returnRoots hzR
  set Sne := S.filter (fun α => α ≠ (Λ : ℂ)) with hSne
  have hzSne : z ∈ Sne := Finset.mem_filter.mpr ⟨hzS, hzΛ⟩
  obtain ⟨α₁, hα₁, hmax₁⟩ := Sne.exists_max_image (fun α => ‖α‖) ⟨z, hzSne⟩
  set ρ := ‖α₁‖ with hρdef
  have hα₁S : α₁ ∈ S := (Finset.mem_filter.mp hα₁).1
  have hα₁Λ : α₁ ≠ (Λ : ℂ) := (Finset.mem_filter.mp hα₁).2
  have hρ1 : 1 ≤ ρ := hz1.trans (hmax₁ z hzSne)
  have hρΛ : ρ < Λ := hsmall α₁ hα₁S hα₁Λ
  have hρpos : 0 < ρ := by linarith
  have hle_ρ : ∀ α ∈ S, α ≠ (Λ : ℂ) → ‖α‖ ≤ ρ := fun α hα hαΛ =>
    hmax₁ α (Finset.mem_filter.mpr ⟨hα, hαΛ⟩)
  -- `h`: the largest Jordan index at modulus `ρ`
  set P := ((S.filter (fun α => α ≠ (Λ : ℂ) ∧ ‖α‖ = ρ)) ×ˢ range (K + 1)).filter
    (fun p : ℂ × ℕ => D.coef a₀ p.1 p.2 ≠ 0) with hP
  have hPmem : ∀ p : ℂ × ℕ, p ∈ P ↔
      ((p.1 ∈ S ∧ p.1 ≠ (Λ : ℂ) ∧ ‖p.1‖ = ρ) ∧ p.2 < K + 1) ∧ D.coef a₀ p.1 p.2 ≠ 0 := by
    intro p
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have hα₁coef : D.coef a₀ α₁ 0 ≠ 0 := by
    rw [coef_zero]
    exact Finsupp.mem_support_iff.mp hα₁S
  have hPne : P.Nonempty :=
    ⟨(α₁, 0), (hPmem _).mpr ⟨⟨⟨hα₁S, hα₁Λ, rfl⟩, Nat.succ_pos _⟩, hα₁coef⟩⟩
  obtain ⟨p₀, hp₀, hmax₂⟩ := P.exists_max_image (fun p => p.2) hPne
  set H := p₀.2 with hHdef
  obtain ⟨⟨⟨hp₀S, hp₀Λ, hp₀ρ⟩, hHK⟩, hp₀c⟩ := (hPmem p₀).mp hp₀
  have hdegmax : ∀ α ∈ S, α ≠ (Λ : ℂ) → ‖α‖ = ρ → ∀ j, D.coef a₀ α j ≠ 0 → j ≤ H := by
    intro α hα hαΛ hαρ j hj
    by_cases hjK : j < K + 1
    · exact hmax₂ (α, j) ((hPmem _).mpr ⟨⟨⟨hα, hαΛ, hαρ⟩, hjK⟩, hj⟩)
    · exact absurd (coef_kill (by omega)) hj
  -- the retained characters
  set Sρ := S.filter (fun α => α ≠ (Λ : ℂ) ∧ ‖α‖ = ρ ∧ D.coef a₀ α H ≠ 0) with hSρ
  have hSρmem : ∀ α, α ∈ Sρ ↔ α ∈ S ∧ α ≠ (Λ : ℂ) ∧ ‖α‖ = ρ ∧ D.coef a₀ α H ≠ 0 := fun α => by
    simp only [hSρ, Finset.mem_filter]
  have hp₀Sρ : p₀.1 ∈ Sρ := (hSρmem _).mpr ⟨hp₀S, hp₀Λ, hp₀ρ, hp₀c⟩
  have hnpos : 0 < Sρ.card := Finset.card_pos.mpr ⟨_, hp₀Sρ⟩
  set e := Sρ.equivFin with he
  set αf : Fin Sρ.card → ℂ := fun i => ((e.symm i : Sρ) : ℂ) with hαf
  have hαfmem : ∀ i, αf i ∈ S ∧ αf i ≠ (Λ : ℂ) ∧ ‖αf i‖ = ρ ∧ D.coef a₀ (αf i) H ≠ 0 :=
    fun i => (hSρmem _).mp (e.symm i).2
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
  have hζnorm : ∀ i, ‖(fun i => αf i / (ρ : ℂ)) i‖ = 1 := by
    intro i
    simp only
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, (hαfmem i).2.2.1,
      div_self hρpos.ne']
  have hζinj : Function.Injective (fun i => αf i / (ρ : ℂ)) := by
    intro i j hij
    have hij' : αf i = αf j := (div_left_inj' hρC).mp hij
    exact e.symm.injective (Subtype.ext hij')
  -- the eigenfunctionals `g_i`
  have hαf0 : ∀ i, αf i ≠ 0 := by
    intro i h0
    have := (hαfmem i).2.2.1
    rw [h0, norm_zero] at this
    linarith
  have hscal : ∀ i, αf i ^ H * (H.factorial : ℂ) ≠ 0 := fun i =>
    mul_ne_zero (pow_ne_zero _ (hαf0 i)) (by exact_mod_cast (Nat.factorial_pos H).ne')
  set φ : Fin Sρ.card → Module.Dual ℂ (D.returnSpaceC a₀) := fun i =>
    (αf i ^ H * (H.factorial : ℂ))⁻¹ • D.coef a₀ (αf i) H with hφ
  have hφeig : ∀ i x, φ i (D.retT a₀ x) = αf i * φ i x := by
    intro i x
    have hkill : D.coef a₀ (αf i) (H + 1) = 0 := by
      by_contra hne
      have := hdegmax (αf i) (hαfmem i).1 (hαfmem i).2.1 (hαfmem i).2.2.1 (H + 1) hne
      omega
    have hU := retU_coef (D := D) a₀ (αf i) H
    rw [hkill, add_zero] at hU
    have hx := congrArg (fun ψ : Module.Dual ℂ (D.returnSpaceC a₀) => ψ x) hU
    simp only [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul] at hx
    simp only [hφ, LinearMap.smul_apply, smul_eq_mul, hx]
    ring
  have hext : ∀ i, ∃ g : (D.Letter → ℂ) →ₗ[ℂ] ℂ, g.comp (D.returnSpaceC a₀).subtype = φ i :=
    fun i => LinearMap.exists_extend (φ i)
  choose g hg using hext
  set v : Fin Sρ.card → D.Letter → ℂ := fun i c => g i (fun j => if c = j then 1 else 0) with hv
  have hgsum : ∀ i (y : D.Letter → ℂ), ∑ c, y c * v i c = g i y := by
    intro i y
    rw [LinearMap.pi_apply_eq_sum_univ (g i) y]
    simp only [hv, smul_eq_mul]
  have hgW : ∀ i (x : D.returnSpaceC a₀), g i x = φ i x := by
    intro i x
    rw [← hg i]
    rfl
  have hgV : ∀ i {V : D.Letter → ℚ} (hV : V ∈ D.returnSpace a₀),
      ∑ c, (V c : ℂ) * v i c = φ i ⟨D.castC V, D.castC_mem hV⟩ := by
    intro i V hV
    rw [← hgW]
    exact hgsum i (D.castC V)
  refine ⟨ρ, H, Sρ.card, fun i => αf i / (ρ : ℂ), v, hρ1, hρΛ, hnpos, hζnorm, hζinj, ?_, ?_, ?_⟩
  · -- the eigen relation
    intro V hV i
    have hVs : V ∈ D.returnSpace a₀ := Submodule.subset_span hV
    have hrow : (fun c => ∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) =
        ((D.retT a₀ ⟨D.castC V, D.castC_mem hVs⟩ : D.returnSpaceC a₀) : D.Letter → ℂ) := by
      funext c
      show _ = D.rmulC (D.castC V) c
      simp [rmulC, castC, incC, Matrix.vecMul, dotProduct]
    have h1 : ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c =
        g i ((D.retT a₀ ⟨D.castC V, D.castC_mem hVs⟩ : D.returnSpaceC a₀) : D.Letter → ℂ) := by
      rw [← hrow]
      exact hgsum i _
    rw [h1, hgW, hφeig, hgV i hVs]
    field_simp
  · -- non-vanishing on the return rows
    intro i
    by_contra hall
    push Not at hall
    have hz : φ i = 0 := by
      apply dual_eq_zero_of_gen
      intro V hV
      rw [← hgV i (Submodule.subset_span hV)]
      exact hall V hV
    have hc0 : D.coef a₀ (αf i) H = 0 := by
      have h' := congrArg (fun ψ => (αf i ^ H * (H.factorial : ℂ)) • ψ) hz
      simp only [hφ, smul_smul, mul_inv_cancel₀ (hscal i), one_smul, smul_zero] at h'
      exact h'
    exact (hαfmem i).2.2.2 hc0
  · -- the asymptotic
    intro V hV
    have hVs : V ∈ D.returnSpace a₀ := Submodule.subset_span hV
    set x : D.returnSpaceC a₀ := ⟨D.castC V, D.castC_mem hVs⟩ with hx
    have hmod : ∀ α ∈ S', ∀ j < K + 1, cx x α j ≠ 0 → ‖α‖ ≤ ρ := by
      intro α hα j hj hc
      by_cases hαΛ : α = (Λ : ℂ)
      · subst hαΛ
        exact absurd (hΛzero x j hj) hc
      · exact hle_ρ α ((Finset.mem_insert.mp hα).resolve_left hαΛ) hαΛ
    have hdeg : ∀ α ∈ S', ‖α‖ = ρ → ∀ j < K + 1, cx x α j ≠ 0 → j ≤ H := by
      intro α hα hαρ j hj hc
      by_cases hαΛ : α = (Λ : ℂ)
      · subst hαΛ
        exact absurd (hΛzero x j hj) hc
      · have hαS := (Finset.mem_insert.mp hα).resolve_left hαΛ
        refine hdegmax α hαS hαΛ hαρ j fun h0 => hc ?_
        simp [hcx, hαΛ, h0]
    have hlead := leading_term hρpos (cx x) hmod hdeg hHK
    refine hlead.congr fun m => ?_
    rw [hident x m]
    have hsub : Sρ ⊆ S' := fun α hα => Finset.mem_insert_of_mem ((hSρmem α).mp hα).1
    have hchar : ∑ α ∈ S', (if ‖α‖ = ρ then (α / (ρ : ℂ)) ^ m *
          (cx x α H / (α ^ H * (H.factorial : ℂ))) else 0) =
        ∑ i, (αf i / (ρ : ℂ)) ^ m * ∑ c, (V c : ℂ) * v i c := by
      calc ∑ α ∈ S', (if ‖α‖ = ρ then (α / (ρ : ℂ)) ^ m *
            (cx x α H / (α ^ H * (H.factorial : ℂ))) else 0)
          = ∑ α ∈ Sρ, (if ‖α‖ = ρ then (α / (ρ : ℂ)) ^ m *
            (cx x α H / (α ^ H * (H.factorial : ℂ))) else 0) := by
            refine (Finset.sum_subset hsub fun α hα hn => ?_).symm
            by_cases hαρ : ‖α‖ = ρ
            · have hαΛ : α ≠ (Λ : ℂ) := by
                intro h'
                rw [h', hnormΛ] at hαρ
                linarith
              have hαS := (Finset.mem_insert.mp hα).resolve_left hαΛ
              have hc0 : D.coef a₀ α H = 0 := by
                by_contra hne
                exact hn ((hSρmem α).mpr ⟨hαS, hαΛ, hαρ, hne⟩)
              simp [hαρ, hcx, hαΛ, hc0]
            · simp [hαρ]
        _ = ∑ α ∈ Sρ, (α / (ρ : ℂ)) ^ m * (D.coef a₀ α H x / (α ^ H * (H.factorial : ℂ))) := by
            refine Finset.sum_congr rfl fun α hα => ?_
            obtain ⟨_, hαΛ, hαρ, _⟩ := (hSρmem α).mp hα
            simp [hαρ, hcx, hαΛ]
        _ = ∑ i, (αf i / (ρ : ℂ)) ^ m *
              (D.coef a₀ (αf i) H x / (αf i ^ H * (H.factorial : ℂ))) := by
            rw [← Finset.sum_coe_sort Sρ]
            exact (Equiv.sum_comp e.symm (fun a : Sρ => ((a : ℂ) / (ρ : ℂ)) ^ m *
              (D.coef a₀ (a : ℂ) H x / ((a : ℂ) ^ H * (H.factorial : ℂ))))).symm
        _ = ∑ i, (αf i / (ρ : ℂ)) ^ m * ∑ c, (V c : ℂ) * v i c := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hgV i hVs]
            simp only [hφ, LinearMap.smul_apply, smul_eq_mul]
            rw [← hx]
            ring
    rw [hchar]
    congr 1
    simp only [seqC, rDot, hx, castC]
    push_cast
    rfl

end MorphicPresentation

open MorphicPresentation in
/-- Proof of `ReturnJordan`. Paper, subsection d:returns: the Jordan analysis of the
return-length recurrence ("`VL_m = Λ^m Vr + m^hρ^m Σ_i ζ_i^m g_i(V) + o(m^hρ^m)`, the `ζ_i`
distinct of modulus one, `g_i ≠ 0` on `𝓡`, `g_i(VM) = ρζ_i g_i(V)`"). -/
theorem returnJordan_holds : ReturnJordan := by
  intro D hD ν _ hν a₀ hgr hmass hpred Λ hΛ hroot r hr0 hr
  have hlet : ∀ c, D.Reaches a₀ c →
      Tendsto (fun m : ℕ => ((D.tile m c).length : ℝ) / Λ ^ m) atTop (𝓝 (r c)) := by
    intro c hc
    by_cases hca : D.Reaches c a₀
    · exact hr c ⟨hc, hca⟩
    · obtain ⟨heig, _, hpos⟩ := D.eigen_of_limit hD ν hν hgr hmass hpred hΛ hr0 hr
      have h := dominantDescendantGrowth_of D hD ν inferInstance hν a₀ hgr hmass hpred Λ r hpos
        hr0 heig c hc hca
      rw [hr0 c (fun h' => hca h'.2)]
      refine h.congr fun m => ?_
      simp [tileLen]
  exact returnJordan_core a₀ hΛ.1 r (fun x => tendsto_seqC_sub hΛ.1 hlet x) hroot

end

end GelfondSarnak.Morphic
