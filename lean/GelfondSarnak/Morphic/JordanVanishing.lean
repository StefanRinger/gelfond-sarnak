import GelfondSarnak.Morphic.JordanAnalysis

/-!
# Vanishing of the large-modulus terms of an exponential polynomial

Paper, subsection d:returns: from `Λ^{-m}(VL_m − Λ^m Vr) → 0` the terms of modulus `≥ Λ` of
the Jordan expansion vanish ("`Λ` is simple and dominant on `𝓡`"). Pure analysis:

* `coeff_zero_of_tendsto_finset`: `Σ_{β∈T} d_β β^m → 0` with `|β| = 1` forces `d = 0`;
* `coeff_vanish`: if `R₀^{-m}Σ_{α,j} C(m,j)α^{m−j}c_{α,j} → 0`, then `c_{α,j} = 0`
  whenever `|α| ≥ R₀`.
-/

set_option autoImplicit false

open Filter Topology Finset

namespace GelfondSarnak.Morphic

noncomputable section

/-- Independence of distinct unit characters, for a finite set of characters. -/
theorem coeff_zero_of_tendsto_finset {T : Finset ℂ} (hT : ∀ β ∈ T, ‖β‖ = 1) (d : ℂ → ℂ)
    (h : Tendsto (fun m : ℕ => ∑ β ∈ T, d β * β ^ m) atTop (𝓝 0)) : ∀ β ∈ T, d β = 0 := by
  classical
  intro β hβ
  set e := T.equivFin with he
  set ζ : Fin T.card → ℂ := fun i => ((e.symm i : T) : ℂ) with hζdef
  have hζ : ∀ i, ‖ζ i‖ = 1 := fun i => hT _ (e.symm i).2
  have hinj : Function.Injective ζ := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hsum : ∀ m : ℕ, ∑ β ∈ T, d β * β ^ m = ∑ i, d (ζ i) * ζ i ^ m := by
    intro m
    rw [← Finset.sum_coe_sort T]
    exact (Equiv.sum_comp e.symm (fun x : T => d x * (x : ℂ) ^ m)).symm
  have h' : Tendsto (fun m : ℕ => ∑ i, d (ζ i) * ζ i ^ m) atTop (𝓝 0) :=
    h.congr fun m => hsum m
  have := coeff_eq_of_tendsto hζ hinj h' (e ⟨β, hβ⟩)
  rw [ite_self] at this
  simpa [hζdef] using this

/-- `R₀^{-m}` times an exponential polynomial tends to `0` only if all terms of modulus `≥ R₀`
vanish. -/
theorem coeff_vanish {S : Finset ℂ} {D : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀) (c : ℂ → ℕ → ℂ)
    (h : Tendsto (fun m : ℕ =>
      (∑ α ∈ S, ∑ j ∈ range D, ((m.choose j : ℕ) : ℂ) * α ^ (m - j) * c α j) / (R₀ : ℂ) ^ m)
      atTop (𝓝 0)) :
    ∀ α ∈ S, R₀ ≤ ‖α‖ → ∀ j < D, c α j = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨α₀, hα₀, hα₀R, j₀, hj₀, hc₀⟩ := hcon
  set P := (S ×ˢ range D).filter (fun p : ℂ × ℕ => R₀ ≤ ‖p.1‖ ∧ c p.1 p.2 ≠ 0) with hP
  have hPmem : ∀ p : ℂ × ℕ, p ∈ P ↔ (p.1 ∈ S ∧ p.2 < D) ∧ R₀ ≤ ‖p.1‖ ∧ c p.1 p.2 ≠ 0 := by
    intro p
    simp [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have hPne : P.Nonempty := ⟨(α₀, j₀), (hPmem _).mpr ⟨⟨hα₀, hj₀⟩, hα₀R, hc₀⟩⟩
  obtain ⟨p, hpP, hpmax⟩ := P.exists_max_image (fun p => ‖p.1‖) hPne
  set R := ‖p.1‖ with hRdef
  have hRR₀ : R₀ ≤ R := ((hPmem p).mp hpP).2.1
  have hR : 0 < R := lt_of_lt_of_le hR₀ hRR₀
  set Q := P.filter (fun q : ℂ × ℕ => ‖q.1‖ = R) with hQ
  have hQne : Q.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hpP, rfl⟩⟩
  obtain ⟨q, hqQ, hqmax⟩ := Q.exists_max_image (fun q => q.2) hQne
  have hqP := (Finset.mem_filter.mp hqQ).1
  have hqR : ‖q.1‖ = R := (Finset.mem_filter.mp hqQ).2
  obtain ⟨⟨hqS, hqD⟩, _, hqc⟩ := (hPmem q).mp hqP
  set H := q.2 with hHdef
  have hmod : ∀ α ∈ S, ∀ j < D, c α j ≠ 0 → ‖α‖ ≤ R := by
    intro α hα j hj hcj
    by_cases hαR₀ : R₀ ≤ ‖α‖
    · exact hpmax (α, j) ((hPmem _).mpr ⟨⟨hα, hj⟩, hαR₀, hcj⟩)
    · push Not at hαR₀
      linarith
  have hdeg : ∀ α ∈ S, ‖α‖ = R → ∀ j < D, c α j ≠ 0 → j ≤ H := by
    intro α hα hαR j hj hcj
    have hmemP : (α, j) ∈ P := (hPmem _).mpr ⟨⟨hα, hj⟩, by rw [hαR]; exact hRR₀, hcj⟩
    exact hqmax (α, j) (Finset.mem_filter.mpr ⟨hmemP, hαR⟩)
  have hlead := leading_term hR c hmod hdeg hqD
  -- the normalised sum tends to zero
  have hA : Tendsto (fun m : ℕ =>
      (∑ α ∈ S, ∑ j ∈ range D, ((m.choose j : ℕ) : ℂ) * α ^ (m - j) * c α j) /
        ((m : ℂ) ^ H * (R : ℂ) ^ m)) atTop (𝓝 0) := by
    have hn := h.norm
    rw [norm_zero] at hn
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [eventually_ge_atTop 1] with m hm
    set s := ∑ α ∈ S, ∑ j ∈ range D, ((m.choose j : ℕ) : ℂ) * α ^ (m - j) * c α j
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpowR₀ : 0 < R₀ ^ m := pow_pos hR₀ m
    have hle : R₀ ^ m ≤ (m : ℝ) ^ H * R ^ m := by
      calc R₀ ^ m = 1 * R₀ ^ m := (one_mul _).symm
        _ ≤ (m : ℝ) ^ H * R ^ m :=
          mul_le_mul (one_le_pow₀ hm1) (pow_le_pow_left₀ hR₀.le hRR₀ m) hpowR₀.le
            (by positivity)
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR, abs_of_pos hR₀]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hpowR₀ hle
  have hB : Tendsto (fun m : ℕ =>
      ∑ α ∈ S, (if ‖α‖ = R then (α / R) ^ m * (c α H / (α ^ H * (H.factorial : ℂ))) else 0))
      atTop (𝓝 0) := by
    have := hA.sub hlead
    rw [sub_zero] at this
    exact this.congr fun m => by ring
  -- reindex by `β = α / R`
  set T := (S.filter (fun α => ‖α‖ = R)).image (fun α => α / (R : ℂ)) with hT
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hTnorm : ∀ β ∈ T, ‖β‖ = 1 := by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      (Finset.mem_filter.mp hα).2, div_self hR.ne']
  set d : ℂ → ℂ := fun β => c (β * R) H / ((β * R) ^ H * (H.factorial : ℂ)) with hd
  have hsumT : ∀ m : ℕ, (∑ α ∈ S, (if ‖α‖ = R then (α / R) ^ m *
      (c α H / (α ^ H * (H.factorial : ℂ))) else 0)) = ∑ β ∈ T, d β * β ^ m := by
    intro m
    rw [← Finset.sum_filter, hT, Finset.sum_image]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [hd]
      simp only
      rw [div_mul_cancel₀ α hRC]
      ring
    · intro x _ y _ hxy
      exact (div_left_inj' hRC).mp hxy
  have hdzero := coeff_zero_of_tendsto_finset hTnorm d (hB.congr hsumT)
  have hq1 : q.1 / R ∈ T := Finset.mem_image.mpr ⟨q.1, Finset.mem_filter.mpr ⟨hqS, hqR⟩, rfl⟩
  have hdq := hdzero _ hq1
  rw [hd] at hdq
  simp only at hdq
  rw [div_mul_cancel₀ q.1 hRC] at hdq
  have hq0 : q.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hqR
    exact hR.ne' hqR.symm
  have hden : q.1 ^ H * (H.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq0) (by exact_mod_cast (Nat.factorial_pos H).ne')
  exact hqc ((div_eq_zero_iff.mp hdq).resolve_right hden)

end

end GelfondSarnak.Morphic
