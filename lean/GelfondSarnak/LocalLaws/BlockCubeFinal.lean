import GelfondSarnak.LocalLaws.BlockCubeMain

/-!
# Block cube: `blockCube_holds`

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:blockcube`: the cube of order `J = J' + 1` is
reduced to order one with the `r 2^{J'}` streams `(j, ξ)` (`bc_cubeA_eq`), the offsets
`c'(c, w)` under `μ ⊗ Haar` satisfy the arc bounds (`COst.costk_phi_arc` from
`PisotNumeration/COstKRed.lean`, used unchanged), and `bc_one_any` gives the bound
`C exp(-κ ‖θ₀‖² W) = C Q^{-(κ / log φ) ‖θ₀‖²}`, `Q = φ^W`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration ComplexConjugate
open scoped goldenRatio

local notation "λI" => COst.costkLam

lemma bc_Q3 (W : ℕ) : (φ ^ W : ℝ) ^ (-3 : ℝ) = (φ ^ (3 * W))⁻¹ := by
  rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← pow_mul, mul_comm]

lemma bc_rpow_exp (W : ℕ) (κ β : ℝ) :
    Real.exp (-(κ * β * W)) = (φ ^ W : ℝ) ^ (-(κ / Real.log φ * β)) := by
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  congr 1
  field_simp

/-- Paper: cllt:blockcube. Under (cllt:blockspan), for cube dimension `d = J + 1 ≥ 2` and
`r ≥ 1` streams there is `κ > 0` such that `𝔼 𝒜(c) ≪ Q^{-κ‖θ₀‖²}`, `Q = φ^W`. -/
theorem blockCube_holds : BlockCubeStatement := by
  intro m F _ hspan J r hr hJ
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hR1 : 1 ≤ r * 2 ^ J' := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set R := r * 2 ^ J' - 1 with hRdef
  have hR : R + 1 = r * 2 ^ J' := by omega
  obtain ⟨κ, hκ, hrest⟩ := bc_one_any F hspan R
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  refine ⟨κ / Real.log φ, div_pos hκ hlog, fun M C₁ => ?_⟩
  obtain ⟨C, hC⟩ := hrest M (max (max C₁ M) 0)
  refine ⟨max C 0, fun W θ b hb μ hlaw => ?_⟩
  obtain ⟨hfin, hμM, hμ0, hμarc⟩ := hlaw
  haveI := hfin
  have hcard : Fintype.card (Fin r × (Fin J' → Bool)) = R + 1 := by
    rw [hR]; simp [Fintype.card_prod, Fintype.card_fun]
  set i₀ : Fin r × (Fin J' → Bool) := (⟨0, hr⟩, fun _ => false) with hi₀
  set ε₀ := Fintype.equivFinOfCardEq hcard
  set ε : Fin r × (Fin J' → Bool) ≃ Fin (R + 1) := ε₀.trans (Equiv.swap (ε₀ i₀) 0) with hε
  have hε0 : ε i₀ = 0 := by simp [hε, Equiv.swap_apply_left]
  have hεs : ε.symm 0 = i₀ := ε.symm_apply_eq.mpr hε0.symm
  set off : (Fin r → ℝ) × (Fin J' → ℝ) → Fin (R + 1) → ℝ :=
    fun ω j => COst.costkPhi ω (ε.symm j) with hoffdef
  set θ' : Fin (R + 1) → ℝ := COst.costkRθ θ ∘ ε.symm with hθ'def
  set bb : Fin (R + 1) → (Fin m → ℕ) → (Fin m → ℕ) → ℂ := bcRb b ∘ ε.symm with hbbdef
  have hθ' : θ' 0 = θ ⟨0, hr⟩ := by
    simp [hθ'def, hεs, hi₀, COst.costkRθ, COst.costkSgn, ccubeWeight]
  have hbb : ∀ s v v', ‖bb s v v'‖ ≤ 1 := fun s v v' => bc_Rb_norm hb _ v v'
  have hηM : (μ.prod (Measure.pi fun _ : Fin J' => λI)) Set.univ ≤ ENNReal.ofReal M := by
    have h1 : (Measure.pi fun _ : Fin J' => λI) Set.univ = 1 := measure_univ
    rw [← Set.univ_prod_univ, Measure.prod_prod, h1, mul_one]
    exact hμM
  have hoff : Measurable off :=
    Measurable.of_eval fun j => (measurable_pi_apply (ε.symm j)).comp COst.costk_phi_measurable
  have h0 : ∀ᵐ ω ∂(μ.prod (Measure.pi fun _ : Fin J' => λI)), off ω 0 = 0 := by
    have := (Measure.quasiMeasurePreserving_fst (μ := μ)
      (ν := Measure.pi fun _ : Fin J' => λI)).ae hμ0
    filter_upwards [this] with ω hω
    simp [hoffdef, hεs, hi₀, COst.costkPhi, COst.costkRc, COst.costkVsum, hω ⟨0, hr⟩ rfl]
  have harc : ∀ j : Fin (R + 1), j.val ≠ 0 → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      (μ.prod (Measure.pi fun _ : Fin J' => λI)) {ω | Int.fract (off ω j - b) < ℓ} ≤
        ENNReal.ofReal (max (max C₁ M) 0 * (ℓ + (φ ^ (3 * W))⁻¹)) := by
    intro j hj b' ℓ hℓ0 hℓ1
    have hi : ε.symm j ≠ i₀ := fun h => hj (by
      have := congrArg ε h
      rw [Equiv.apply_symm_apply, hε0] at this
      rw [this]; rfl)
    have := COst.costk_phi_arc hr (Q := φ ^ W) (by positivity)
      ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))
      (le_max_right _ _) hμM hμarc (ε.symm j) hi b' ℓ hℓ0 hℓ1
    rw [bc_Q3] at this
    exact this
  have key := hC W θ' bb hbb _ (μ.prod (Measure.pi fun _ : Fin J' => λI)) hηM off hoff h0 harc
  rw [hθ'] at key
  have hint : Integrable (fun ω => bcA1 m F W θ' bb (off ω))
      (μ.prod (Measure.pi fun _ : Fin J' => λI)) :=
    Integrable.of_bound (bc_A1_measurable m F W θ' bb hoff).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (bc_A1_nonneg m F W θ' bb _)]
        exact bc_A1_le_one m F W θ' bb hbb _)
  have hA : ∫ c, blockCubeA m F W θ b c (J' + 1) ∂μ =
      ∫ ω, bcA1 m F W θ' bb (off ω) ∂(μ.prod (Measure.pi fun _ : Fin J' => λI)) := by
    rw [integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun c => ?_)
    show blockCubeA m F W θ b c (J' + 1) = _
    rw [bc_cubeA_eq F W θ b hb c]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show bcA1 m F W (COst.costkRθ θ) (bcRb b) (COst.costkRc c w) = _
    rw [bc_A1_reindex F W ε]
    rfl
  rw [hA]
  refine key.trans ?_
  rw [← bc_rpow_exp]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end GelfondSarnak.LocalLaws
