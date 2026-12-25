import GelfondSarnak.Pisot.FrameCoeff

/-!
# Permutation operators on `ℂ^{V₀} ⊗ ℂ^{V₂}` (Appendix E, (d:trial-unitaries))

The trial unitaries `π(g(U₁, w₁))|_𝓗 ⊗ π(g(U₂, w₂))` of Lemma `d:pisot-trial` act on functions on
`V₀ × V₂` by `(Π(σ, τ)v)(a, b) = v(σ⁻¹a, τ⁻¹b)` (`permOp`), an isometry of the Euclidean space,
multiplicative in `(σ, τ)` (`permOp_mul`). For `σ` normalizing `K` it preserves
`W = 𝓗 ⊗ ℂ^{V₂}` (`perpSub`, `permOp_mem`).

`centered_pair_eq_coeff`: the summand of (d:pisot-centered) at a pair of resets is a matrix
coefficient `∑_x Φ(x) (Π(σ₁, σ₂)Ψ₀)(x)` with `Ψ₀ = c_{y₁} ⊗ δ_{y₂} ∈ W`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

section PermOp

variable {V V₂ : Type*} [Fintype V] [Fintype V₂]

/-- `Π(σ, τ)`: `(Π(σ, τ)v)(a, b) = v(σ⁻¹a, τ⁻¹b)`. -/
def permOp (σ : Equiv.Perm V) (τ : Equiv.Perm V₂) :
    EuclideanSpace ℂ (V × V₂) →L[ℂ] EuclideanSpace ℂ (V × V₂) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (σ.prodCongr τ)).toContinuousLinearEquiv :
    EuclideanSpace ℂ (V × V₂) →L[ℂ] EuclideanSpace ℂ (V × V₂))

theorem permOp_apply (σ : Equiv.Perm V) (τ : Equiv.Perm V₂) (v : EuclideanSpace ℂ (V × V₂))
    (x : V × V₂) : permOp σ τ v x = v (σ⁻¹ x.1, τ⁻¹ x.2) := by
  unfold permOp
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.Perm.inv_def]
  rfl

theorem norm_permOp (σ : Equiv.Perm V) (τ : Equiv.Perm V₂) (v : EuclideanSpace ℂ (V × V₂)) :
    ‖permOp σ τ v‖ = ‖v‖ := by
  unfold permOp
  exact LinearIsometryEquiv.norm_map _ v

theorem permOp_mul (σ σ' : Equiv.Perm V) (τ τ' : Equiv.Perm V₂) :
    permOp (σ * σ') (τ * τ') = (permOp σ τ).comp (permOp σ' τ') := by
  ext v x
  simp only [ContinuousLinearMap.comp_apply, permOp_apply, mul_inv_rev, Equiv.Perm.mul_apply]

/-- `W = 𝓗 ⊗ ℂ^{V₂}` as a subspace of the Euclidean space on `V × V₂`. -/
def perpSub (K : Subgroup (Equiv.Perm V)) : Submodule ℂ (EuclideanSpace ℂ (V × V₂)) where
  carrier := {v | (fun x => v x) ∈ perpInv (V₂ := V₂) K}
  add_mem' := by
    intro v w hv hw b h hh
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hv b h hh, hw b h hh, add_zero]
  zero_mem' := by
    intro b h hh
    simp
  smul_mem' := by
    intro c v hv b h hh
    simp only [PiLp.smul_apply, smul_eq_mul]
    have e : ∀ x, star (h x) * (c * v (x, b)) = c * (star (h x) * v (x, b)) := fun x => by ring
    simp only [e]
    rw [← Finset.mul_sum, hv b h hh, mul_zero]

omit [Fintype V₂] in
theorem mem_perpSub {K : Subgroup (Equiv.Perm V)} {v : EuclideanSpace ℂ (V × V₂)} :
    v ∈ perpSub (V₂ := V₂) K ↔ (fun x => v x) ∈ perpInv (V₂ := V₂) K := Iff.rfl

/-- `Π(σ, τ)` preserves `𝓗 ⊗ ℂ^{V₂}` when `σ` normalizes `K`. -/
theorem permOp_mem {K : Subgroup (Equiv.Perm V)} {σ : Equiv.Perm V}
    (hσK : ∀ k ∈ K, σ * k * σ⁻¹ ∈ K) (τ : Equiv.Perm V₂) {v : EuclideanSpace ℂ (V × V₂)}
    (hv : v ∈ perpSub (V₂ := V₂) K) : permOp σ τ v ∈ perpSub (V₂ := V₂) K := by
  intro b h hh
  simp only [permOp_apply]
  have hh' : ∀ k ∈ K, ∀ x, h (σ (k x)) = h (σ x) := by
    intro k hk x
    have := hh (σ * k * σ⁻¹) (hσK k hk) (σ x)
    simpa [Equiv.Perm.mul_apply] using this
  have h0 := hv (τ⁻¹ b) (fun x => h (σ x)) hh'
  rw [← Equiv.sum_comp σ]
  simpa using h0

end PermOp


section Pair

variable {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

namespace PisotFrame

variable (F : PisotFrame N β)

open Classical in
/-- The start vector `Ψ₀ = c_{y₁} ⊗ δ_{y₂}`. -/
def startVec (y₁ y₂ : F.V0) : EuclideanSpace ℂ (F.V0 × F.V0) :=
  WithLp.toLp 2 fun x => F.centeredVec y₁ x.1 * (if x.2 = y₂ then 1 else 0)

theorem startVec_mem (y₁ y₂ : F.V0) : F.startVec y₁ y₂ ∈ perpSub (V₂ := F.V0) F.frameK := by
  classical
  have := F.centeredVec_tensor_mem (V₂ := F.V0) y₁ y₂
  intro b h hh
  have h2 := this b h hh
  simpa [startVec] using h2

open Classical in
/-- Paper, Appendix E (before Lemma `d:pisot-trial`, with Lemma `c:frame-projection`): at a pair
of resets, `(T₁(x₁) − orbit expectation) · conj(T₂(x₂))` is the matrix coefficient
`∑_x Φ(x) (Π(σ₁, σ₂)Ψ₀)(x)` with `σ_i = g(V₀, w_i)`, `Φ(a, b) = T₁(f_{U₁'}a) conj(T₂(f_{U₂'}b))`
and the start vector `Ψ₀ = c_{y₁} ⊗ δ_{y₂} ∈ 𝓗 ⊗ ℂ^{V₀}`. -/
theorem centered_pair_eq_coeff (hP : IsPisot β) {p₁ w₁ p₂ w₂ : List (Fin q)}
    (hl₁ : LegalLF β (p₁ ++ F.z ++ w₁)) (hpw₁ : Padded β w₁)
    (hl₂ : LegalLF β (p₂ ++ F.z ++ w₂)) (hpw₂ : Padded β w₂) (T₁ T₂ : Q → ℂ) (s₁ s₂ : Q) :
    (T₁ (N.run (p₁ ++ F.z ++ w₁) s₁) -
        F.orbitAvg (N.image Finset.univ (p₁ ++ F.z ++ w₁)) T₁ (N.run (p₁ ++ F.z ++ w₁) s₁)) *
      (starRingEnd ℂ) (T₂ (N.run (p₂ ++ F.z ++ w₂) s₂)) =
      ∑ x : F.V0 × F.V0, (T₁ (F.frameMap (N.image F.V0 w₁) x.1) *
          (starRingEnd ℂ) (T₂ (F.frameMap (N.image F.V0 w₂) x.2))) *
        permOp (F.toPerm (F.gAct F.V0 w₁)) (F.toPerm (F.gAct F.V0 w₂))
          (F.startVec ⟨N.run (p₁ ++ F.z) s₁, by rw [N.run_append]; exact F.run_z_mem _⟩
            ⟨N.run (p₂ ++ F.z) s₂, by rw [N.run_append]; exact F.run_z_mem _⟩) x := by
  have hl₁' := hl₁
  unfold LegalLF Legal at hl₁'
  rw [List.map_append, List.reverse_append, legalFrom_append] at hl₁'
  have hwf₁ : FullLegal β w₁ := fullLegal_of_padded hP hl₁'.1 hpw₁
  have hσ₁ := F.toPerm_gAct_mem F.V0_minImage hwf₁
  rw [F.centered_eq_sum hP hl₁ hpw₁ T₁ s₁, F.final_eq_sum hP hl₂ hpw₂ T₂ s₂, map_sum,
    Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [permOp_apply]
  simp only [startVec, PiLp.toLp_apply]
  rw [← F.centeredVec_perm hσ₁]
  simp only [map_mul]
  have hδ : (if (F.toPerm (F.gAct F.V0 w₂))⁻¹ b = ⟨N.run (p₂ ++ F.z) s₂, by
      rw [N.run_append]; exact F.run_z_mem _⟩ then (1 : ℂ) else 0) =
      (starRingEnd ℂ) (if b = F.toPerm (F.gAct F.V0 w₂) ⟨N.run (p₂ ++ F.z) s₂, by
        rw [N.run_append]; exact F.run_z_mem _⟩ then 1 else 0) := by
    have : ((F.toPerm (F.gAct F.V0 w₂))⁻¹ b = ⟨N.run (p₂ ++ F.z) s₂, by
        rw [N.run_append]; exact F.run_z_mem _⟩) ↔ (b = F.toPerm (F.gAct F.V0 w₂)
          ⟨N.run (p₂ ++ F.z) s₂, by rw [N.run_append]; exact F.run_z_mem _⟩) := by
      rw [Equiv.Perm.inv_eq_iff_eq]
    by_cases hb : b = F.toPerm (F.gAct F.V0 w₂) ⟨N.run (p₂ ++ F.z) s₂, by
        rw [N.run_append]; exact F.run_z_mem _⟩
    · rw [if_pos (this.2 hb), if_pos hb, map_one]
    · rw [if_neg (fun h => hb (this.1 h)), if_neg hb, map_zero]
  rw [hδ]
  ring

end PisotFrame

end Pair

end

end GelfondSarnak.Pisot
