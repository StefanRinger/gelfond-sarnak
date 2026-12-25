import GelfondSarnak.Pisot.FiniteTail
import GelfondSarnak.Pisot.Contraction

/-!
# Frame coefficients (Appendix C, Lemma `c:frame-projection`; Appendix E, proof of
`d:pisot-integer-change`)

"By Lemma `c:frame-projection`, at a minimal exit the centered terminal output is a matrix
coefficient on `𝓗 = ((ℂ^{V₀})^K)^⊥` from every earlier minimal cut, since the projection commutes
with the frame group." (Appendix E, before Lemma `d:pisot-trial`.)

For a low-first word `p z w` with `w` padded (the frame word `z` resets to `V₀` at the state
`y₀ = δ_{pz}(s)`):

* `centered_eq_sum`: the centred output `T(δ_{pzw}s) − (orbit expectation)` is
  `∑_a T(f_{U'} a) c_{σy₀}(a)` with `U' = V₀·w`, `σ = g(V₀, w)` and the centred point mass
  `c_y = δ_y − |K|⁻¹ ∑_{k ∈ K} δ_{ky}` (`centeredVec`);
* `final_eq_sum`: the plain output is `∑_a T(f_{U'} a) δ_{σy₀}(a)`;
* `centeredVec_perm`: `c_{σy}(a) = c_y(σ⁻¹a)` for `σ ∈ G` (the projection commutes with `G`);
* `centeredVec_tensor_mem`: `c_y ⊗ δ_{y₂}` lies in `𝓗 ⊗ ℂ^{V₂}` (`perpInv`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

namespace PisotFrame

variable (F : PisotFrame N β)

open Classical in
/-- The centred point mass `c_y = δ_y − |K|⁻¹ ∑_{k ∈ K} δ_{k y}` on `V₀`. -/
def centeredVec (y : F.V0) (a : F.V0) : ℂ :=
  (if a = y then 1 else 0) - ((Fintype.card F.frameK : ℕ) : ℂ)⁻¹ *
    ∑ k : F.frameK, if a = (k : Equiv.Perm F.V0) y then 1 else 0

open Classical in
theorem sum_mul_centeredVec (φ : F.V0 → ℂ) (y : F.V0) :
    ∑ a, φ a * F.centeredVec y a = φ y - ((Fintype.card F.frameK : ℕ) : ℂ)⁻¹ *
      ∑ k : F.frameK, φ ((k : Equiv.Perm F.V0) y) := by
  unfold centeredVec
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp
  · rw [Finset.mul_sum]
    have e : ∀ a : F.V0, φ a * (((Fintype.card F.frameK : ℕ) : ℂ)⁻¹ *
        ∑ k : F.frameK, if a = (k : Equiv.Perm F.V0) y then (1 : ℂ) else 0) =
        ∑ k : F.frameK, if a = (k : Equiv.Perm F.V0) y then
          ((Fintype.card F.frameK : ℕ) : ℂ)⁻¹ * φ a else 0 := by
      intro a
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq']
    simp

open Classical in
/-- The centred point mass is supported on `V₀`-orbit data: summing it against a function `φ` with
`φ` constant on `K`-orbits gives zero. -/
theorem sum_mul_centeredVec_of_inv (φ : F.V0 → ℂ)
    (hφ : ∀ k ∈ F.frameK, ∀ x, φ (k x) = φ x) (y : F.V0) :
    ∑ a, φ a * F.centeredVec y a = 0 := by
  rw [sum_mul_centeredVec]
  have : ∀ k : F.frameK, φ ((k : Equiv.Perm F.V0) y) = φ y := fun k => hφ k k.2 y
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : ((Fintype.card F.frameK : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := F.frameK)).ne'
  field_simp
  ring

open Classical in
/-- `c_y ⊗ δ_{y₂} ∈ 𝓗 ⊗ ℂ^{V₂}`. -/
theorem centeredVec_tensor_mem {V₂ : Type*} [Fintype V₂] [DecidableEq V₂] (y : F.V0) (y₂ : V₂) :
    (fun x : F.V0 × V₂ => F.centeredVec y x.1 * (if x.2 = y₂ then 1 else 0)) ∈
      perpInv (V₂ := V₂) F.frameK := by
  intro b h hh
  have e : ∀ x : F.V0, star (h x) * (F.centeredVec y x * (if b = y₂ then 1 else 0)) =
      (if b = y₂ then 1 else 0) * (star (h x) * F.centeredVec y x) := fun x => by ring
  simp only [e]
  rw [← Finset.mul_sum, F.sum_mul_centeredVec_of_inv (fun x => star (h x))
    (fun k hk x => by rw [hh k hk x]) y, mul_zero]

/-- The projection commutes with the frame group: `c_{σy}(a) = c_y(σ⁻¹a)` for `σ ∈ G`. -/
theorem centeredVec_perm {σ : Equiv.Perm F.V0} (hσ : σ ∈ F.frameGroup)
    (y a : F.V0) : F.centeredVec (σ y) a = F.centeredVec y (σ⁻¹ a) := by
  classical
  unfold centeredVec
  congr 1
  · congr 1
    exact propext ⟨fun h => by rw [h]; simp, fun h => by rw [← h]; simp⟩
  · congr 1
    -- reindex `K` by `k ↦ σ⁻¹ k σ`
    have hσi : σ⁻¹ ∈ F.frameGroup := F.frameGroup.inv_mem hσ
    let e : F.frameK ≃ F.frameK :=
      { toFun := fun k => ⟨σ⁻¹ * k * σ, by
          have := F.conj_mem_frameK hσi k.2
          simpa using this⟩
        invFun := fun k => ⟨σ * k * σ⁻¹, F.conj_mem_frameK hσ k.2⟩
        left_inv := fun k => by ext x; simp [mul_assoc]
        right_inv := fun k => by ext x; simp [mul_assoc] }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    simp only [e, Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
    congr 1
    exact propext ⟨fun h => by rw [h], fun h => (σ⁻¹).injective h⟩

open Classical in
/-- Paper, Appendix C, Lemma `c:frame-projection` (centred entry): for a low-first word `p z w`
with `w` padded, the centred output at the terminal image `U' = V₀·w` is
`∑_a T(f_{U'} a) c_{σ y₀}(a)` with `σ = g(V₀, w)` and the reset state `y₀ = δ_{pz}(s)`. -/
theorem centered_eq_sum (hP : IsPisot β) {p w : List (Fin q)}
    (hl : LegalLF β (p ++ F.z ++ w)) (hpw : Padded β w) (T : Q → ℂ) (s : Q) :
    T (N.run (p ++ F.z ++ w) s) -
        F.orbitAvg (N.image Finset.univ (p ++ F.z ++ w)) T (N.run (p ++ F.z ++ w) s) =
      ∑ a : F.V0, T (F.frameMap (N.image F.V0 w) a) *
        F.centeredVec (F.toPerm (F.gAct F.V0 w)
          ⟨N.run (p ++ F.z) s, by rw [N.run_append]; exact F.run_z_mem _⟩) a := by
  have hl' := hl
  unfold LegalLF Legal at hl'
  rw [List.map_append, List.reverse_append, legalFrom_append] at hl'
  have hw : LegalLF β w := hl'.1
  have hwf : FullLegal β w := fullLegal_of_padded hP hw hpw
  have hmin : MinImage N β (N.image F.V0 w) := (minImage_image F.V0_minImage hwf).1
  have hy : N.run (p ++ F.z) s ∈ F.V0 := by rw [N.run_append]; exact F.run_z_mem _
  have hσ := F.toPerm_gAct_mem F.V0_minImage hwf
  rw [F.orbitAvg_reset hP hl hpw T s]
  unfold cls
  rw [F.orbitVal_qcls _ _ hσ, sum_mul_centeredVec]
  congr 1
  -- the plain value
  have hxU : N.run (p ++ F.z ++ w) s ∈ N.image F.V0 w := by
    rw [N.run_append]; exact N.run_mem_image w hy
  rw [F.toPerm_gAct_apply F.V0_minImage hwf]
  simp only [gAct, F.frameMap_V0 hy]
  rw [← N.run_append (p ++ F.z) w, F.frameMap_run hmin hxU]

open Classical in
/-- The plain output at a reset: `T(δ_{pzw}s) = ∑_a T(f_{U'} a) δ_{σ y₀}(a)`. -/
theorem final_eq_sum (hP : IsPisot β) {p w : List (Fin q)}
    (hl : LegalLF β (p ++ F.z ++ w)) (hpw : Padded β w) (T : Q → ℂ) (s : Q) :
    T (N.run (p ++ F.z ++ w) s) =
      ∑ a : F.V0, T (F.frameMap (N.image F.V0 w) a) *
        (if a = F.toPerm (F.gAct F.V0 w)
          ⟨N.run (p ++ F.z) s, by rw [N.run_append]; exact F.run_z_mem _⟩ then 1 else 0) := by
  have hl' := hl
  unfold LegalLF Legal at hl'
  rw [List.map_append, List.reverse_append, legalFrom_append] at hl'
  have hw : LegalLF β w := hl'.1
  have hwf : FullLegal β w := fullLegal_of_padded hP hw hpw
  have hmin : MinImage N β (N.image F.V0 w) := (minImage_image F.V0_minImage hwf).1
  have hy : N.run (p ++ F.z) s ∈ F.V0 := by rw [N.run_append]; exact F.run_z_mem _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hxU : N.run (p ++ F.z ++ w) s ∈ N.image F.V0 w := by
    rw [N.run_append]; exact N.run_mem_image w hy
  rw [F.toPerm_gAct_apply F.V0_minImage hwf]
  simp only [gAct, F.frameMap_V0 hy]
  rw [← N.run_append (p ++ F.z) w, F.frameMap_run hmin hxU]

end PisotFrame

end

end GelfondSarnak.Pisot
