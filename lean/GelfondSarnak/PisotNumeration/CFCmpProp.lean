import GelfondSarnak.PisotNumeration.CMatStatement
import GelfondSarnak.Pisot.FrameQuotient
import GelfondSarnak.Pisot.FrameAlgebra
import GelfondSarnak.Pisot.Represent

/-!
# The frame projection commutes with continuations

Paper, Appendix C, proof of Proposition `c:finite-state-comparison`: "At the retained window of
group `g`, a minimal exit uses the centred entry of Lemma `c:frame-projection` and half the
ordinary terminal output. Summing exit states subtracts exactly the orbit expectation, since the
projection commutes with continuations."

The centred entries of `CMatStatement.lean` use the correction weights `cmatCorr` built from
the reset map `ρ = δ_{0^{g₀} z}`, while the orbit expectation `orbitAvg` of `Frames` uses the
frame map `f_U = (δ_z|_U)⁻¹` of the *terminal* image. The main result `cfcmp_corr_orbitAvg`
identifies the two: for a low-first word `w_< w_>` (legal, padded) whose lower part has a
minimal image `U = Q·w_<`, and every `x ∈ U`,
`∑_{u' ∈ U} c(u', x) T(δ_{w_>} u') = T̄^{orb}_{Q·w_< w_>}(δ_{w_>} x)`. The two reference maps
differ by the frame-group element `φ = δ_z δ_{w_>} ρ_U⁻¹`, a quotient of the two legal loops
`z w_< w_> z` and `z w_< 0^{g₀} z`; `K` is normal in `G`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- A full-type loop `y z` at `V₀` gives an element of the frame group, acting by `δ_{yz}`. -/
theorem cfcmp_loop_mem (Fr : PisotFrame Nm β) {y : List (Dig β)} (hy : FullLegal β (y ++ Fr.z)) :
    Fr.toPerm (Nm.run (y ++ Fr.z)) ∈ Fr.frameGroup ∧
      ∀ a : Fr.V0, ((Fr.toPerm (Nm.run (y ++ Fr.z)) a : Fr.V0) : Q) = Nm.run (y ++ Fr.z) a := by
  have hmaps : ∀ s ∈ Fr.V0, Nm.run (y ++ Fr.z) s ∈ Fr.V0 := fun s _ => by
    rw [Nm.run_append]; exact Fr.run_z_mem _
  have hinj : Set.InjOn (Nm.run (y ++ Fr.z)) (Fr.V0 : Set Q) :=
    (minImage_image Fr.V0_minImage hy).2
  have himg : Nm.image Fr.V0 (y ++ Fr.z) = Fr.V0 := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn hinj).ge
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Nm.mem_image_iff.1 hs
    exact hmaps t ht
  exact ⟨Subgroup.subset_closure ⟨y ++ Fr.z, hy.legalLF, hy.endsFull, himg, rfl⟩,
    fun a => Fr.toPerm_apply hmaps hinj a⟩

/-- A minimal image of type `a₀` has the cardinality of `V₀`. -/
theorem cfcmp_card_of_minImage (Fr : PisotFrame Nm β) {U : Finset Q} (hU : MinImage Nm β U) :
    U.card = Fr.V0.card := by
  obtain ⟨⟨w, hw, -, rfl⟩, hmin⟩ := hU
  exact le_antisymm (hmin Fr.z Fr.legal) (Fr.minimal.2 w hw)

/-- The image of a legal padded word with the cardinality of `V₀` is a minimal image of type
`a₀`. -/
theorem cfcmp_minImage_of_card (hP : IsPisot β) (Fr : PisotFrame Nm β) {w : List (Dig β)}
    (hleg : LegalLF β w) (hpad : Padded β w) (hc : (Nm.image Finset.univ w).card = Fr.V0.card) :
    MinImage Nm β (Nm.image Finset.univ w) :=
  ⟨⟨w, hleg, (fullLegal_of_padded hP hleg hpad).endsFull, rfl⟩, fun w' hw' =>
    hc ▸ Fr.minimal.2 w' hw'⟩

/-- For a lower word `w_<` with a minimal image `U = Q·w_<` (cardinality `|V₀|`) we have
`U = V₀·w_<`, and `δ_{w_<}` is injective on `V₀`. -/
theorem cfcmp_image_V0 (Fr : PisotFrame Nm β) {wl : List (Dig β)} (hwl : LegalLF β wl)
    (hU : (Nm.image Finset.univ wl).card = Fr.V0.card) :
    Nm.image Fr.V0 wl = Nm.image Finset.univ wl ∧ Set.InjOn (Nm.run wl) (Fr.V0 : Set Q) := by
  have hz : FullLegal β Fr.z := Fr.endsFull.fullLegal
  have hlegz : LegalLF β (Fr.z ++ wl) := by
    unfold LegalLF Legal at hwl ⊢
    rw [List.map_append, List.reverse_append, legalFrom_append]
    exact ⟨hwl, hz _ (capAfter_mem_caps (one_mem_caps β) hwl)⟩
  have hUV : Nm.image Fr.V0 wl = Nm.image Finset.univ wl := by
    refine Finset.eq_of_subset_of_card_le (Nm.image_mono (Finset.subset_univ _) wl) ?_
    rw [hU]
    have := Fr.minimal.2 (Fr.z ++ wl) hlegz
    rw [Nm.image_append] at this
    exact this
  refine ⟨hUV, Finset.injOn_of_card_image_eq ?_⟩
  exact (congrArg Finset.card hUV).trans hU

open Classical in
/-- Paper, Appendix C, proof of Proposition `c:finite-state-comparison` ("summing exit states
subtracts exactly the orbit expectation, since the projection commutes with continuations"):
for a legal padded low-first word `w_< w_>` whose lower image `U = Q·w_<` is minimal, and
`x ∈ U`, `∑_{u' ∈ U} c(u', x) T(δ_{w_>} u') = T̄^{orb}_{Q·w_< w_>}(δ_{w_>} x)`. -/
theorem cfcmp_corr_orbitAvg (hP : IsPisot β) (Fr : PisotFrame Nm β) {wl wh : List (Dig β)}
    (hleg : LegalLF β (wl ++ wh)) (hpad : Padded β (wl ++ wh))
    (hU : (Nm.image Finset.univ wl).card = Fr.V0.card) (tab : Q → ℂ) {x : Q}
    (hx : x ∈ Nm.image Finset.univ wl) :
    ∑ u' ∈ Nm.image Finset.univ wl, (cmatCorr Fr u' x : ℂ) * tab (Nm.run wh u') =
      Fr.orbitAvg (Nm.image Finset.univ (wl ++ wh)) tab (Nm.run wh x) := by
  have hβ : 1 < β := hP.2.1
  have hz : FullLegal β Fr.z := Fr.endsFull.fullLegal
  have hwl : LegalLF β wl := LegalLF.infix hβ (a := []) (c := wh) (by simpa using hleg)
  have hfull : FullLegal β (wl ++ wh) := fullLegal_of_padded hP hleg hpad
  have h0 : (⟨0, Nat.succ_pos _⟩ : Dig β) = 0 := Fin.ext (Nat.zero_mod _).symm
  have hpad2 : FullLegal β (wl ++ List.replicate (g0 β) (0 : Dig β)) := by
    have := fullLegal_pad hβ (g0_spec hP) hwl (Nat.succ_pos ⌊β⌋₊)
    rwa [h0] at this
  obtain ⟨hσ1, hσ1v⟩ := cfcmp_loop_mem Fr ((hz.append hfull).append hz)
  obtain ⟨hσ2, hσ2v⟩ := cfcmp_loop_mem Fr ((hz.append hpad2).append hz)
  set σ1 := Fr.toPerm (Nm.run (Fr.z ++ (wl ++ wh) ++ Fr.z)) with hσ1def
  set σ2 := Fr.toPerm (Nm.run (Fr.z ++ (wl ++ List.replicate (g0 β) (0 : Dig β)) ++ Fr.z))
    with hσ2def
  have hv1 : ∀ a : Fr.V0, ((σ1 a : Fr.V0) : Q) = Nm.run Fr.z (Nm.run wh (Nm.run wl a)) := by
    intro a
    have hfa : Nm.run Fr.z (a : Q) = a := Fr.fixes _ a.2
    rw [hσ1v a]
    simp only [Nm.run_append, hfa]
  have hρ : ∀ a : Fr.V0, cmatRho Fr (Nm.run wl a) = σ2 a := by
    intro a
    have hfa : Nm.run Fr.z (a : Q) = a := Fr.fixes _ a.2
    refine Subtype.ext ?_
    rw [hσ2v a]
    simp only [cmatRho, cmatReset, Nm.run_append, hfa]
  obtain ⟨hUV, hinjl⟩ := cfcmp_image_V0 Fr hwl hU
  obtain ⟨a1, ha1, rfl⟩ := Nm.mem_image_iff.1 (hUV ▸ hx)
  have hρ1 : cmatRho Fr (Nm.run wl a1) = σ2 ⟨a1, ha1⟩ := hρ ⟨a1, ha1⟩
  have hUT : MinImage Nm β (Nm.image Finset.univ (wl ++ wh)) := by
    refine ⟨⟨wl ++ wh, hleg, hfull.endsFull, rfl⟩, fun w hw => ?_⟩
    calc (Nm.image Finset.univ (wl ++ wh)).card ≤ (Nm.image Finset.univ wl).card := by
          rw [Nm.image_append]; exact Nm.image_card_le _ _
      _ = Fr.V0.card := hU
      _ ≤ _ := Fr.minimal.2 w hw
  have hfm : ∀ b : Fr.V0, Fr.frameMap (Nm.image Finset.univ (wl ++ wh)) (σ1 b) =
      Nm.run wh (Nm.run wl b) := by
    intro b
    have hmem : Nm.run wh (Nm.run wl b) ∈ Nm.image Finset.univ (wl ++ wh) := by
      rw [← Nm.run_append]; exact Nm.run_mem_image _ (Finset.mem_univ _)
    rw [hv1 b]
    exact Fr.frameMap_run hUT hmem
  have hK : ∀ a : Fr.V0, (cmatCorr Fr (Nm.run wl a) (Nm.run wl a1) : ℂ) =
      ((Fintype.card Fr.frameK : ℕ) : ℂ)⁻¹ * ∑ k : Fr.frameK,
        if σ2⁻¹ ((k : Equiv.Perm Fr.V0) (σ2 ⟨a1, ha1⟩)) = a then (1 : ℂ) else 0 := by
    intro a
    unfold cmatCorr
    rw [Finset.card_filter]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.Perm.inv_eq_iff_eq, hρ1, hρ a]
    split_ifs <;> simp
  have hR : Fr.orbitAvg (Nm.image Finset.univ (wl ++ wh)) tab (Nm.run wh (Nm.run wl a1)) =
      ((Fintype.card Fr.frameK : ℕ) : ℂ)⁻¹ * ∑ k : Fr.frameK,
        tab (Fr.frameMap (Nm.image Finset.univ (wl ++ wh))
          ((k : Equiv.Perm Fr.V0) (σ1 ⟨a1, ha1⟩))) := by
    unfold PisotFrame.orbitAvg
    simp only [hUT, ↓reduceIte]
    have : (⟨Nm.run Fr.z (Nm.run wh (Nm.run wl a1)), Fr.run_z_mem _⟩ : Fr.V0) =
        σ1 ⟨a1, ha1⟩ := Subtype.ext (hv1 ⟨a1, ha1⟩).symm
    rw [this]
  rw [hR]
  calc ∑ u' ∈ Nm.image Finset.univ wl, (cmatCorr Fr u' (Nm.run wl a1) : ℂ) * tab (Nm.run wh u')
      = ∑ a ∈ Fr.V0, (cmatCorr Fr (Nm.run wl a) (Nm.run wl a1) : ℂ) *
          tab (Nm.run wh (Nm.run wl a)) := by
        rw [← hUV]; exact Finset.sum_image hinjl
    _ = ∑ a : Fr.V0, (cmatCorr Fr (Nm.run wl a) (Nm.run wl a1) : ℂ) *
          tab (Nm.run wh (Nm.run wl a)) := (Finset.sum_coe_sort _ _).symm
    _ = ∑ a : Fr.V0, ((Fintype.card Fr.frameK : ℕ) : ℂ)⁻¹ * ∑ k : Fr.frameK,
          if σ2⁻¹ ((k : Equiv.Perm Fr.V0) (σ2 ⟨a1, ha1⟩)) = a then
            tab (Nm.run wh (Nm.run wl a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hK a, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
    _ = ((Fintype.card Fr.frameK : ℕ) : ℂ)⁻¹ * ∑ k : Fr.frameK,
          tab (Nm.run wh (Nm.run wl (σ2⁻¹ ((k : Equiv.Perm Fr.V0) (σ2 ⟨a1, ha1⟩))))) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = _ := by
        congr 1
        have hφ : σ1 * σ2⁻¹ ∈ Fr.frameGroup :=
          Fr.frameGroup.mul_mem hσ1 (Fr.frameGroup.inv_mem hσ2)
        have hφi : (σ1 * σ2⁻¹)⁻¹ ∈ Fr.frameGroup := Fr.frameGroup.inv_mem hφ
        let e : Fr.frameK ≃ Fr.frameK :=
          { toFun := fun k => ⟨(σ1 * σ2⁻¹) * k * (σ1 * σ2⁻¹)⁻¹, Fr.conj_mem_frameK hφ k.2⟩
            invFun := fun k => ⟨(σ1 * σ2⁻¹)⁻¹ * k * (σ1 * σ2⁻¹), by
              simpa using Fr.conj_mem_frameK hφi k.2⟩
            left_inv := fun k => by ext y; simp [mul_assoc]
            right_inv := fun k => by ext y; simp [mul_assoc] }
        refine Fintype.sum_equiv e _ _ fun k => ?_
        simp only [e, Equiv.coe_fn_mk, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
        rw [hfm, show σ1⁻¹ (σ1 ⟨a1, ha1⟩) = ⟨a1, ha1⟩ from σ1.symm_apply_apply _]

end GelfondSarnak.PisotNumeration
