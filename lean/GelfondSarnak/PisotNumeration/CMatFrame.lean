import GelfondSarnak.PisotNumeration.CMatStatement
import GelfondSarnak.Pisot.FrameCoeff

/-!
# Frame coordinates after a reset (`c:frames`, `c:frame-projection`, `c:matrix-cube`)

Paper, Appendix `pisot.tex`, Section `c:frames` and the proof of Theorem `c:matrix-cube`:
"Separated trials therefore force the resets `0^{g₀} z` in the first fifth at every factor and
vertex … Paths are then minimal"; "Use the framed permutation representation on `ℂ^{V₀}`".

A *cut* (`CMatCut F v`) is a legal low-first word `v` whose image `Q·v` has the minimum
cardinality `|V₀|`; every legal word containing the reset `R = 0^{g₀} z` is a cut
(`cmat_cut_reset`, `cmat_cut_append`). At a cut the frame coordinate `ρ = δ_R` (`cmatRho`) is
injective on the image (`cmat_rho_injOn`), and a legal continuation `P` acts in frame coordinates
by the permutation `π_{v,P} = π(δ_{vPR}) π(δ_{vR})⁻¹ ∈ G` (`cmatPi`, `cmat_pi_mem`,
`cmat_pi_apply`); it depends only on the image `Q·v` (`cmat_pi_congr`), so it normalizes `K`
(`cmat_pi_normalizes`). At an exit cut the centred entry is the centred point mass
`c_{ρu'}(ρ s)` of `Pisot.PisotFrame.centeredVec` (`cmat_centred_eq`), which lies in
`𝓗 = ((ℂ^{V₀})^K)^⊥`; ordinary entries are point masses (`cmat_ord_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-- A cut: a legal low-first word whose image has the minimum cardinality `|V₀|`. -/
def CMatCut (v : List (Dig β)) : Prop :=
  LegalLF β v ∧ (Nm.image Finset.univ v).card = F.V0.card

theorem cmat_reset_eq : cmatReset F = (List.replicate (g0 β) (⟨0, Nat.succ_pos _⟩ : Dig β)) ++ F.z :=
  rfl

theorem cmat_fullLegal_reset (hP : IsPisot β) {w : List (Dig β)} (hw : LegalLF β w) :
    FullLegal β (w ++ cmatReset F) := by
  rw [cmat_reset_eq, ← List.append_assoc]
  exact (fullLegal_pad hP.2.1 (g0_spec hP) hw (Nat.succ_pos _)).append F.endsFull.fullLegal

theorem cmat_legal_z_append {y : List (Dig β)} (hy : LegalLF β y) : LegalLF β (F.z ++ y) := by
  unfold LegalLF Legal at hy ⊢
  rw [List.map_append, List.reverse_append, legalFrom_append]
  exact ⟨hy, F.endsFull.fullLegal _ (capAfter_mem_caps (one_mem_caps β) hy)⟩

theorem cmat_image_univ_z_append (y : List (Dig β)) :
    Nm.image Finset.univ (F.z ++ y) = Nm.image F.V0 y := by
  rw [Nm.image_append]; rfl

/-- Every legal low-first word has an image of at least `|V₀|` states. -/
theorem cmat_card_ge {v : List (Dig β)} (hv : LegalLF β v) :
    F.V0.card ≤ (Nm.image Finset.univ v).card := F.minimal.2 v hv

theorem cmat_image_sub_V0 (w : List (Dig β)) (U : Finset Q) :
    Nm.image U (w ++ cmatReset F) ⊆ F.V0 := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := Nm.mem_image_iff.1 hy
  rw [Nm.run_append]
  exact cmat_run_reset_mem F _

theorem cmat_cut_reset (hP : IsPisot β) {w : List (Dig β)} (hw : LegalLF β w) :
    CMatCut F (w ++ cmatReset F) := by
  have hl := (cmat_fullLegal_reset F hP hw).legalLF
  refine ⟨hl, le_antisymm ?_ (cmat_card_ge F hl)⟩
  exact Finset.card_le_card (cmat_image_sub_V0 F w Finset.univ)

theorem cmat_cut_append {v P : List (Dig β)} (hv : CMatCut F v) (hvP : LegalLF β (v ++ P)) :
    CMatCut F (v ++ P) := by
  refine ⟨hvP, le_antisymm ?_ (cmat_card_ge F hvP)⟩
  rw [Nm.image_append, ← hv.2]
  exact Nm.image_card_le _ _

theorem cmat_cut_minImage {v : List (Dig β)} (hv : CMatCut F v) :
    CMatMinImage F (Nm.image Finset.univ v) := ⟨⟨v, hv.1, rfl⟩, hv.2⟩

/-- At a cut, `V₀·v = Q·v`. -/
theorem cmat_cut_V0_image {v : List (Dig β)} (hv : CMatCut F v) :
    Nm.image F.V0 v = Nm.image Finset.univ v := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Nm.mem_image_iff.1 hy
    exact Nm.run_mem_image v (Finset.mem_univ x)
  · rw [hv.2, ← cmat_image_univ_z_append]
    exact cmat_card_ge F (cmat_legal_z_append F hv.1)

/-- `y ↦ δ_{vR}(y)` maps `V₀` into `V₀` injectively. -/
theorem cmat_loop_spec (hP : IsPisot β) {v : List (Dig β)} (hv : CMatCut F v) :
    (∀ x ∈ F.V0, Nm.run (v ++ cmatReset F) x ∈ F.V0) ∧
      Set.InjOn (Nm.run (v ++ cmatReset F)) (F.V0 : Set Q) := by
  refine ⟨fun x _ => ?_, ?_⟩
  · rw [Nm.run_append]; exact cmat_run_reset_mem F _
  · have hl := (cmat_fullLegal_reset F hP hv.1).legalLF
    have hc : (Nm.image F.V0 (v ++ cmatReset F)).card = F.V0.card := by
      refine le_antisymm ?_ ?_
      · exact Finset.card_le_card (cmat_image_sub_V0 F v F.V0)
      · rw [← cmat_image_univ_z_append]
        exact cmat_card_ge F (cmat_legal_z_append F hl)
    exact Finset.injOn_of_card_image_eq hc

/-- `π(δ_{vR}) ∈ G`. -/
theorem cmat_loop_mem (hP : IsPisot β) {v : List (Dig β)} (hv : CMatCut F v) :
    F.toPerm (Nm.run (v ++ cmatReset F)) ∈ F.frameGroup := by
  refine Subgroup.subset_closure ⟨v ++ cmatReset F, (cmat_fullLegal_reset F hP hv.1).legalLF,
    (cmat_fullLegal_reset F hP hv.1).endsFull, ?_, rfl⟩
  refine Finset.eq_of_subset_of_card_le (cmat_image_sub_V0 F v F.V0) ?_
  rw [← cmat_image_univ_z_append]
  exact cmat_card_ge F (cmat_legal_z_append F (cmat_fullLegal_reset F hP hv.1).legalLF)

/-- The frame action of the continuation `P` at the cut `v`. -/
def cmatPi (v P : List (Dig β)) : Equiv.Perm F.V0 :=
  F.toPerm (Nm.run (v ++ P ++ cmatReset F)) * (F.toPerm (Nm.run (v ++ cmatReset F)))⁻¹

theorem cmat_pi_mem (hP : IsPisot β) {v P : List (Dig β)} (hv : CMatCut F v)
    (hvP : LegalLF β (v ++ P)) : cmatPi F v P ∈ F.frameGroup :=
  F.frameGroup.mul_mem (cmat_loop_mem F hP (cmat_cut_append F hv hvP))
    (F.frameGroup.inv_mem (cmat_loop_mem F hP hv))

/-- `ρ(δ_P s) = π_{v,P}(ρ s)` for every state `s` of the image `Q·v`. -/
theorem cmat_pi_apply (hP : IsPisot β) {v P : List (Dig β)} (hv : CMatCut F v)
    (hvP : LegalLF β (v ++ P)) {s : Q} (hs : s ∈ Nm.image Finset.univ v) :
    cmatRho F (Nm.run P s) = cmatPi F v P (cmatRho F s) := by
  rw [← cmat_cut_V0_image F hv] at hs
  obtain ⟨t, ht, rfl⟩ := Nm.mem_image_iff.1 hs
  have h1 := cmat_loop_spec F hP hv
  have h2 := cmat_loop_spec F hP (cmat_cut_append F hv hvP)
  have e1 : cmatRho F (Nm.run v t) = F.toPerm (Nm.run (v ++ cmatReset F)) ⟨t, ht⟩ := by
    apply Subtype.ext
    rw [F.toPerm_apply h1.1 h1.2]
    simp [cmatRho, Nm.run_append]
  have e2 : cmatRho F (Nm.run P (Nm.run v t)) =
      F.toPerm (Nm.run (v ++ P ++ cmatReset F)) ⟨t, ht⟩ := by
    apply Subtype.ext
    rw [F.toPerm_apply h2.1 h2.2]
    simp [cmatRho, Nm.run_append]
  rw [e1, e2, cmatPi, Equiv.Perm.mul_apply]
  congr 1
  exact (Equiv.symm_apply_apply _ _).symm

/-- At a cut, `ρ` is injective on the image and maps it onto `V₀`. -/
theorem cmat_rho_injOn (hP : IsPisot β) {v : List (Dig β)} (hv : CMatCut F v) :
    Set.InjOn (cmatRho F) (Nm.image Finset.univ v : Set Q) := by
  have hcut := cmat_cut_reset F hP hv.1
  have hc : ((Nm.image Finset.univ v).image (Nm.run (cmatReset F))).card =
      (Nm.image Finset.univ v).card := by
    have := hcut.2
    rw [Nm.image_append] at this
    rw [hv.2]; exact this
  intro a ha b hb hab
  exact Finset.injOn_of_card_image_eq hc ha hb (congrArg Subtype.val hab)

theorem cmat_rho_surj (hP : IsPisot β) {v : List (Dig β)} (hv : CMatCut F v) (t : F.V0) :
    ∃ s ∈ Nm.image Finset.univ v, cmatRho F s = t := by
  classical
  have hinj := cmat_rho_injOn F hP hv
  have hcard : ((Nm.image Finset.univ v).image (fun s => (cmatRho F s : Q))).card = F.V0.card := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj ha hb (Subtype.ext h)), hv.2]
  have hsub : (Nm.image Finset.univ v).image (fun s => (cmatRho F s : Q)) ⊆ F.V0 := by
    intro y hy
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
    exact (cmatRho F s).2
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have ht : (t : Q) ∈ (Nm.image Finset.univ v).image (fun s => (cmatRho F s : Q)) := by
    rw [heq]; exact t.2
  obtain ⟨s, hs, hst⟩ := Finset.mem_image.1 ht
  exact ⟨s, hs, Subtype.ext hst⟩

/-- The frame action depends only on the image of the cut. -/
theorem cmat_pi_congr (hP : IsPisot β) {v v' P : List (Dig β)} (hv : CMatCut F v)
    (hv' : CMatCut F v') (hvP : LegalLF β (v ++ P)) (hv'P : LegalLF β (v' ++ P))
    (himg : Nm.image Finset.univ v = Nm.image Finset.univ v') : cmatPi F v P = cmatPi F v' P := by
  ext t
  obtain ⟨s, hs, rfl⟩ := cmat_rho_surj F hP hv t
  rw [← cmat_pi_apply F hP hv hvP hs, ← cmat_pi_apply F hP hv' hv'P (himg ▸ hs)]

/-- Elements of `G` normalize `K`. -/
theorem cmat_frameGroup_normalizes {σ : Equiv.Perm F.V0}
    (hσ : σ ∈ F.frameGroup) : ∀ k ∈ F.frameK, σ * k * σ⁻¹ ∈ F.frameK :=
  fun k hk => F.conj_mem_frameK hσ hk

theorem cmat_pi_normalizes (hP : IsPisot β) {v P : List (Dig β)} (hv : CMatCut F v)
    (hvP : LegalLF β (v ++ P)) : ∀ k ∈ F.frameK, cmatPi F v P * k * (cmatPi F v P)⁻¹ ∈ F.frameK :=
  cmat_frameGroup_normalizes F (cmat_pi_mem F hP hv hvP)

/-! ### Entries in frame coordinates -/

open Classical in
theorem cmat_card_filter_eq (a y : F.V0) :
    ((Finset.univ.filter fun k : F.frameK => (k : Equiv.Perm F.V0) a = y).card : ℂ) =
      ∑ k : F.frameK, if a = (k : Equiv.Perm F.V0) y then 1 else 0 := by
  rw [Finset.card_filter]
  push_cast
  refine Fintype.sum_equiv (Equiv.inv F.frameK) _ _ fun k => ?_
  simp only [Equiv.inv_apply, Subgroup.coe_inv]
  congr 1
  exact propext ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩

/-- At an exit cut the centred entry is the centred point mass in frame coordinates. -/
theorem cmat_centred_eq (hP : IsPisot β) {v : List (Dig β)} (hv : CMatCut F v) {s u' : Q}
    (hs : s ∈ Nm.image Finset.univ v) (hu : u' ∈ Nm.image Finset.univ v) :
    ((((if s = u' then 1 else 0) - cmatCorr F u' s : ℝ)) : ℂ) =
      F.centeredVec (cmatRho F u') (cmatRho F s) := by
  classical
  unfold cmatCorr PisotFrame.centeredVec
  have hiff : s = u' ↔ cmatRho F s = cmatRho F u' :=
    ⟨fun h => h ▸ rfl, fun h => cmat_rho_injOn F hP hv hs hu h⟩
  push_cast
  rw [cmat_card_filter_eq]
  congr 1
  by_cases h : s = u'
  · simp [h]
  · have h' : ¬cmatRho F s = cmatRho F u' := fun h' => h (hiff.2 h')
    simp [h, h']

/-- At an exit cut the ordinary entry is the point mass in frame coordinates. -/
theorem cmat_ord_eq (hP : IsPisot β) {v : List (Dig β)} (hv : CMatCut F v) {s u' : Q}
    (hs : s ∈ Nm.image Finset.univ v) (hu : u' ∈ Nm.image Finset.univ v) :
    (if s = u' then (1 : ℝ) else 0) = if cmatRho F s = cmatRho F u' then 1 else 0 := by
  have hiff : s = u' ↔ cmatRho F s = cmatRho F u' :=
    ⟨fun h => h ▸ rfl, fun h => cmat_rho_injOn F hP hv hs hu h⟩
  by_cases h : s = u'
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

open Classical in
/-- `c_y ⊗ g ∈ 𝓗 ⊗ ℂ^{V₂}` for every `g`. -/
theorem cmat_centred_tensor_mem {V₂ : Type*} [Fintype V₂] (y : F.V0) (g : V₂ → ℂ) :
    (fun x : F.V0 × V₂ => F.centeredVec y x.1 * g x.2) ∈ perpInv (V₂ := V₂) F.frameK := by
  intro b h hh
  have e : ∀ x : F.V0, star (h x) * (F.centeredVec y x * g b) =
      g b * (star (h x) * F.centeredVec y x) := fun x => by ring
  simp only [e]
  rw [← Finset.mul_sum]
  have := F.sum_mul_centeredVec_of_inv (fun x => star (h x)) (fun k hk x => by rw [hh k hk x]) y
  rw [this, mul_zero]

end GelfondSarnak.PisotNumeration
