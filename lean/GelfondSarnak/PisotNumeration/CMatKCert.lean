import GelfondSarnak.PisotNumeration.CMatKFrame

/-!
# Certificate classes generate `K` (`c:contact-edges`, colour form)

Paper, Appendix `pisot.tex`, Lemma `c:contact-edges` and the proof of Theorem `c:matrix-cube`:
"Their left frame quotient is the color. … Taking all conjugates therefore includes every
defining normal generator of `K`."

* `cmatK_gen_crit`: if for every certificate `e` four class members have the product of the two
  quotients `σ_a σ_b⁻¹ σ_{a'} σ_{b'}⁻¹ = X c_e X⁻¹` at the reference factor and trivial products
  at the other factors, `K ≤ ⟨c_e⟩` and `X` normalizes `K`, then the class condition `CMatGen`
  holds.
* `cmatK_four_trivial`: at a factor where the `a`-window and the `τ`-window are separated by a
  reset, the four-fold product of the actions is trivial.
* `cmatK_ref_act`: at the reference factor a layout of segments with compensating words acts by
  `Π ζ g(V₀, Y_{a,τ}) D` with `Π` independent of the slot.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-- Paper: c:contact-edges (the class condition from four-fold products). -/
theorem cmatK_gen_crit {V V₂ : Type*} (K : Subgroup (Equiv.Perm V)) {ne n : ℕ}
    (c : Fin ne → Equiv.Perm V) (hK : K ≤ Subgroup.closure (Set.range c)) (X : Equiv.Perm V)
    (hX : ∀ k ∈ K, X⁻¹ * k * X ∈ K) (σ : Fin n → Equiv.Perm V) (τ : Fin n → Equiv.Perm V₂)
    (h4 : ∀ e, ∃ a b a' b', σ a * (σ b)⁻¹ * (σ a' * (σ b')⁻¹) = X * c e * X⁻¹ ∧
      τ a * (τ b)⁻¹ * (τ a' * (τ b')⁻¹) = 1) :
    CMatGen K (fun a => (σ a)⁻¹) (fun a => (τ a)⁻¹) := by
  intro k hk
  set H : Subgroup (Equiv.Perm V × Equiv.Perm V₂) := Subgroup.closure
    {g | ∃ a b, g = ((((fun a => (σ a)⁻¹) a)⁻¹ * (fun a => (σ a)⁻¹) b,
      ((fun a => (τ a)⁻¹) a)⁻¹ * (fun a => (τ a)⁻¹) b) : Equiv.Perm V × Equiv.Perm V₂)}
    with hH
  have hgen : ∀ a b, ((σ a * (σ b)⁻¹, τ a * (τ b)⁻¹) : Equiv.Perm V × Equiv.Perm V₂) ∈ H :=
    fun a b => Subgroup.subset_closure ⟨a, b, by simp⟩
  have hc : ∀ e, ((X * c e * X⁻¹, 1) : Equiv.Perm V × Equiv.Perm V₂) ∈ H := by
    intro e
    obtain ⟨a, b, a', b', h1, h2⟩ := h4 e
    have := H.mul_mem (hgen a b) (hgen a' b')
    rwa [Prod.mk_mul_mk, h1, h2] at this
  have hcl : ∀ g ∈ Subgroup.closure (Set.range c),
      ((X * g * X⁻¹, 1) : Equiv.Perm V × Equiv.Perm V₂) ∈ H := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      exact hc e
    | one =>
      have : ((X * 1 * X⁻¹, 1) : Equiv.Perm V × Equiv.Perm V₂) = 1 := by
        rw [mul_one, mul_inv_cancel]; rfl
      rw [this]; exact H.one_mem
    | mul x y _ _ hx hy =>
      have := H.mul_mem hx hy
      rw [Prod.mk_mul_mk, mul_one] at this
      convert this using 2
      group
    | inv x _ hx =>
      have := H.inv_mem hx
      rw [Prod.inv_mk, inv_one] at this
      convert this using 2
      group
  have := hcl _ (hK (hX k hk))
  convert this using 2
  group

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-- The image of a cut ending with `z` is `V₀`. -/
theorem cmatK_cut_image_z {c : List (Dig β)} (hc : CMatCut F (c ++ F.z)) :
    Nm.image Finset.univ (c ++ F.z) = F.V0 :=
  cmatK_cut_image_eq F hc (cmatK_image_z_sub F c _)

/-- Paper: c:matrix-cube (a reset between the `a`- and the `τ`-window makes the four-fold
product trivial). -/
theorem cmatK_four_trivial (hP : IsPisot β) {c Lo M₁ M₂ Hi : List (Dig β)}
    (A T : Bool → List (Dig β))
    (hleg : ∀ a τ, LegalLF β (c ++ (Lo ++ A a ++ M₁ ++ cmatReset F ++ M₂ ++ T τ ++ Hi))) :
    cmatPi F c (Lo ++ A true ++ M₁ ++ cmatReset F ++ M₂ ++ T true ++ Hi) *
        (cmatPi F c (Lo ++ A true ++ M₁ ++ cmatReset F ++ M₂ ++ T false ++ Hi))⁻¹ *
      (cmatPi F c (Lo ++ A false ++ M₁ ++ cmatReset F ++ M₂ ++ T false ++ Hi) *
        (cmatPi F c (Lo ++ A false ++ M₁ ++ cmatReset F ++ M₂ ++ T true ++ Hi))⁻¹) = 1 := by
  have hβ : 1 < β := hP.2.1
  have e : ∀ a τ, Lo ++ A a ++ M₁ ++ cmatReset F ++ M₂ ++ T τ ++ Hi =
      (Lo ++ A a ++ M₁ ++ cmatReset F) ++ (M₂ ++ T τ ++ Hi) := by
    intro a τ; simp only [List.append_assoc]
  have hcut : ∀ a, CMatCut F (c ++ (Lo ++ A a ++ M₁ ++ cmatReset F)) := by
    intro a
    have h := hleg a true
    set τ := true
    rw [e a τ, ← List.append_assoc] at h
    have h1 : LegalLF β (c ++ (Lo ++ A a ++ M₁)) := by
      have := LegalLF.infix hβ (a := []) (c := cmatReset F ++ (M₂ ++ T τ ++ Hi))
        (b := c ++ (Lo ++ A a ++ M₁)) (by simpa [List.append_assoc] using h)
      exact this
    have := cmat_cut_reset F hP h1
    simpa [List.append_assoc] using this
  have himg : ∀ a, Nm.image Finset.univ (c ++ (Lo ++ A a ++ M₁ ++ cmatReset F)) = F.V0 := by
    intro a
    have h := hcut a
    have e2 : c ++ (Lo ++ A a ++ M₁ ++ cmatReset F) =
        c ++ (Lo ++ A a ++ M₁ ++ List.replicate (g0 β) ⟨0, Nat.succ_pos _⟩) ++ F.z := by
      simp [cmatK_reset_append_z, List.append_assoc]
    rw [e2] at h ⊢
    exact cmatK_cut_image_z F h
  have hsplit : ∀ a τ, cmatPi F c (Lo ++ A a ++ M₁ ++ cmatReset F ++ M₂ ++ T τ ++ Hi) =
      cmatPi F (c ++ (Lo ++ A false ++ M₁ ++ cmatReset F)) (M₂ ++ T τ ++ Hi) *
        cmatPi F c (Lo ++ A a ++ M₁ ++ cmatReset F) := by
    intro a τ
    rw [e a τ, cmatK_pi_append]
    congr 1
    refine cmat_pi_congr F hP (hcut a) (hcut false) ?_ ?_ ((himg a).trans (himg false).symm)
    · have h := hleg a τ; rw [e a τ, ← List.append_assoc] at h; exact h
    · have h := hleg false τ; rw [e false τ, ← List.append_assoc] at h; exact h
  rw [hsplit, hsplit, hsplit, hsplit]
  group

/-! ### The reference layout -/

/-- The compensation condition of a slot word `t` against the slots `B` above:
`act(B) ζ g(V₀, t) = ζ`. -/
def CMatKComp (t : List (Dig β)) (B : List (List (Dig β) × List (Dig β))) : Prop :=
  cmatKSegsAct F B * cmatKZeta F * F.toPerm (F.gAct F.V0 t) = cmatKZeta F

/-- Paper: c:matrix-cube (the action of the reference window on a compensated layout). -/
theorem cmatK_ref_act (hP : IsPisot β) {c f₁ f₂ : List (Dig β)} (hc : CMatCut F c)
    (A B : List (List (Dig β) × List (Dig β)))
    (hA : ∀ p ∈ A, FullLegal β p.1 ∧ FullLegal β p.2)
    (hB : ∀ p ∈ B, FullLegal β p.1 ∧ FullLegal β p.2) {Y t : List (Dig β)}
    (hY : FullLegal β Y) (ht : FullLegal β t) (hcomp : CMatKComp F t B)
    (hleg : LegalLF β (c ++ (f₁ ++ cmatKSegs F (A ++ (Y, t) :: B) ++ f₂))) :
    cmatPi F c (f₁ ++ cmatKSegs F (A ++ (Y, t) :: B) ++ f₂) =
      cmatPiImg F F.V0 f₂ * cmatKZeta F * F.toPerm (F.gAct F.V0 Y) *
        (cmatKSegsAct F A * cmatPi F c f₁) := by
  have hβ : 1 < β := hP.2.1
  set l := A ++ (Y, t) :: B with hl
  have hlf : ∀ p ∈ l, FullLegal β p.1 ∧ FullLegal β p.2 := by
    intro p hp
    rw [hl, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    · exact hA p hp
    · exact ⟨hY, ht⟩
    · exact hB p hp
  have hcf₁ : CMatCut F (c ++ f₁) := by
    refine cmat_cut_append F hc ?_
    exact LegalLF.infix hβ (a := []) (c := cmatKSegs F l ++ f₂) (by simpa [List.append_assoc]
      using hleg)
  have hcl : CMatCut F (c ++ f₁ ++ cmatKSegs F l) := by
    refine cmat_cut_append F hcf₁ ?_
    exact LegalLF.infix hβ (a := []) (c := f₂) (by simpa [List.append_assoc] using hleg)
  have hlast : ∃ u, c ++ f₁ ++ cmatKSegs F l = u ++ F.z := by
    obtain ⟨l', p, hlp⟩ : ∃ l' p, l = l' ++ [p] := by
      refine ⟨l.dropLast, l.getLast (by simp [hl]), (List.dropLast_append_getLast _).symm⟩
    refine ⟨c ++ f₁ ++ cmatKSegs F l' ++ (cmatReset F ++ p.1 ++ F.z ++ p.2), ?_⟩
    rw [hlp, cmatK_segs_append]
    simp [cmatKSegs, cmatKSeg, List.append_assoc]
  have himg : Nm.image Finset.univ (c ++ f₁ ++ cmatKSegs F l) = F.V0 := by
    obtain ⟨u, hu⟩ := hlast
    rw [hu] at hcl ⊢
    exact cmatK_cut_image_z F hcl
  have hupper : cmatPi F (c ++ f₁ ++ cmatKSegs F l) f₂ = cmatPiImg F F.V0 f₂ := by
    have h := cmat_piImg_eq F hP hcl (P := f₂) (by simpa [List.append_assoc] using hleg)
    rw [himg] at h
    exact h.symm
  rw [cmatK_pi_append, cmatK_pi_append, cmatK_pi_segs F hP l hlf hcf₁, ← List.append_assoc,
    hupper, hl, cmatK_segsAct_append]
  simp only [cmatKSegsAct, cmatKSegAct]
  unfold CMatKComp at hcomp
  have e : cmatKSegsAct F B * (cmatKZeta F * F.toPerm (F.gAct F.V0 t) *
      F.toPerm (F.gAct F.V0 Y)) = cmatKZeta F * F.toPerm (F.gAct F.V0 Y) := by
    rw [← mul_assoc, ← mul_assoc, hcomp]
  rw [e]
  group

/-- The four-fold product at the reference factor is the conjugated certificate generator. -/
theorem cmatK_ref_four (X D : Equiv.Perm F.V0) (Y : Bool → Bool → List (Dig β)) :
    (X * F.toPerm (F.gAct F.V0 (Y true true)) * D) *
        (X * F.toPerm (F.gAct F.V0 (Y true false)) * D)⁻¹ *
      ((X * F.toPerm (F.gAct F.V0 (Y false false)) * D) *
        (X * F.toPerm (F.gAct F.V0 (Y false true)) * D)⁻¹) = X * F.certGen Y * X⁻¹ := by
  unfold PisotFrame.certGen PisotFrame.R
  group

end GelfondSarnak.PisotNumeration
