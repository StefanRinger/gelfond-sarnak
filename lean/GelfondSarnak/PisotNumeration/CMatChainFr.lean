import GelfondSarnak.PisotNumeration.CMatChainProd
import GelfondSarnak.PisotNumeration.CMatInner

/-!
# From window words to framed chains (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "Independently cycle at all
centres and average in low-to-high order. The resulting product of class averages and
intervening permutations has norm at most `(1 − ε)^{c₄W}` when `c₄W` centres succeed."

`cmat_framed_of_chain`: if along every class move `m` the integrand at the moved base is the
product of the entries on the window words `L_i · stk_i(m) · H_i` (with the hypotheses of
`cmat_prod_chain`), and the class condition `CMatGen` holds for the stage permutations at the
positioned centres, then the base is a framed chain point (`CMatFramed`) in the sense of
`cmat_inner_bound`, with `V = V₀`, `V₂ = ι → V₀` and the constant
`B = |V₀ × (ι → V₀)| 2^{|ι|+1}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β) {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The norm constant of the boundary tensors. -/
def cmatB (F : PisotFrame Nm β) (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  (Fintype.card (F.V0 × (ι → F.V0)) : ℝ) * 2 ^ (Fintype.card ι + 1)

theorem cmat_B_nonneg : 0 ≤ cmatB F ι := by unfold cmatB; positivity

open Classical in
/-- Paper: c:matrix-cube (a base point whose class moves act by framed chains). -/
theorem cmat_framed_of_chain (hP : IsPisot β) {X : Type*} [AddCommGroup X] {N : ℕ}
    (t : Fin N → Fin n → X) (pos : Fin N → X → Option (Fin n)) (G : X → ℂ) (x : X)
    (E : ι → CMatEntry Q) (hEu : ∀ i, (E i).out.u ∈ (E i).out.U) (L H : ι → List (Dig β))
    (P : ι → Fin N → Fin n → List (Dig β)) (i₀ : ι) (h₀ : (E i₀).centred = true)
    (hL : ∀ i, CMatCut F (L i))
    (hleg : ∀ i m, LegalLF β (L i ++ cmatStk N (P i) m ++ H i))
    (hX : ∀ i, CMatStkImg (Nm := Nm) (Nm.image Finset.univ (L i)) N (P i))
    (hU : ∀ i, Nm.image (E i).inp.U (L i) = Nm.image Finset.univ (L i)) (m₀ : Fin N → Fin n)
    (hcond : ∀ i m, CMatCond (Nm := Nm) (E i) (L i ++ cmatStk N (P i) m ++ H i) ↔
      CMatCond (Nm := Nm) (E i) (L i ++ cmatStk N (P i) m₀ ++ H i))
    (hG : ∀ m, G (cmatShift t pos x m) =
      ∏ i, ((cmatEntryVal F (E i) (L i ++ cmatStk N (P i) m ++ H i) : ℝ) : ℂ))
    (hgen : ∀ v, pos v x ≠ none → CMatGen F.frameK
      (fun a => (cmatStages F N L P i₀ v a).1⁻¹) (fun a => (cmatStages F N L P i₀ v a).2⁻¹)) :
    CMatFramed (V₂ := ι → F.V0) F.frameK t pos G (cmatB F ι) x := by
  refine ⟨cmatStages F N L P i₀, cmatPhi F N E L H P i₀, cmatStart F E L i₀,
    ∏ i, if CMatCond (Nm := Nm) (E i) (L i ++ cmatStk N (P i) m₀ ++ H i) then 1 else 0,
    ?_, cmat_phi_mem F hP N E L H P i₀ h₀, cmat_phi_norm F N E L H P i₀,
    fun v a => cmat_stages_normalizes F hP N L P i₀ v a, hgen, fun m => ?_⟩
  · rw [norm_prod]
    refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    split_ifs <;> simp
  · rw [hG m]
    exact cmat_prod_chain F hP N E hEu L H P i₀ hL hleg hX hU m₀ hcond m

end GelfondSarnak.PisotNumeration
