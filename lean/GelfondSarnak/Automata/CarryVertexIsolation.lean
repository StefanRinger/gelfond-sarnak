import GelfondSarnak.Automata.CarryControlWords
import GelfondSarnak.Automata.VertexIsolation

/-!
# The actual carry comparisons isolate the whole canonical kernel

Proper-vertex image-kernel entries are removed one coordinate at a time.
The full entry is then corrected modulo the image kernel. Finally the
proved defining relations identify the normal closure with an overgroup
of the canonical carry kernel, without making the tuple subgroup normal.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- Isolate one coordinate of an actual tuple when its other coordinates
are already available as isolated elements. The group may be noncommutative. -/
theorem single_mem_of_other_components {I G : Type*} [Fintype I] [DecidableEq I] [Group G]
    (D : Subgroup (I → G)) (i : I) (f : I → G) (hf : f ∈ D)
    (hother : ∀ j, j ≠ i → Pi.mulSingle j (f j) ∈ D) :
    Pi.mulSingle i (f i) ∈ D := by
  let correction : I → G := fun j => if j = i then 1 else (f j)⁻¹
  have hc : correction ∈ D := by
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro j
    by_cases hji : j = i
    · simp only [correction, if_pos hji, Pi.mulSingle_one]
      exact D.one_mem
    · simpa only [correction, if_neg hji, Pi.mulSingle_inv] using D.inv_mem (hother j hji)
  have heq : f * correction = Pi.mulSingle i (f i) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [correction]
    · simp [correction, hji, Pi.mulSingle_eq_of_ne hji]
  rw [← heq]
  exact D.mul_mem hf hc

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. Remove every proper-vertex K₁ component
of an actual carry comparison and correct its full component modulo K₁.
The empty vertex is required to cancel exactly, as in the actual construction. -/
theorem fullVertex_mem_of_carry_comparison {J : Type*} [Fintype J] [Nonempty J]
    (D : Subgroup (Finset J → F.transitionGroup))
    (hK₁ : ∀ I : Finset J, I.Nonempty → ∀ k ∈ F.imageKernel, Pi.mulSingle I k ∈ D)
    (f : Finset J → F.transitionGroup) (hf : f ∈ D) (hempty : f ∅ = 1)
    (hproper : ∀ I : Finset J, I ≠ Finset.univ → I.Nonempty → f I ∈ F.imageKernel)
    (g : F.transitionGroup)
    (hfull : QuotientGroup.mk' F.imageKernel (f Finset.univ) =
      QuotientGroup.mk' F.imageKernel g) :
    Pi.mulSingle (Finset.univ : Finset J) g ∈ D := by
  have hsingle : Pi.mulSingle (Finset.univ : Finset J) (f Finset.univ) ∈ D := by
    apply single_mem_of_other_components D Finset.univ f hf
    intro I hI
    by_cases hne : I.Nonempty
    · exact hK₁ I hne _ (hproper I hI hne)
    · have hzero : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst I
      simpa only [hempty, Pi.mulSingle_one] using D.one_mem
  have hbad : f Finset.univ * g⁻¹ ∈ F.imageKernel := QuotientGroup.eq_iff_div_mem.mp hfull
  have hbadSingle := hK₁ Finset.univ Finset.univ_nonempty _ hbad
  have h := D.mul_mem (D.inv_mem hbadSingle) hsingle
  rw [← Pi.mulSingle_inv, ← Pi.mulSingle_mul] at h
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using h

/-- Paper: b:finite-window. Once the actual K₁ entries and every
conjugated displayed carry comparison are isolated, the whole canonical
carry kernel is isolated. The ambient tuple subgroup is not assumed normal. -/
theorem carryKernel_single_mem_of_comparisons {I : Type*} [DecidableEq I]
    (hq : 2 ≤ q) (D : Subgroup (I → F.transitionGroup)) (i : I)
    (hK₁ : ∀ k ∈ F.imageKernel, Pi.mulSingle i k ∈ D)
    (hcomparison : ∀ d : ℕ, 1 ≤ d → d < q → ∀ σ : F.transitionGroup,
      Pi.mulSingle i (σ * carryComparisonRelation hq F.baseDigit d * σ⁻¹) ∈ D)
    {k : F.transitionGroup} (hk : k ∈ F.carryKernel hq) : Pi.mulSingle i k ∈ D := by
  let T : Set F.transitionGroup := (F.imageKernel : Set F.transitionGroup) ∪
    Set.range (fun d : {d : ℕ // 1 ≤ d ∧ d < q} => carryComparisonRelation hq F.baseDigit d.val)
  let N := Subgroup.normalClosure T
  have hK₁N : F.imageKernel ≤ N := by
    intro g hg
    exact Subgroup.subset_normalClosure (Or.inl hg)
  have hcompN : ∀ d : ℕ, 1 ≤ d → d < q → carryComparisonRelation hq F.baseDigit d ∈ N := by
    intro d hd hdq
    exact Subgroup.subset_normalClosure (Or.inr ⟨⟨d, hd, hdq⟩, rfl⟩)
  have hKN : F.carryKernel hq ≤ N := F.carryKernel_le_of_comparison_relations hq N hK₁N hcompN
  let e : F.transitionGroup →* (I → F.transitionGroup) :=
    MonoidHom.mulSingle (fun _ : I => F.transitionGroup) i
  have hND : N ≤ D.comap e := by
    change Subgroup.closure (Group.conjugatesOfSet T) ≤ D.comap e
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨g, hg, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨σ, rfl⟩ := isConj_iff.mp hc
    rcases hg with hg | ⟨d, rfl⟩
    · exact hK₁ _ ((inferInstance : F.imageKernel.Normal).conj_mem g hg σ)
    · exact hcomparison d.val d.property.1 d.property.2 σ
  exact hND (hKN hk)

/-- Paper: b:finite-window. A family of actual carry tuples with the
proved proper/full-vertex quotient formulas isolates all of K at the full
vertex. Its geometric hypotheses are finite explicit tuple statements. -/
theorem carryKernel_fullVertex_mem_of_tuples {J : Type*} [Fintype J] [Nonempty J]
    (hq : 2 ≤ q) (D : Subgroup (Finset J → F.transitionGroup))
    (hK₁ : ∀ I : Finset J, I.Nonempty → ∀ k ∈ F.imageKernel, Pi.mulSingle I k ∈ D)
    (tuple : ℕ → F.transitionGroup → Finset J → F.transitionGroup)
    (hmem : ∀ d : ℕ, 1 ≤ d → d < q → ∀ σ, tuple d σ ∈ D)
    (hempty : ∀ d : ℕ, 1 ≤ d → d < q → ∀ σ, tuple d σ ∅ = 1)
    (hproper : ∀ d : ℕ, 1 ≤ d → d < q → ∀ σ,
      ∀ I : Finset J, I ≠ Finset.univ → I.Nonempty → tuple d σ I ∈ F.imageKernel)
    (hfull : ∀ d : ℕ, 1 ≤ d → d < q → ∀ σ,
      QuotientGroup.mk' F.imageKernel (tuple d σ Finset.univ) =
        QuotientGroup.mk' F.imageKernel (σ * carryComparisonRelation hq F.baseDigit d * σ⁻¹))
    {k : F.transitionGroup} (hk : k ∈ F.carryKernel hq) :
    Pi.mulSingle (Finset.univ : Finset J) k ∈ D := by
  apply F.carryKernel_single_mem_of_comparisons hq D Finset.univ
    (hK₁ Finset.univ Finset.univ_nonempty) _ hk
  intro d hd hdq σ
  exact F.fullVertex_mem_of_carry_comparison D hK₁ (tuple d σ) (hmem d hd hdq σ)
    (hempty d hd hdq σ) (hproper d hd hdq σ) _ (hfull d hd hdq σ)

end ResetFrame
end
end GelfondSarnak.Automata
