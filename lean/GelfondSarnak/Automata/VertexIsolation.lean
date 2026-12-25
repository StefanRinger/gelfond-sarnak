import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Noncommutative single-vertex isolation

This is the finite group argument following `b:aut-vertex-tuples`. The
ambient group is arbitrary: no commutation of its elements is used.
Only corrections supported at distinct coordinates are assembled.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

variable {ι G : Type*} [Fintype ι] [Group G]

/-- A group element placed at every vertex above a fixed nonempty subset. -/
def upperVertexTuple (S : Finset ι) (g : G) : Finset ι → G :=
  fun I => if S ⊆ I then g else 1

/-- Paper: b:aut-vertex-tuples. Descending subset induction turns
upper-vertex tuples into tuples supported at one prescribed vertex. -/
theorem singleVertex_of_upperVertexTuples (D : Subgroup (Finset ι → G)) (g : G)
    (hupper : ∀ S : Finset ι, S.Nonempty → upperVertexTuple S g ∈ D)
    (S : Finset ι) (hS : S.Nonempty) : Pi.mulSingle S g ∈ D := by
  have hall : ∀ S : Finset ι, S.Nonempty → Pi.mulSingle S g ∈ D := by
    intro S
    refine Finset.strongDownwardInductionOn (n := Fintype.card ι)
      (p := fun T : Finset ι => T.Nonempty → Pi.mulSingle T g ∈ D)
      S ?_ (Finset.card_le_univ S)
    · intro T ih hcard hT
      let correction : Finset ι → G := fun I => if T ⊂ I then g⁻¹ else 1
      have hcorrection : correction ∈ D := by
        apply Subgroup.pi_mem_of_mulSingle_mem
        intro I
        by_cases hTI : T ⊂ I
        · have hI : I.Nonempty := hT.mono (Finset.ssubset_iff_subset_ne.mp hTI).1
          have hsingle := ih (Finset.card_le_univ I) hTI hI
          simpa only [correction, if_pos hTI, Pi.mulSingle_inv] using D.inv_mem hsingle
        · simp only [correction, if_neg hTI, Pi.mulSingle_one]
          exact D.one_mem
      have hproduct : upperVertexTuple T g * correction = Pi.mulSingle T g := by
        funext I
        by_cases hIT : I = T
        · subst I
          simp [upperVertexTuple, correction]
        · by_cases hTI : T ⊆ I
          · have hstrict : T ⊂ I :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hTI, Ne.symm hIT⟩
            simp [upperVertexTuple, correction, hTI, hstrict, Pi.mulSingle_eq_of_ne hIT]
          · have hstrict : ¬ T ⊂ I := fun h => hTI (Finset.ssubset_iff_subset_ne.mp h).1
            simp [upperVertexTuple, correction, hTI, hstrict, Pi.mulSingle_eq_of_ne hIT]
      rw [← hproduct]
      exact D.mul_mem (hupper T hT) hcorrection
  exact hall S hS

/-- The exact noncommutative tuple produced by a progression and its flat
comparison. Subtraction is in the index, and multiplication is in `G`. -/
def vertexComparisonTuple (b : ℕ → G) (p : ℕ) (S : Finset ι) : Finset ι → G :=
  fun I => b (p - S.card + (S ∩ I).card) * (b (p - S.card))⁻¹

/-- The ratio identity used to remove lower-index entries without
interchanging factors. -/
theorem vertexRatio_factor (b : ℕ → G) (i j : ℕ) :
    b i * (b j)⁻¹ = (b i * (b 0)⁻¹) * (b j * (b 0)⁻¹)⁻¹ := by
  simp [mul_assoc]

/-- Paper: b:aut-vertex-tuples. The displayed progression tuples
isolate `b p * (b 0)⁻¹` at every nonempty vertex. The initial constant
segment, the tuples, and ordinary subgroup closure are the only inputs. -/
theorem vertexComparison_isolates (D : Subgroup (Finset ι → G))
    (b : ℕ → G) (n : ℕ)
    (hflat : ∀ i : ℕ, i < Fintype.card ι → b i = b 0)
    (htuples : ∀ p : ℕ, Fintype.card ι ≤ p → p ≤ n →
      ∀ S : Finset ι, S.Nonempty → vertexComparisonTuple b p S ∈ D) :
    ∀ p : ℕ, p ≤ n → ∀ I : Finset ι, I.Nonempty →
      Pi.mulSingle I (b p * (b 0)⁻¹) ∈ D := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hpn I hI
    by_cases hpa : p < Fintype.card ι
    · rw [hflat p hpa, mul_inv_cancel, Pi.mulSingle_one]
      exact D.one_mem
    · have hap : Fintype.card ι ≤ p := Nat.le_of_not_gt hpa
      apply singleVertex_of_upperVertexTuples D (b p * (b 0)⁻¹) _ I hI
      intro S hS
      have hSp : S.card ≤ p := (Finset.card_le_univ S).trans hap
      have hSpos : 0 < S.card := Finset.card_pos.mpr hS
      let j := p - S.card
      have hjp : j < p := by dsimp [j]; omega
      let correction : Finset ι → G := fun J =>
        if S ⊆ J then b j * (b 0)⁻¹ else (vertexComparisonTuple b p S J)⁻¹
      have hcorrection : correction ∈ D := by
        apply Subgroup.pi_mem_of_mulSingle_mem
        intro J
        by_cases hSJ : S ⊆ J
        · have hJ : J.Nonempty := hS.mono hSJ
          simpa only [correction, if_pos hSJ] using ih j hjp (hjp.le.trans hpn) J hJ
        · by_cases hJ : J.Nonempty
          · have hinter : S ∩ J ⊂ S := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_left, fun heq => hSJ (Finset.inter_eq_left.mp heq)⟩
            have hintercard := Finset.card_lt_card hinter
            let i := p - S.card + (S ∩ J).card
            have hip : i < p := by dsimp [i]; omega
            have hi := ih i hip (hip.le.trans hpn) J hJ
            have hj := ih j hjp (hjp.le.trans hpn) J hJ
            have hentry : Pi.mulSingle J (vertexComparisonTuple b p S J) ∈ D := by
              have hprod := D.mul_mem hi (D.inv_mem hj)
              rw [← Pi.mulSingle_inv, ← Pi.mulSingle_mul] at hprod
              change Pi.mulSingle J (b i * (b j)⁻¹) ∈ D
              rw [vertexRatio_factor b i j]
              exact hprod
            simpa only [correction, if_neg hSJ, Pi.mulSingle_inv] using D.inv_mem hentry
          · have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
            subst J
            simp only [correction, if_neg hSJ, vertexComparisonTuple,
              Finset.inter_empty, Finset.card_empty, Nat.add_zero, mul_inv_cancel,
              inv_one, Pi.mulSingle_one]
            exact D.one_mem
      have hproduct : vertexComparisonTuple b p S * correction =
          upperVertexTuple S (b p * (b 0)⁻¹) := by
        funext J
        by_cases hSJ : S ⊆ J
        · have hinter : S ∩ J = S := Finset.inter_eq_left.mpr hSJ
          simp [vertexComparisonTuple, correction, upperVertexTuple, hSJ, hinter,
            Nat.sub_add_cancel hSp, j, mul_assoc]
        · simp [correction, upperVertexTuple, hSJ]
      rw [← hproduct]
      exact D.mul_mem (htuples p hap hpn S hS) hcorrection

end
end GelfondSarnak.Automata
