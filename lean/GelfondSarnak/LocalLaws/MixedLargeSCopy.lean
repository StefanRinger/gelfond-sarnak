import GelfondSarnak.LocalLaws.MixedLargeSBoxRep
import GelfondSarnak.PisotNumeration.COstSAct

/-!
# The actual summands of case Z in the copy coordinates

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Z: in Type I the
summand is `f(m_1 y)`, in Type II it is `f(m_1 y) conj f(m_2 y)`; both are the products over
the groups of `e(±(D(m_i y) + ∑_j θ'_j z(R_ij(y)) + ∑_j ∑_a α'_{a,j} s_{q_a}(R_ij(y))))`
(`mixedsAct`).

Modelled on `PisotNumeration.COst.costs_copy_F` (file `PisotNumeration/COstSAct.lean`).

* `mixeds_act_prod`: `mixedsAct` as a product over the groups;
* `mixeds_copy`: one group is `f(m_i y)`;
* `mixeds_act_one`, `mixeds_act_two`: the summands of Type I and Type II.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open scoped ComplexConjugate

/-- `mixedsAct` as a product over the groups. -/
theorem mixeds_act_prod {sh : COstLShape} (pp : COstSPoly sh) {r : ℕ} (q : Fin r → ℕ)
    (Sz : Finset ℕ) (S : Fin r → Finset ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ)
    (n : ℤ) :
    mixedsAct pp q Sz S θ α D n = ∏ i, GelfondSarnak.e (ccharSign i *
      (D.eval ((pp.mm i : ℝ) * n) + ∑ j, mixedsThZ Sz θ (pp.jj j) *
        (z mixedZeckA (costsVN pp i j n) : ℝ) +
        ∑ j, ∑ a, mixedsAlO S α a (pp.jj j) * (ordZ (q a) (costsVN pp i j n : ℤ) : ℝ))) := by
  unfold mixedsAct costsAct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← GelfondSarnak.e_add]
  congr 1
  ring

section copy

variable {P : Polynomial ℚ} (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
  (hlead : 0 < P.leadingCoeff) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
  {ng : ℕ} (hng : ng = 1 ∨ ng = 2) (jstar : Fin (mixedPositions Sz S).card)
  {υ Lstar sB C₁ : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar)
  (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (Q₀ : Polynomial ℝ) (mm : Fin ng → ℤ) (hmm : ∀ i, mm i ≠ 0)

include hPI in
/-- Paper: `cllt:mixed-translation`: one group of the product is `f(m_i y)`. -/
theorem mixeds_copy {x₀ : ℝ}
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (i : Fin ng) (hm : 0 ≤ mm i) (y : ℤ) (hy : 0 ≤ y) (hyx : x₀ ≤ (mm i : ℝ) * y) :
    GelfondSarnak.e (Q₀.eval ((mm i : ℝ) * y) +
      ∑ j : Fin (mixedPositions Sz S).card, mixedsThZ Sz θ (ccharEnum (mixedPositions Sz S) j) *
        (z mixedZeckA (costsVN (costsPP P hP1 hlead (mixedPositions Sz S) ng hng jstar υ Lstar sB
          C₁ hυ hL (fun _ => 0) mm hmm) i j y) : ℝ) +
      ∑ j : Fin (mixedPositions Sz S).card, ∑ a,
        mixedsAlO S α a (ccharEnum (mixedPositions Sz S) j) *
          (ordZ (q a) (costsVN (costsPP P hP1 hlead (mixedPositions Sz S) ng hng jstar υ Lstar sB
            C₁ hυ hL (fun _ => 0) mm hmm) i j y : ℤ) : ℝ)) =
      mixedPhase P q Sz S θ α Q₀ ((mm i).toNat * y.toNat) := by
  set pp := costsPP P hP1 hlead (mixedPositions Sz S) ng hng jstar υ Lstar sB C₁ hυ hL
    (fun _ => 0) mm hmm with hpp
  rw [mixeds_phase_split, ← costs_copy_F mixedZeckA hPI hP1 hlead (mixedPositions Sz S) hng
    jstar hυ hL (fun _ => 0) (mixedsThZ Sz θ) Q₀ mm hmm hx₀ i hm y hy hyx, ← GelfondSarnak.e_add]
  congr 1
  congr 1
  unfold mixedsOrdPart
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← csmp4_sum_enum (mixedPositions Sz S)
    (fun p => mixedsAlO S α a p * (ordZ (q a) (intEval P ((mm i).toNat * y.toNat + p)) : ℝ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : 0 ≤ pp.mm i * y + pp.jj j :=
    add_nonneg (mul_nonneg hm hy) (Nat.cast_nonneg _)
  have hzx : x₀ ≤ (pp.mm i : ℝ) * y + pp.jj j := by
    have : (0 : ℝ) ≤ pp.jj j := Nat.cast_nonneg _
    change x₀ ≤ (mm i : ℝ) * y + pp.jj j
    linarith
  obtain ⟨-, -, hVN⟩ := costs_VN_spec pp rfl rfl rfl hPI hx₀ i j y hz hzx
  have key : ordZ (q a) (costsVN pp i j y : ℤ) =
      ordZ (q a) (intEval P ((mm i).toNat * y.toNat + ccharEnum (mixedPositions Sz S) j)) := by
    unfold ordZ
    rw [Int.toNat_natCast, hVN]
    change digitSum (q a) (intEval P (mm i * y + (ccharEnum (mixedPositions Sz S) j : ℤ)).toNat +
      ((0 : ℕ) : ℤ)).toNat = digitSum (q a) (intEval P ((mm i).toNat * y.toNat +
        ccharEnum (mixedPositions Sz S) j)).toNat
    rw [Nat.cast_zero, add_zero]
    congr 3
    have : mm i * y + (ccharEnum (mixedPositions Sz S) j : ℤ) =
        (((mm i).toNat * y.toNat + ccharEnum (mixedPositions Sz S) j : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hy]
    rw [this, Int.toNat_natCast]
  rw [key]

end copy

/-- The summand of Type I: one group. -/
theorem mixeds_act_one {sh : COstLShape} (hng : sh.ng = 1) (f : Fin sh.ng → ℝ) :
    ∏ i, GelfondSarnak.e (ccharSign i * f i) = GelfondSarnak.e (f ⟨0, by omega⟩) :=
  costs_act_one hng f

/-- The summand of Type II: two groups, the second conjugated. -/
theorem mixeds_act_two {sh : COstLShape} (hng : sh.ng = 2) (f : Fin sh.ng → ℝ) :
    ∏ i, GelfondSarnak.e (ccharSign i * f i) =
      GelfondSarnak.e (f ⟨0, by omega⟩) * conj (GelfondSarnak.e (f ⟨1, by omega⟩)) :=
  costs_act_two hng f

end GelfondSarnak.LocalLaws
