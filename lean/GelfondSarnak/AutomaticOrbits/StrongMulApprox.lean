import GelfondSarnak.AutomaticOrbits.AperiodicStatements
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Polynomial observables on the orbit closure (Stone–Weierstrass)

Paper: proof of `b:z1-one-a` ("For fixed `X` and interval the sum is continuous on `X_g`, so its
supremum over the closure equals that over the original orbit. The coordinate polynomials with
conjugates form a self-adjoint algebra containing constants and separating points.
Stone–Weierstrass and `|μ|, |λ_L| ≤ 1` give the assertion for all continuous functions.").

* `smObs_lift`, `smObs_add`, `smObs_mul`, `smObs_C`, `smObs_star`, `smObs_X`: the algebra of
  coordinate polynomials with conjugates.
* `sm_isCompact`: the orbit closure of a bounded sequence is compact (Tychonoff).
* `sm_poly_approx`: every function continuous on the orbit closure is a uniform limit there of
  coordinate polynomials with conjugates
  (`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.PisotNumeration
open scoped ComplexConjugate

section Obs

/-- A polynomial in `h` coordinates read as a polynomial in `h' ≥ h` coordinates. -/
def smLift {h h' : ℕ} (hle : h ≤ h') (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ) :
    MvPolynomial (Fin h' ⊕ Fin h') ℂ :=
  MvPolynomial.rename (Sum.map (Fin.castLE hle) (Fin.castLE hle)) obs

theorem smObs_lift {h h' : ℕ} (hle : h ≤ h') (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ)
    (y : ℕ → ℂ) : smObs (smLift hle obs) y = smObs obs y := by
  unfold smObs smLift
  rw [MvPolynomial.eval_rename]
  have hcomp : ((Sum.elim (fun j : Fin h' => y j) fun j : Fin h' => conj (y j)) ∘
      Sum.map (Fin.castLE hle) (Fin.castLE hle)) =
      Sum.elim (fun j : Fin h => y j) fun j : Fin h => conj (y j) := by
    funext v
    cases v <;> rfl
  rw [hcomp]

theorem smObs_add {h : ℕ} (obs obs' : MvPolynomial (Fin h ⊕ Fin h) ℂ) (y : ℕ → ℂ) :
    smObs (obs + obs') y = smObs obs y + smObs obs' y := by
  simp [smObs]

theorem smObs_mul {h : ℕ} (obs obs' : MvPolynomial (Fin h ⊕ Fin h) ℂ) (y : ℕ → ℂ) :
    smObs (obs * obs') y = smObs obs y * smObs obs' y := by
  simp [smObs]

theorem smObs_C (c : ℂ) (y : ℕ → ℂ) :
    smObs (h := 0) (MvPolynomial.C c) y = c := by
  simp [smObs]

theorem smObs_star {h : ℕ} (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ) (y : ℕ → ℂ) :
    smObs (MvPolynomial.rename Sum.swap (MvPolynomial.map (starRingEnd ℂ) obs)) y =
      conj (smObs obs y) := by
  unfold smObs
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_map, MvPolynomial.eval,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  congr 1
  funext v
  cases v <;> simp

theorem smObs_X (j : ℕ) (y : ℕ → ℂ) :
    smObs (h := j + 1) (MvPolynomial.X (Sum.inl (Fin.last j))) y = y j := by
  simp [smObs]

end Obs

/-- The orbit closure of a sequence bounded by `C` lies in the product of closed balls. -/
theorem sm_closure_subset {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖g n‖ ≤ C) :
    cfOrbClosure g ⊆ Set.univ.pi (fun _ : ℕ => Metric.closedBall (0 : ℂ) C) := by
  apply closure_minimal
  · rintro _ ⟨b, rfl⟩ i _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hC _
  · exact isClosed_set_pi fun _ _ => Metric.isClosed_closedBall

/-- The orbit closure of a bounded sequence is compact. -/
theorem sm_isCompact {g : ℕ → ℂ} (hg : Morphic.BoundedSeq g) : IsCompact (cfOrbClosure g) := by
  obtain ⟨C, hC⟩ := hg
  exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) C).of_isClosed_subset
    isClosed_closure (sm_closure_subset hC)

/-- Paper: proof of `b:z1-one-a` (Stone–Weierstrass): a function continuous on the orbit closure
of a bounded sequence is uniformly approximated there by polynomials in finitely many coordinates
and their conjugates. -/
theorem sm_poly_approx {g : ℕ → ℂ} (hg : Morphic.BoundedSeq g) {F : (ℕ → ℂ) → ℂ}
    (hF : ContinuousOn F (cfOrbClosure g)) {η : ℝ} (hη : 0 < η) :
    ∃ (h : ℕ) (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ),
      ∀ x ∈ cfOrbClosure g, ‖F x - smObs obs x‖ ≤ η := by
  set K := cfOrbClosure g with hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp (sm_isCompact hg)
  let F' : C(K, ℂ) := ⟨K.restrict F, hF.restrict⟩
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := {f | ∃ (h : ℕ) (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ),
        ∀ x : K, f x = smObs obs (x : ℕ → ℂ)}
      mul_mem' := by
        rintro a b ⟨h₁, o₁, e₁⟩ ⟨h₂, o₂, e₂⟩
        refine ⟨max h₁ h₂, smLift (le_max_left _ _) o₁ * smLift (le_max_right _ _) o₂,
          fun x => ?_⟩
        rw [ContinuousMap.mul_apply, e₁, e₂, smObs_mul, smObs_lift, smObs_lift]
      add_mem' := by
        rintro a b ⟨h₁, o₁, e₁⟩ ⟨h₂, o₂, e₂⟩
        refine ⟨max h₁ h₂, smLift (le_max_left _ _) o₁ + smLift (le_max_right _ _) o₂,
          fun x => ?_⟩
        rw [ContinuousMap.add_apply, e₁, e₂, smObs_add, smObs_lift, smObs_lift]
      algebraMap_mem' := by
        intro r
        refine ⟨0, MvPolynomial.C r, fun x => ?_⟩
        rw [smObs_C]
        simp
      star_mem' := by
        rintro a ⟨h₁, o₁, e₁⟩
        refine ⟨h₁, MvPolynomial.rename Sum.swap (MvPolynomial.map (starRingEnd ℂ) o₁),
          fun x => ?_⟩
        rw [ContinuousMap.star_apply, e₁, smObs_star]
        rfl }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : ℕ → ℂ) ≠ (y : ℕ → ℂ) := fun h => hxy (Subtype.ext h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    let f : C(K, ℂ) := ⟨fun z => (z : ℕ → ℂ) j, (continuous_apply j).comp continuous_subtype_val⟩
    have hfA : f ∈ A := ⟨j + 1, MvPolynomial.X (Sum.inl (Fin.last j)), fun z => by
      rw [smObs_X]; rfl⟩
    exact ⟨f, ⟨f, hfA, rfl⟩, hj⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : F' ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, htop]
    trivial
  obtain ⟨a, haA, hdist⟩ := Metric.mem_closure_iff.mp hmem η hη
  obtain ⟨h, obs, hobs⟩ := haA
  refine ⟨h, obs, fun x hx => ?_⟩
  have h1 : F x - smObs obs x = (F' - a) ⟨x, hx⟩ := by
    rw [ContinuousMap.sub_apply, hobs]
    rfl
  rw [h1]
  calc ‖(F' - a) ⟨x, hx⟩‖ ≤ ‖F' - a‖ := ContinuousMap.norm_coe_le_norm _ _
    _ = dist F' a := (dist_eq_norm _ _).symm
    _ ≤ η := hdist.le

end GelfondSarnak.AutomaticOrbits
