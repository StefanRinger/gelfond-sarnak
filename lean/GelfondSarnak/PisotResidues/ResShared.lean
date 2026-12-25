import GelfondSarnak.PisotResidues.ResGenFormula
import GelfondSarnak.PisotResidues.RankResonant
import GelfondSarnak.PisotNumeration.CTermRayHyper
import GelfondSarnak.PisotNumeration.COstRResid
import GelfondSarnak.PisotNumeration.CTermRayTori
import GelfondSarnak.PisotNumeration.CTermMarkerFailure

/-!
# The shared parts of the resonance laws

Paper, proof of Proposition `c:pisot-resonance` (and of `c:rank-resonance`,
`c:quadratic-resonance`), the parts that do not depend on the reading:

* `rs_rep_unique`: for given `M` the representation `(a + Uα)/M` of Lemma `c:ray-tori` is unique;
* `rs_rowA_identity`: `s!(P(n + j) − P(j)) = ∑_l a_{jl} n^l` for `a_{jl} = resRowA P j l`;
* `rs_rayTori`: Lemma `c:ray-tori` (`cTermRayTori_holds`) gives `C_{β,c}`, the representations at
  every level with entries `O(β^{2R})`, and the common-torus identity `RgPointRep`;
* `rs_failure`: Lemma `c:marker-failure` (`cTermMarkerFailure_holds`), with just the first
  marker test, gives `ResFailure` for every reading whose success set is "a marker in the band".
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata GelfondSarnak.Targets
  Finset Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:ray-tori, "For given `M` the data `a, U` are unique". -/
theorem rs_rep_unique {c : ℝ} {D₀ Cβc R : ℕ} (hM : 0 < resM β D₀ Cβc R)
    {a a' : Fin (dimP β) → ℤ} {U U' : Fin (dimP β) → Fin (dimP β - 1) → ℤ}
    (h : ResRep β c D₀ Cβc R a U) (h' : ResRep β c D₀ Cβc R a' U') : a = a' ∧ U = U' := by
  have hU := cterm_rep_unique hM _ a a' U U' h h'
  subst hU
  refine ⟨funext fun k => ?_, rfl⟩
  have e := (h k).symm.trans (h' k)
  have hM' : ((resM β D₀ Cβc R : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [div_left_inj' hM'] at e
  exact_mod_cast add_right_cancel e

/-- The coefficients `a_{jl}` of `s!(P(n + j) − P(j)) = ∑_l a_{jl} n^l`. -/
theorem rs_rowA_identity (P : Polynomial ℚ) (hP : IntegerValued P) (j n : ℕ) :
    ((P.natDegree.factorial : ℕ) : ℚ) * (P.eval ((n + j : ℕ) : ℚ) - P.eval (j : ℚ)) =
      ∑ l : Fin P.natDegree, ((resRowA P j l : ℤ) : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1) := by
  set Q := P.comp (X + C (j : ℚ)) with hQ
  have hQdeg : Q.natDegree = P.natDegree := by
    rw [hQ, natDegree_comp, natDegree_X_add_C, mul_one]
  have hev : ∀ x : ℚ, Q.eval x = P.eval (x + j) := fun x => by simp [hQ, eval_comp]
  have h0 : Q.coeff 0 = P.eval (j : ℚ) := by rw [coeff_zero_eq_eval_zero, hev, zero_add]
  have hsum : Q.eval (n : ℚ) = ∑ i ∈ Finset.range (P.natDegree + 1), Q.coeff i * (n : ℚ) ^ i := by
    rw [eval_eq_sum_range, hQdeg]
  rw [show ((n + j : ℕ) : ℚ) = (n : ℚ) + j by push_cast; ring, ← hev, hsum,
    Finset.sum_range_succ', h0, pow_zero, mul_one, add_sub_cancel_right, Finset.sum_range,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold resRowA
  rw [COst.costr_rowCoeff_q P hP j ((l : ℕ) + 1)]
  ring

/-- Paper: c:ray-tori for a reading: `C_{β,c}`, the representations at every level, their
size `O(β^{2R})`, and the common-torus identity. -/
theorem rs_rayTori (hP : IsPisot β) (hβZ : ∀ m : ℤ, β ≠ m) (Rd : ResReading β)
    (hcF : ∃ x : Fld β, (x : ℝ) = Rd.c) (hc : 0 < Rd.c) (hD₀ : 0 < Rd.D₀) :
    ∃ (Cβc : ℕ) (Csize : ℝ), 0 < Cβc ∧ (∀ R : ℕ, ∃ a U, ResRep β Rd.c Rd.D₀ Cβc R a U) ∧
      (∀ (R : ℕ) a U, ResRep β Rd.c Rd.D₀ Cβc R a U →
        ∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R)) ∧
      RgPointRep Rd Cβc := by
  obtain ⟨Cβc, Csize, hC, h123, -⟩ := cTermRayTori_holds β hP hβZ Rd.c hcF hc
  have hM : ∀ R, 0 < resM β Rd.D₀ Cβc R := fun R => by
    have hN : 1 ≤ cTermNβ β := cfprmNβ_pos hP
    exact Nat.mul_pos (Nat.mul_pos hC hD₀) (pow_pos hN _)
  refine ⟨Cβc, Csize, hC, fun R => ?_, fun R a U hrep => ?_, ?_⟩
  · obtain ⟨a, U, hrep, -⟩ := h123 Rd.D₀ R hD₀
    exact ⟨a, U, hrep⟩
  · obtain ⟨a', U', hrep', -, hU', -⟩ := h123 Rd.D₀ R hD₀
    obtain ⟨-, rfl⟩ := rs_rep_unique (hM R) hrep hrep'
    exact hU'
  · intro P hPint hP1 w a U hrep b j u n hn
    obtain ⟨a', U', hrep', -, -, hpoly, -⟩ := h123 Rd.D₀ (cTermR β P.natDegree w) hD₀
    obtain ⟨rfl, rfl⟩ := rs_rep_unique (hM _) hrep hrep'
    obtain ⟨A, hA, hpt⟩ := hpoly P hPint j
    have hAeq : A = resRowA P j := cterm_coeffs_unique A (resRowA P j) fun n => by
      rw [← hA n, rs_rowA_identity P hPint j n]
    subst hAeq
    obtain ⟨zv, hzv⟩ := hpt (b j) u n hn
    exact ⟨zv, funext fun k => by rw [hzv k]; rfl⟩

open Classical in
/-- Paper: proof of c:pisot-resonance: "The proof of Lemma c:marker-failure, with just the
first marker test, bounds integer failures by `O(XH^{−c₄})` [...] and also for fixed sufficiently
large `w`". -/
theorem rs_failure (hW : WeakFiniteness) (hP : IsPisot β) (hβZ : ∀ m : ℤ, β ≠ m)
    (Rd : ResReading β) (hcF : ∃ x : Fld β, (x : ℝ) = Rd.c) (hc : 0 < Rd.c) (hD₀ : 0 < Rd.D₀)
    (B : CTermBox β) (hB : 0 < B.ε)
    (hsucc : ∀ s w x, Rd.succ s w x ↔ (resMarkers β B Rd.D₀ s w x).Nonempty) :
    ResFailure Rd := by
  intro P hPint hP1 hlead
  let M₀ : Automaton (⌊β⌋₊ + 1) Unit := ⟨(), fun _ _ => ()⟩
  have Fr : PisotFrame (lowFirst M₀) β :=
    Classical.choice (pisotFrameExists_holds β hP (fun n h => hβZ n h.symm) Unit M₀)
  obtain ⟨c₀, _c₁, C, hc₀, _hc₁, w₀, hpart⟩ := cTermMarkerFailure_holds hW β hP hβZ Rd.c hcF hc P
    hPint hP1 hlead Unit M₀ Fr B hB Rd.D₀ hD₀
  refine ⟨c₀, C, hc₀, max w₀ (2 * B.J₀ + 1), fun w hw => ?_⟩
  have hw₀ : w₀ ≤ w := (le_max_left _ _).trans hw
  have hwJ : 2 * B.J₀ + 1 ≤ w := (le_max_right _ _).trans hw
  have hRw : cTermR β P.natDegree w = cTermA3 β P.natDegree * w + w := by
    show (cTermA3 β P.natDegree + 1) * w = _; ring
  have hJ : B.J₀ + cTermA3 β P.natDegree * w + w / 5 ≤ cTermR β P.natDegree w := by
    rw [hRw]; omega
  have hsub : ∀ X : ℝ, ∀ b : ℕ, ((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ Rd.succ P.natDegree w
      (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))) ⊆
      ((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
        ¬ cTermLowSuccess β B (cTermRho Fr) Rd.c Rd.D₀ P.natDegree w
          ((intEval P n + b : ℤ) : ℝ)) := by
    intro X b n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun hlow => hn.2 ?_⟩
    rw [hsucc]
    exact rk_markers_of_lower B Rd.D₀ P.natDegree w _ hJ hlow.1
  refine ⟨fun X hX hH b => ?_, fun η hη => ?_⟩
  · refine le_trans ?_ ((hpart w hw₀).1 X hX hH b)
    exact_mod_cast Finset.card_le_card (hsub X b)
  · obtain ⟨X₀, hX₀⟩ := (hpart w hw₀).2.1 η hη
    refine ⟨X₀, fun X hX b => le_trans ?_ (hX₀ X hX b)⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (hsub X b)
      fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg

end GelfondSarnak.PisotResidues
