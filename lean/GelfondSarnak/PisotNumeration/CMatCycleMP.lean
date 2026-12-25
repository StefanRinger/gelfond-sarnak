import GelfondSarnak.PisotNumeration.CMatCycle

/-!
# The class cycling preserves the measure (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "cycling through a class is
piecewise translation of the Haar base by the common physical displacement … The maps preserve
Haar measure and commute at distinct centres … Independently cycle at all centres and average".

`cmat_tau_mp`: `τ_m` preserves every translation-invariant measure: on the piece
`A_p = {good, positions = p}` it is the translation by `d_p = ∑_v disp_v(p_v, m_v)`, which maps
`A_p` onto `A_{p+m}` (`cmat_tau_preimage_piece`); off the good set it is the identity.
`cmat_cycle_avg`: `∫ G = ∫ (good ? n^{−N} ∑_m G(shift x m) : G x)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open MeasureTheory

variable {X : Type*} [AddCommGroup X] {N n : ℕ} {t : Fin N → Fin n → X}
  {pos : Fin N → X → Option (Fin n)}

/-- The positions moved by `m`. -/
def cmatPosAdd (p : Fin N → Option (Fin n)) (m : Fin N → Fin n) : Fin N → Option (Fin n) :=
  fun v => (p v).map (· + m v)

/-- The piece of good points with the positions `p`. -/
def cmatPiece (t : Fin N → Fin n → X) (pos : Fin N → X → Option (Fin n))
    (p : Fin N → Option (Fin n)) : Set X :=
  {x | CMatCycGood t pos x ∧ ∀ v, pos v x = p v}

/-- The displacement of the piece `p` under the move `m`. -/
def cmatPieceDisp (t : Fin N → Fin n → X) (p : Fin N → Option (Fin n)) (m : Fin N → Fin n) : X :=
  ∑ v, cmatDisp (t v) (p v) (m v)

theorem cmat_shift_piece {p : Fin N → Option (Fin n)} {x : X} (hx : x ∈ cmatPiece t pos p)
    (m : Fin N → Fin n) : cmatShift t pos x m = x + cmatPieceDisp t p m := by
  unfold cmatShift cmatPieceDisp
  simp only [hx.2]

theorem cmat_shift_mem_piece {p : Fin N → Option (Fin n)} {x : X}
    (hx : x ∈ cmatPiece t pos p) (m : Fin N → Fin n) :
    cmatShift t pos x m ∈ cmatPiece t pos (cmatPosAdd p m) := by
  refine ⟨cmat_good_shift hx.1 m, fun v => ?_⟩
  rw [hx.1 m v, hx.2 v]; rfl

variable [NeZero n]

theorem cmat_disp_neg (tv : Fin n → X) (o : Option (Fin n)) (k : Fin n) :
    cmatDisp tv (o.map (· + k)) (-k) = -cmatDisp tv o k := by
  cases o with
  | none => simp [cmatDisp]
  | some a => simp [cmatDisp, add_neg_cancel_right]

theorem cmat_posAdd_neg (p : Fin N → Option (Fin n)) (m : Fin N → Fin n) :
    cmatPosAdd (cmatPosAdd p m) (-m) = p := by
  funext v
  simp only [cmatPosAdd, Pi.neg_apply]
  cases p v <;> simp [add_neg_cancel_right]

theorem cmat_tau_preimage_piece [DecidablePred (CMatCycGood t pos)]
    (p : Fin N → Option (Fin n)) (m : Fin N → Fin n) (S : Set X) :
    cmatTau t pos m ⁻¹' S ∩ cmatPiece t pos p =
      (fun x => x + cmatPieceDisp t p m) ⁻¹' (S ∩ cmatPiece t pos (cmatPosAdd p m)) := by
  classical
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hS, hx⟩
    have hτ : cmatTau t pos m x = cmatShift t pos x m := by
      unfold cmatTau; rw [if_pos hx.1]
    rw [hτ, cmat_shift_piece hx] at hS
    refine ⟨hS, ?_⟩
    rw [← cmat_shift_piece hx]
    exact cmat_shift_mem_piece hx m
  · rintro ⟨hS, hy⟩
    set y := x + cmatPieceDisp t p m with hydef
    have hback : cmatShift t pos y (-m) = x := by
      rw [cmat_shift_piece hy (-m)]
      have : cmatPieceDisp t (cmatPosAdd p m) (-m) = -cmatPieceDisp t p m := by
        unfold cmatPieceDisp cmatPosAdd
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Pi.neg_apply, cmat_disp_neg]
      rw [this, hydef, add_neg_cancel_right]
    have hx : x ∈ cmatPiece t pos p := by
      have := cmat_shift_mem_piece hy (-m)
      rwa [hback, cmat_posAdd_neg] at this
    refine ⟨?_, hx⟩
    have hτ : cmatTau t pos m x = cmatShift t pos x m := by
      unfold cmatTau; rw [if_pos hx.1]
    rw [hτ, cmat_shift_piece hx]
    exact hS

theorem cmat_tau_of_not_good [DecidablePred (CMatCycGood t pos)] {x : X}
    (hx : ¬ CMatCycGood t pos x) (m : Fin N → Fin n) : cmatTau t pos m x = x := by
  classical
  unfold cmatTau; rw [if_neg hx]

/-- The positions moved by `m` as a bijection. -/
def cmatPosEquiv (m : Fin N → Fin n) : (Fin N → Option (Fin n)) ≃ (Fin N → Option (Fin n)) where
  toFun p := cmatPosAdd p m
  invFun p := cmatPosAdd p (-m)
  left_inv p := cmat_posAdd_neg p m
  right_inv p := by
    have := cmat_posAdd_neg p (-m)
    rwa [neg_neg] at this

variable [MeasurableSpace X] [MeasurableAdd₂ X]

theorem cmat_piece_measurable (hpos : ∀ v o, MeasurableSet {x | pos v x = o})
    (p : Fin N → Option (Fin n)) : MeasurableSet (cmatPiece t pos p) := by
  have : cmatPiece t pos p = {x | CMatCycGood t pos x} ∩ ⋂ v, {x | pos v x = p v} := by
    ext x; simp [cmatPiece]
  rw [this]
  exact (cmat_good_measurable hpos).inter (MeasurableSet.iInter fun v => hpos v (p v))

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem cmat_good_eq_iUnion :
    {x | CMatCycGood t pos x} = ⋃ p : Fin N → Option (Fin n), cmatPiece t pos p := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cmatPiece]
  exact ⟨fun h => ⟨fun v => pos v x, h, fun v => rfl⟩, fun ⟨_, h, _⟩ => h⟩

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem cmat_pieces_disjoint :
    Pairwise (Function.onFun Disjoint fun p : Fin N → Option (Fin n) => cmatPiece t pos p) := by
  intro p p' hne
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  funext v
  rw [← hx.2 v, ← hx'.2 v]

/-- Paper: c:matrix-cube (the class cycling preserves Haar measure). -/
theorem cmat_tau_mp {μ : Measure X} (hpos : ∀ v o, MeasurableSet {x | pos v x = o})
    (htr : ∀ s : X, MeasurePreserving (· + s) μ μ) (m : Fin N → Fin n) :
    MeasurePreserving (cmatTau t pos m) μ μ := by
  classical
  have hτ := cmat_tau_measurable (t := t) hpos m
  refine ⟨hτ, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hτ hS]
  set Gd := {x | CMatCycGood t pos x}
  have hG : MeasurableSet Gd := cmat_good_measurable hpos
  have hA := cmat_piece_measurable (t := t) hpos
  -- split along the good set
  have h1 : ∀ T : Set X, MeasurableSet T → μ T = ∑ p, μ (T ∩ cmatPiece t pos p) + μ (T \ Gd) := by
    intro T hT
    have hGd : Gd = ⋃ p : Fin N → Option (Fin n), cmatPiece t pos p := cmat_good_eq_iUnion
    rw [← measure_inter_add_diff T hG, hGd, Set.inter_iUnion,
      measure_iUnion (fun p p' hne => (cmat_pieces_disjoint hne).mono Set.inter_subset_right
        Set.inter_subset_right) (fun p => hT.inter (hA p)), tsum_fintype]
  have hpre : MeasurableSet (cmatTau t pos m ⁻¹' S) := hτ hS
  rw [h1 _ hpre, h1 _ hS]
  congr 1
  · rw [Finset.sum_congr rfl fun p _ => by
      rw [cmat_tau_preimage_piece p m S, (htr _).measure_preimage
        (hS.inter (hA _)).nullMeasurableSet]]
    exact (cmatPosEquiv m).sum_comp (fun p => μ (S ∩ cmatPiece t pos p))
  · congr 1
    ext x
    simp only [Set.mem_diff, Set.mem_preimage]
    constructor
    · rintro ⟨h, hx⟩
      rw [cmat_tau_of_not_good hx] at h
      exact ⟨h, hx⟩
    · rintro ⟨h, hx⟩
      rw [cmat_tau_of_not_good hx]
      exact ⟨h, hx⟩

open Classical in
/-- The averaged integrand: `n^{−N} ∑_m G(shift x m)` at good points, `G x` elsewhere. -/
def cmatAvgFun (t : Fin N → Fin n → X) (pos : Fin N → X → Option (Fin n)) (G : X → ℂ) (x : X) :
    ℂ :=
  if CMatCycGood t pos x then ((n : ℂ) ^ N)⁻¹ * ∑ m : Fin N → Fin n, G (cmatShift t pos x m)
  else G x

/-- Paper: c:matrix-cube (averaging over the class cycling):
`∫ G = ∫ (good ? n^{−N} ∑_m G(shift x m) : G x)`. -/
theorem cmat_cycle_avg {μ : Measure X} [IsFiniteMeasure μ] (hn : 0 < n)
    (hpos : ∀ v o, MeasurableSet {x | pos v x = o})
    (htr : ∀ s : X, MeasurePreserving (· + s) μ μ) (G : X → ℂ) (hG : Measurable G)
    (hG1 : ∀ x, ‖G x‖ ≤ 1) :
    ∫ x, G x ∂μ = ∫ x, cmatAvgFun t pos G x ∂μ := by
  classical
  have hint : ∀ m : Fin N → Fin n, Integrable (fun x => G (cmatTau t pos m x)) μ := fun m =>
    ccube_integrable_of_bound (hG.comp (cmat_tau_measurable hpos m)) fun x => hG1 _
  have hcomp : ∀ m : Fin N → Fin n, ∫ x, G (cmatTau t pos m x) ∂μ = ∫ x, G x ∂μ := fun m =>
    ccube_integral_comp_mp (cmat_tau_mp hpos htr m) hG
  have hnN : ((n : ℂ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
  have hcard : (Fintype.card (Fin N → Fin n) : ℂ) = (n : ℂ) ^ N := by
    simp [Fintype.card_fun]
  have e1 : ∫ x, G x ∂μ = ((n : ℂ) ^ N)⁻¹ * ∑ m : Fin N → Fin n, ∫ x, G (cmatTau t pos m x) ∂μ := by
    simp only [hcomp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard]
    field_simp
  rw [e1, ← integral_finsetSum _ fun m _ => hint m, ← integral_const_mul]
  congr 1
  funext x
  unfold cmatAvgFun
  by_cases hx : CMatCycGood t pos x
  · rw [if_pos hx]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold cmatTau; rw [if_pos hx]
  · rw [if_neg hx]
    simp only [cmat_tau_of_not_good hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard]
    field_simp

end GelfondSarnak.PisotNumeration
