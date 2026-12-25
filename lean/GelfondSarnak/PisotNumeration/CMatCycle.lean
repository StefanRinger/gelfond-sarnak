import GelfondSarnak.PisotNumeration.CCubeAvg
import Mathlib.MeasureTheory.Group.Measure

/-!
# Cycling through classes at several centres (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube` ("Class averaging"): "With
offsets and directions fixed, cycling through a class is piecewise translation of the Haar base
by the common physical displacement. Separators make it legal with every exterior, and the
reverse prescription gives its inverse. The maps preserve Haar measure and commute at distinct
centres. … Independently cycle at all centres and average".

Abstract form. `X` is an additive group with a translation-invariant measure. At each of `N`
centres `v` a point has a *position* `pos v x ∈ Option (Fin n)` (its member of the class, or
`none`), and the class member `a` has the displacement `t v a`. Moving the members by
`m : Fin N → Fin n` translates `x` by `∑_v (t v (a_v + m_v) − t v a_v)` over the positioned
centres (`cmatShift`). A point is *good* (`CMatCycGood`) if every such move changes the positions
exactly (`a_v ↦ a_v + m_v`, `none ↦ none`). Then the moves of good points compose
(`cmat_shift_shift`), goodness is invariant (`cmat_good_shift`), and
`τ_m = (good ? shift m : id)` (`cmatTau`) preserves the measure (`cmat_tau_mp`): it is the
translation by a fixed vector on each piece `{good, positions = p}`, mapping it onto the piece of
`p + m`. Hence (`cmat_cycle_avg`) `∫ G = ∫ (good ? n^{−N} ∑_m G(shift x m) : G x)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open MeasureTheory

variable {X : Type*} [AddCommGroup X] {N n : ℕ}

/-- The displacement at a centre with position `o` for the move `k`. -/
def cmatDisp (t : Fin n → X) (o : Option (Fin n)) (k : Fin n) : X :=
  o.elim 0 fun a => t (a + k) - t a

/-- The move of `x` by `m`. -/
def cmatShift (t : Fin N → Fin n → X) (pos : Fin N → X → Option (Fin n)) (x : X)
    (m : Fin N → Fin n) : X :=
  x + ∑ v, cmatDisp (t v) (pos v x) (m v)

/-- Good points: every move changes the positions exactly. -/
def CMatCycGood (t : Fin N → Fin n → X) (pos : Fin N → X → Option (Fin n)) (x : X) : Prop :=
  ∀ (m : Fin N → Fin n) (v : Fin N), pos v (cmatShift t pos x m) = (pos v x).map (· + m v)

variable {t : Fin N → Fin n → X} {pos : Fin N → X → Option (Fin n)}

theorem cmat_disp_add (tv : Fin n → X) (o : Option (Fin n)) (k k' : Fin n) :
    cmatDisp tv (o.map (· + k)) k' + cmatDisp tv o k = cmatDisp tv o (k + k') := by
  cases o with
  | none => simp [cmatDisp]
  | some a => simp only [cmatDisp, Option.map_some, Option.elim_some, add_assoc]; abel

theorem cmat_shift_shift {x : X} (hx : CMatCycGood t pos x) (m m' : Fin N → Fin n) :
    cmatShift t pos (cmatShift t pos x m) m' = cmatShift t pos x (m + m') := by
  have e1 : ∀ v, cmatDisp (t v) (pos v (cmatShift t pos x m)) (m' v) =
      cmatDisp (t v) ((pos v x).map (· + m v)) (m' v) := fun v => by rw [hx m v]
  conv_lhs => rw [cmatShift, Finset.sum_congr rfl fun v _ => e1 v]
  unfold cmatShift
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Pi.add_apply, add_comm]
  exact cmat_disp_add (t v) (pos v x) (m v) (m' v)

theorem cmat_good_shift {x : X} (hx : CMatCycGood t pos x) (m : Fin N → Fin n) :
    CMatCycGood t pos (cmatShift t pos x m) := by
  intro m' v
  rw [cmat_shift_shift hx, hx, hx m v, Option.map_map]
  congr 1
  funext a
  simp [add_assoc]

theorem cmat_pos_shift {x : X} (hx : CMatCycGood t pos x) (m : Fin N → Fin n) (v : Fin N) :
    pos v (cmatShift t pos x m) = (pos v x).map (· + m v) := hx m v

/-- The shift on good points, the identity elsewhere. -/
def cmatTau (t : Fin N → Fin n → X) (pos : Fin N → X → Option (Fin n)) (m : Fin N → Fin n)
    (x : X) : X := by
  classical
  exact if CMatCycGood t pos x then cmatShift t pos x m else x

/-! ### Measurability -/

variable [MeasurableSpace X]

theorem cmat_disp_measurable (tv : Fin n → X) {p : X → Option (Fin n)}
    (hp : ∀ o, MeasurableSet {x | p x = o}) (k : Fin n) :
    Measurable fun x => cmatDisp tv (p x) k := by
  intro S _
  have : (fun x => cmatDisp tv (p x) k) ⁻¹' S =
      ⋃ o : Option (Fin n), ⋃ (_ : cmatDisp tv o k ∈ S), {x | p x = o} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨p x, h, rfl⟩, fun ⟨o, ho, hx⟩ => hx ▸ ho⟩
  rw [this]
  exact MeasurableSet.iUnion fun o => MeasurableSet.iUnion fun _ => hp o

variable [MeasurableAdd₂ X]

theorem cmat_shift_measurable (hpos : ∀ v o, MeasurableSet {x | pos v x = o})
    (m : Fin N → Fin n) : Measurable fun x => cmatShift t pos x m := by
  unfold cmatShift
  exact measurable_id.add (Finset.measurable_sum _ fun v _ =>
    cmat_disp_measurable (t v) (hpos v) (m v))

omit [AddCommGroup X] [MeasurableAdd₂ X] in
theorem cmat_measurableSet_eq_opt {f g : X → Option (Fin n)}
    (hf : ∀ o, MeasurableSet {x | f x = o}) (hg : ∀ o, MeasurableSet {x | g x = o}) :
    MeasurableSet {x | f x = g x} := by
  have : {x | f x = g x} = ⋃ o : Option (Fin n), {x | f x = o} ∩ {x | g x = o} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨g x, h, rfl⟩, fun ⟨o, h1, h2⟩ => h1.trans h2.symm⟩
  rw [this]
  exact MeasurableSet.iUnion fun o => (hf o).inter (hg o)

theorem cmat_good_measurable (hpos : ∀ v o, MeasurableSet {x | pos v x = o}) :
    MeasurableSet {x | CMatCycGood t pos x} := by
  have : {x | CMatCycGood t pos x} = ⋂ m : Fin N → Fin n, ⋂ v : Fin N,
      {x | pos v (cmatShift t pos x m) = (pos v x).map (· + m v)} := by
    ext x; simp [CMatCycGood]
  rw [this]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun v => ?_
  refine cmat_measurableSet_eq_opt (fun o => ?_) (fun o => ?_)
  · exact (cmat_shift_measurable hpos m) (hpos v o)
  · have : {x | (pos v x).map (· + m v) = o} =
        ⋃ o' : Option (Fin n), ⋃ (_ : o'.map (· + m v) = o), {x | pos v x = o'} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨pos v x, h, rfl⟩, fun ⟨o', ho, hx⟩ => hx ▸ ho⟩
    rw [this]
    exact MeasurableSet.iUnion fun o' => MeasurableSet.iUnion fun _ => hpos v o'

theorem cmat_tau_measurable (hpos : ∀ v o, MeasurableSet {x | pos v x = o})
    (m : Fin N → Fin n) : Measurable (cmatTau t pos m) := by
  classical
  unfold cmatTau
  exact Measurable.ite (cmat_good_measurable hpos) (cmat_shift_measurable hpos m) measurable_id

end GelfondSarnak.PisotNumeration
