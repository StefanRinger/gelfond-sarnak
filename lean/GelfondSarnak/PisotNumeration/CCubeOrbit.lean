import GelfondSarnak.PisotNumeration.CCubeAvg
import GelfondSarnak.PisotNumeration.CCubeCos
import Mathlib.Data.Fintype.Pi

/-!
# Haar-preserving involutions from forward and changed domains (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "At a center define the forward domain
… Translation of the base by `p(β^kΔ)` maps it bijectively onto the changed domain. The domains
are disjoint … Interchange them and fix the complement. This is a Haar-preserving involution.
Different centers have disjoint windows, so their changes commute and preserve applicability."

Abstract form. `X` is an additive group with a finite translation-invariant measure, `t_v`
(`v < N`) are translations, and `fw v`, `bw v` are disjoint measurable sets (forward and changed
domains). The *orbit* of `x` consists of the points `x + ∑ η_v t_v` with `η_v ∈ {0, 1}` at
forward centers, `η_v ∈ {−1, 0}` at changed centers and `η_v = 0` elsewhere. A point is *good*
when along its orbit the types flip exactly (`typ(x + ∑ η t) = typ x − 2η`) and the phase
identity `G(y + t_v) = G(y) e(a_v)` holds at every forward point `y` of the orbit. Goodness is
orbit-invariant by construction, so the flips `σ_v` (translate by `±t_v` on good forward/changed
points, identity elsewhere) are measure-preserving involutions whose phases are invariant under
the other flips, and `ccube_avg_le` gives
`|∫ G| ≤ ∫ ∏_v |1 + φ_v|/2`, with `|1 + φ_v|/2 = |cos(π a_v)|` at good typed points.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open MeasureTheory

variable {X : Type*} {N : ℕ}

/-- The type of `x` at the center `v`: `1` forward, `−1` changed, `0` neither. -/
def ccubeTyp (fw bw : Fin N → Set X) (x : X) (v : Fin N) : ℤ := by
  classical
  exact if x ∈ fw v then 1 else if x ∈ bw v then -1 else 0

/-- The shifted point `x + ∑_v η_v t_v`. -/
def ccubeShift [AddCommGroup X] (t : Fin N → X) (x : X) (η : Fin N → ℤ) : X := x + ∑ v, η v • t v

/-- The sign vectors `η ∈ {−1, 0, 1}^N`. -/
def ccubeSigns (N : ℕ) : Finset (Fin N → ℤ) := Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)

/-- `η` is an allowed orbit step from `x`. -/
def CCubeAllowed (fw bw : Fin N → Set X) (x : X) (η : Fin N → ℤ) : Prop :=
  ∀ v, η v = 0 ∨ (η v = 1 ∧ x ∈ fw v) ∨ (η v = -1 ∧ x ∈ bw v)

/-- The phase identity at forward points. -/
def CCubePhase [AddCommGroup X] (t : Fin N → X) (fw : Fin N → Set X) (G : X → ℂ) (a : Fin N → ℝ) (y : X) : Prop :=
  ∀ v, y ∈ fw v → G (y + t v) = G y * eR (a v)

/-- Goodness: along the orbit the types flip exactly and the phase identity holds. -/
def CCubeGood [AddCommGroup X] (t : Fin N → X) (fw bw : Fin N → Set X) (G : X → ℂ) (a : Fin N → ℝ) (x : X) :
    Prop :=
  ∀ η ∈ ccubeSigns N, CCubeAllowed fw bw x η →
    (∀ v, ccubeTyp fw bw (ccubeShift t x η) v = ccubeTyp fw bw x v - 2 * η v) ∧
      CCubePhase t fw G a (ccubeShift t x η)

theorem ccube_mem_signs {η : Fin N → ℤ} : η ∈ ccubeSigns N ↔ ∀ v, η v = -1 ∨ η v = 0 ∨ η v = 1 := by
  simp [ccubeSigns, Fintype.mem_piFinset]

section typ

variable {fw bw : Fin N → Set X}

theorem ccube_typ_fw {x : X} {v : Fin N} (h : x ∈ fw v) : ccubeTyp fw bw x v = 1 := by
  simp [ccubeTyp, h]

theorem ccube_typ_bw (hd : ∀ v, Disjoint (fw v) (bw v)) {x : X} {v : Fin N} (h : x ∈ bw v) :
    ccubeTyp fw bw x v = -1 := by
  have : x ∉ fw v := fun h' => Set.disjoint_left.1 (hd v) h' h
  simp [ccubeTyp, h, this]

theorem ccube_typ_eq_one {x : X} {v : Fin N} : ccubeTyp fw bw x v = 1 ↔ x ∈ fw v := by
  unfold ccubeTyp
  by_cases h1 : x ∈ fw v <;> by_cases h2 : x ∈ bw v <;> simp [h1, h2]

theorem ccube_typ_eq_neg_one {x : X} {v : Fin N} :
    ccubeTyp fw bw x v = -1 ↔ x ∉ fw v ∧ x ∈ bw v := by
  unfold ccubeTyp
  by_cases h1 : x ∈ fw v <;> by_cases h2 : x ∈ bw v <;> simp [h1, h2]

theorem ccube_bw_iff (hd : ∀ v, Disjoint (fw v) (bw v)) {x : X} {v : Fin N} :
    x ∈ bw v ↔ ccubeTyp fw bw x v = -1 := by
  rw [ccube_typ_eq_neg_one]
  exact ⟨fun h => ⟨fun h' => Set.disjoint_left.1 (hd v) h' h, h⟩, fun h => h.2⟩

theorem ccube_mem_of_typ (hd : ∀ v, Disjoint (fw v) (bw v)) {x y : X} {v : Fin N}
    (h : ccubeTyp fw bw y v = ccubeTyp fw bw x v) :
    (y ∈ fw v ↔ x ∈ fw v) ∧ (y ∈ bw v ↔ x ∈ bw v) := by
  rw [← ccube_typ_eq_one, h, ccube_typ_eq_one, ccube_bw_iff hd, h, ← ccube_bw_iff hd]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem ccube_allowed_signs {x : X} {η : Fin N → ℤ} (h : CCubeAllowed fw bw x η) :
    η ∈ ccubeSigns N := by
  rw [ccube_mem_signs]
  intro v
  rcases h v with h | h | h
  · simp [h]
  · simp [h.1]
  · simp [h.1]

end typ

section flip

variable [AddCommGroup X] {t : Fin N → X} {fw bw : Fin N → Set X} {G : X → ℂ} {a : Fin N → ℝ}

theorem ccube_shift_zero (x : X) : ccubeShift t x 0 = x := by simp [ccubeShift]

theorem ccube_shift_single (x : X) (v : Fin N) (k : ℤ) :
    ccubeShift t x (Pi.single v k) = x + k • t v := by
  classical
  simp only [ccubeShift]
  congr 1
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [hw]) (by simp)]
  simp

theorem ccube_shift_add (x : X) (η η' : Fin N → ℤ) :
    ccubeShift t (ccubeShift t x η) η' = ccubeShift t x (η + η') := by
  simp only [ccubeShift, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- Flip at a forward center: goodness is preserved, the type at `v` becomes "changed" and the
other types are unchanged. -/
theorem ccube_good_flip_fw (hd : ∀ v, Disjoint (fw v) (bw v)) {x : X} {v : Fin N}
    (hx : CCubeGood t fw bw G a x) (hv : x ∈ fw v) :
    CCubeGood t fw bw G a (x + t v) ∧
      ∀ w, ccubeTyp fw bw (x + t v) w = ccubeTyp fw bw x w - 2 * (Pi.single v 1 : Fin N → ℤ) w := by
  classical
  have hall1 : CCubeAllowed fw bw x (Pi.single v 1) := by
    intro w
    by_cases hw : w = v
    · subst hw; right; left; simp [hv]
    · left; simp [hw]
  have h1 := hx _ (ccube_allowed_signs hall1) hall1
  rw [ccube_shift_single, one_smul] at h1
  refine ⟨fun η' _ hη' => ?_, h1.1⟩
  have htyp : ∀ w, ccubeTyp fw bw (x + t v) w =
      ccubeTyp fw bw x w - 2 * (Pi.single v 1 : Fin N → ℤ) w := h1.1
  have hall : CCubeAllowed fw bw x (Pi.single v 1 + η') := by
    intro w
    have hw' := hη' w
    have ht := htyp w
    by_cases hw : w = v
    · subst hw
      rw [ccube_typ_fw hv] at ht
      simp only [Pi.single_eq_same] at ht
      have hb : ccubeTyp fw bw (x + t w) w = -1 := by rw [ht]; norm_num
      rw [ccube_typ_eq_neg_one] at hb
      simp only [Pi.add_apply, Pi.single_eq_same]
      rcases hw' with h | h | h
      · right; left; exact ⟨by rw [h]; ring, hv⟩
      · exact absurd h.2 hb.1
      · left; rw [h.1]; ring
    · have hs : (Pi.single v 1 : Fin N → ℤ) w = 0 := by simp [hw]
      rw [hs, mul_zero, sub_zero] at ht
      simp only [Pi.add_apply, hs, zero_add]
      rcases hw' with h | h | h
      · left; exact h
      · right; left; exact ⟨h.1, ((ccube_mem_of_typ hd ht).1).1 h.2⟩
      · right; right; exact ⟨h.1, ((ccube_mem_of_typ hd ht).2).1 h.2⟩
  have h2 := hx _ (ccube_allowed_signs hall) hall
  have hsh : ccubeShift t (x + t v) η' = ccubeShift t x (Pi.single v 1 + η') := by
    rw [← ccube_shift_add, ccube_shift_single, one_smul]
  rw [hsh]
  refine ⟨fun w => ?_, h2.2⟩
  rw [h2.1 w, htyp w]
  simp only [Pi.add_apply]
  ring

/-- Flip at a changed center. -/
theorem ccube_good_flip_bw (hd : ∀ v, Disjoint (fw v) (bw v)) {x : X} {v : Fin N}
    (hx : CCubeGood t fw bw G a x) (hv : x ∈ bw v) :
    CCubeGood t fw bw G a (x - t v) ∧
      ∀ w, ccubeTyp fw bw (x - t v) w =
        ccubeTyp fw bw x w - 2 * (Pi.single v (-1) : Fin N → ℤ) w := by
  classical
  have hall1 : CCubeAllowed fw bw x (Pi.single v (-1)) := by
    intro w
    by_cases hw : w = v
    · subst hw; right; right; simp [hv]
    · left; simp [hw]
  have h1 := hx _ (ccube_allowed_signs hall1) hall1
  rw [ccube_shift_single, neg_one_zsmul, ← sub_eq_add_neg] at h1
  refine ⟨fun η' _ hη' => ?_, h1.1⟩
  have htyp : ∀ w, ccubeTyp fw bw (x - t v) w =
      ccubeTyp fw bw x w - 2 * (Pi.single v (-1) : Fin N → ℤ) w := h1.1
  have hall : CCubeAllowed fw bw x (Pi.single v (-1) + η') := by
    intro w
    have hw' := hη' w
    have ht := htyp w
    by_cases hw : w = v
    · subst hw
      rw [ccube_typ_bw hd hv] at ht
      simp only [Pi.single_eq_same] at ht
      have hb : ccubeTyp fw bw (x - t w) w = 1 := by rw [ht]; norm_num
      rw [ccube_typ_eq_one] at hb
      simp only [Pi.add_apply, Pi.single_eq_same]
      rcases hw' with h | h | h
      · right; right; exact ⟨by rw [h]; ring, hv⟩
      · left; rw [h.1]; ring
      · exact absurd hb (Set.disjoint_right.1 (hd w) h.2)
    · have hs : (Pi.single v (-1) : Fin N → ℤ) w = 0 := by simp [hw]
      rw [hs, mul_zero, sub_zero] at ht
      simp only [Pi.add_apply, hs, zero_add]
      rcases hw' with h | h | h
      · left; exact h
      · right; left; exact ⟨h.1, ((ccube_mem_of_typ hd ht).1).1 h.2⟩
      · right; right; exact ⟨h.1, ((ccube_mem_of_typ hd ht).2).1 h.2⟩
  have h2 := hx _ (ccube_allowed_signs hall) hall
  have hsh : ccubeShift t (x - t v) η' = ccubeShift t x (Pi.single v (-1) + η') := by
    rw [← ccube_shift_add, ccube_shift_single, neg_one_zsmul, ← sub_eq_add_neg]
  rw [hsh]
  refine ⟨fun w => ?_, h2.2⟩
  rw [h2.1 w, htyp w]
  simp only [Pi.add_apply]
  ring

end flip

/-! ### The flips -/

open Classical in
/-- The flip at the center `v`: translate good forward points by `t_v`, good changed points by
`−t_v`, and fix everything else. -/
def ccubeFlip [AddCommGroup X] (t : Fin N → X) (fw bw : Fin N → Set X) (G : X → ℂ) (a : Fin N → ℝ) (v : Fin N)
    (x : X) : X :=
  if CCubeGood t fw bw G a x ∧ x ∈ fw v then x + t v
  else if CCubeGood t fw bw G a x ∧ x ∈ bw v then x - t v else x

open Classical in
/-- The phase of the flip at `v`. -/
def ccubeFlipPhase [AddCommGroup X] (t : Fin N → X) (fw bw : Fin N → Set X) (G : X → ℂ) (a : Fin N → ℝ)
    (v : Fin N) (x : X) : ℂ :=
  if CCubeGood t fw bw G a x ∧ x ∈ fw v then eR (a v)
  else if CCubeGood t fw bw G a x ∧ x ∈ bw v then eR (-a v) else 1

section measure

variable [AddCommGroup X] [MeasurableSpace X] {μ : Measure X} {t : Fin N → X} {fw bw : Fin N → Set X} {G : X → ℂ} {a : Fin N → ℝ}

omit [AddCommGroup X] in
theorem ccube_typ_measurable (hfw : ∀ v, MeasurableSet (fw v)) (hbw : ∀ v, MeasurableSet (bw v))
    (v : Fin N) : Measurable fun x => ccubeTyp fw bw x v := by
  classical
  unfold ccubeTyp
  exact Measurable.ite (hfw v) measurable_const (Measurable.ite (hbw v) measurable_const
    measurable_const)

theorem ccube_good_measurable [MeasurableAdd X] [MeasurableSingletonClass ℤ]
    (hfw : ∀ v, MeasurableSet (fw v)) (hbw : ∀ v, MeasurableSet (bw v))
    (hG : Measurable G) : MeasurableSet {x | CCubeGood t fw bw G a x} := by
  classical
  have hsh : ∀ η : Fin N → ℤ, Measurable fun x => ccubeShift t x η := fun η =>
    measurable_add_const _
  have hset : {x | CCubeGood t fw bw G a x} = ⋂ η ∈ ccubeSigns N,
      ({x | ¬ CCubeAllowed fw bw x η} ∪ ({x | ∀ v, ccubeTyp fw bw (ccubeShift t x η) v =
        ccubeTyp fw bw x v - 2 * η v} ∩ {x | CCubePhase t fw G a (ccubeShift t x η)})) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff, CCubeGood]
    constructor
    · intro h η hη
      by_cases ha : CCubeAllowed fw bw x η
      · exact Or.inr (h η hη ha)
      · exact Or.inl ha
    · intro h η hη ha
      exact (h η hη).resolve_left (not_not.2 ha)
  rw [hset]
  · refine MeasurableSet.biInter (Finset.countable_toSet _) fun η _ => ?_
    refine MeasurableSet.union ?_ (MeasurableSet.inter ?_ ?_)
    · have : {x | CCubeAllowed fw bw x η} = ⋂ v, ({x : X | η v = 0} ∪
          ({x | η v = 1} ∩ fw v) ∪ ({x | η v = -1} ∩ bw v)) := by
        ext x; simp [CCubeAllowed, Set.mem_iInter, or_assoc]
      have hm : MeasurableSet {x | CCubeAllowed fw bw x η} := by
        rw [this]
        refine MeasurableSet.iInter fun v => ?_
        refine ((MeasurableSet.const _).union ((MeasurableSet.const _).inter (hfw v))).union
          ((MeasurableSet.const _).inter (hbw v))
      exact hm.compl
    · have : {x | ∀ v, ccubeTyp fw bw (ccubeShift t x η) v = ccubeTyp fw bw x v - 2 * η v} =
          ⋂ v, {x | ccubeTyp fw bw (ccubeShift t x η) v = ccubeTyp fw bw x v - 2 * η v} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun v => measurableSet_eq_fun
        ((ccube_typ_measurable hfw hbw v).comp (hsh η))
        ((ccube_typ_measurable hfw hbw v).sub_const _)
    · have : {x | CCubePhase t fw G a (ccubeShift t x η)} = ⋂ v,
          ({x | ccubeShift t x η ∉ fw v} ∪
            {x | G (ccubeShift t x η + t v) = G (ccubeShift t x η) * eR (a v)}) := by
        ext x
        simp only [CCubePhase, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
        constructor
        · intro h v; by_cases hv : ccubeShift t x η ∈ fw v
          · exact Or.inr (h v hv)
          · exact Or.inl hv
        · intro h v hv; exact (h v).resolve_left (not_not.2 hv)
      rw [this]
      refine MeasurableSet.iInter fun v => ((hfw v).preimage (hsh η)).compl.union ?_
      exact measurableSet_eq_fun (hG.comp ((measurable_add_const _).comp (hsh η)))
        ((hG.comp (hsh η)).mul_const _)

variable (hd : ∀ v, Disjoint (fw v) (bw v))
include hd

omit [MeasurableSpace X] in
theorem ccube_flip_flip (v : Fin N) (x : X) :
    ccubeFlip t fw bw G a v (ccubeFlip t fw bw G a v x) = x := by
  classical
  unfold ccubeFlip
  by_cases h1 : CCubeGood t fw bw G a x ∧ x ∈ fw v
  · obtain ⟨hg, ht⟩ := ccube_good_flip_fw hd h1.1 h1.2
    have hb : x + t v ∈ bw v := by
      have := ht v
      rw [ccube_typ_fw h1.2, Pi.single_eq_same] at this
      exact ((ccube_typ_eq_neg_one).1 (by rw [this]; norm_num)).2
    have hnf : x + t v ∉ fw v := fun h => Set.disjoint_left.1 (hd v) h hb
    simp [h1, hg, hb, hnf]
  · by_cases h2 : CCubeGood t fw bw G a x ∧ x ∈ bw v
    · obtain ⟨hg, ht⟩ := ccube_good_flip_bw hd h2.1 h2.2
      have hf : x - t v ∈ fw v := by
        have := ht v
        rw [ccube_typ_bw hd h2.2, Pi.single_eq_same] at this
        exact (ccube_typ_eq_one).1 (by rw [this]; norm_num)
      have hnf : x ∉ fw v := fun h => Set.disjoint_left.1 (hd v) h h2.2
      simp [h2, hg, hf, hnf]
    · simp [h1, h2]

theorem ccube_flip_measurePreserving [MeasurableAdd X] (hfw : ∀ v, MeasurableSet (fw v))
    (hbw : ∀ v, MeasurableSet (bw v)) (hG : Measurable G)
    (htr : ∀ s : X, MeasurePreserving (· + s) μ μ) (v : Fin N) :
    MeasurePreserving (ccubeFlip t fw bw G a v) μ μ := by
  classical
  set g := {x | CCubeGood t fw bw G a x}
  have hg : MeasurableSet g := ccube_good_measurable hfw hbw hG
  set A := g ∩ fw v
  set B := g ∩ bw v
  have hA : MeasurableSet A := hg.inter (hfw v)
  have hB : MeasurableSet B := hg.inter (hbw v)
  have hAB : Disjoint A B :=
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hd v) hx.2 hx'.2
  have hmeas : Measurable (ccubeFlip t fw bw G a v) := by
    have : ccubeFlip t fw bw G a v = A.piecewise (· + t v) (B.piecewise (· - t v) id) := by
      ext x
      simp only [ccubeFlip, Set.piecewise, A, B, g, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rfl
    rw [this]
    exact (measurable_add_const _).piecewise hA ((show Measurable fun x => x - t v by simpa [sub_eq_add_neg] using measurable_add_const (-t v)).piecewise hB
      measurable_id)
  refine ⟨hmeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS]
  have hsplit : ∀ T : Set X, MeasurableSet T → μ T = μ (T ∩ A) + μ (T ∩ B) + μ (T \ (A ∪ B)) := by
    intro T hT
    rw [← measure_union (Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 hAB hx.2 hx'.2)
      (hT.inter hB), ← Set.inter_union_distrib_left, ← measure_union
        (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2) (hT.diff (hA.union hB)),
      Set.inter_union_sdiff]
  have hpre : MeasurableSet (ccubeFlip t fw bw G a v ⁻¹' S) := hmeas hS
  rw [hsplit _ hpre, hsplit S hS]
  -- the image of `A` is `B` and conversely
  have hAimg : ∀ x ∈ A, x + t v ∈ B := by
    intro x hx
    obtain ⟨hg', ht⟩ := ccube_good_flip_fw hd hx.1 hx.2
    have := ht v
    rw [ccube_typ_fw hx.2, Pi.single_eq_same] at this
    exact ⟨hg', ((ccube_typ_eq_neg_one).1 (by rw [this]; norm_num)).2⟩
  have hBimg : ∀ x ∈ B, x - t v ∈ A := by
    intro x hx
    obtain ⟨hg', ht⟩ := ccube_good_flip_bw hd hx.1 hx.2
    have := ht v
    rw [ccube_typ_bw hd hx.2, Pi.single_eq_same] at this
    exact ⟨hg', (ccube_typ_eq_one).1 (by rw [this]; norm_num)⟩
  have hfA : ∀ x ∈ A, ccubeFlip t fw bw G a v x = x + t v := fun x hx => by
    have h : CCubeGood t fw bw G a x ∧ x ∈ fw v := hx
    simp only [ccubeFlip, h, and_self, ↓reduceIte]
  have hfB : ∀ x ∈ B, ccubeFlip t fw bw G a v x = x - t v := fun x hx => by
    simp only [ccubeFlip]
    have h : CCubeGood t fw bw G a x ∧ x ∈ bw v := hx
    have h' : ¬ (CCubeGood t fw bw G a x ∧ x ∈ fw v) := fun h' => Set.disjoint_left.1 hAB h' hx
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
  have hfR : ∀ x, x ∉ A → x ∉ B → ccubeFlip t fw bw G a v x = x := fun x h1 h2 => by
    have h1' : ¬ (CCubeGood t fw bw G a x ∧ x ∈ fw v) := h1
    have h2' : ¬ (CCubeGood t fw bw G a x ∧ x ∈ bw v) := h2
    unfold ccubeFlip
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false h2')]
  have e1 : ccubeFlip t fw bw G a v ⁻¹' S ∩ A = (fun x => x + t v) ⁻¹' (S ∩ B) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      simp only [Set.mem_preimage] at h1 ⊢
      rw [hfA x h2] at h1
      exact ⟨h1, hAimg x h2⟩
    · rintro ⟨h1, h2⟩
      have hxA : x ∈ A := by
        have := hBimg _ h2
        simpa using this
      refine ⟨?_, hxA⟩
      simp only [Set.mem_preimage]
      rw [hfA x hxA]; exact h1
  have e2 : ccubeFlip t fw bw G a v ⁻¹' S ∩ B = (fun x => x + -t v) ⁻¹' (S ∩ A) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      simp only [Set.mem_preimage] at h1 ⊢
      rw [hfB x h2] at h1
      rw [← sub_eq_add_neg]
      exact ⟨h1, hBimg x h2⟩
    · rintro ⟨h1, h2⟩
      simp only [← sub_eq_add_neg] at h1 h2
      have hxB : x ∈ B := by
        have := hAimg _ h2
        simpa using this
      refine ⟨?_, hxB⟩
      simp only [Set.mem_preimage]
      rw [hfB x hxB]; exact h1
  have e3 : ccubeFlip t fw bw G a v ⁻¹' S \ (A ∪ B) = S \ (A ∪ B) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_union, not_or]
    constructor
    · rintro ⟨h1, h2, h3⟩; rw [hfR x h2 h3] at h1; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; rw [hfR x h2 h3]; exact ⟨h1, h2, h3⟩
  rw [e1, e2, e3, (htr (t v)).measure_preimage (hS.inter hB).nullMeasurableSet,
    (htr (-t v)).measure_preimage (hS.inter hA).nullMeasurableSet]
  ring

omit [MeasurableSpace X] in
theorem ccube_flip_phase_comm (v w : Fin N) (hvw : v ≠ w) (x : X) :
    ccubeFlipPhase t fw bw G a v (ccubeFlip t fw bw G a w x) = ccubeFlipPhase t fw bw G a v x := by
  classical
  by_cases h1 : CCubeGood t fw bw G a x ∧ x ∈ fw w
  · obtain ⟨hg, ht⟩ := ccube_good_flip_fw hd h1.1 h1.2
    have hfl : ccubeFlip t fw bw G a w x = x + t w := by simp [ccubeFlip, h1]
    rw [hfl]
    have htv := ht v
    have hs : (Pi.single w 1 : Fin N → ℤ) v = 0 := by simp [hvw]
    rw [hs, mul_zero, sub_zero] at htv
    have hfwv : x + t w ∈ fw v ↔ x ∈ fw v := by rw [← ccube_typ_eq_one, htv, ccube_typ_eq_one]
    have hbwv : x + t w ∈ bw v ↔ x ∈ bw v := by
      constructor
      · intro h
        by_cases h' : x + t w ∈ fw v
        · exact absurd h (Set.disjoint_left.1 (hd v) h')
        · have := (ccube_typ_eq_neg_one (fw := fw) (bw := bw)).2 ⟨h', h⟩
          rw [htv] at this; exact ((ccube_typ_eq_neg_one).1 this).2
      · intro h
        by_cases h' : x ∈ fw v
        · exact absurd h (Set.disjoint_left.1 (hd v) h')
        · have := (ccube_typ_eq_neg_one (fw := fw) (bw := bw)).2 ⟨h', h⟩
          rw [← htv] at this; exact ((ccube_typ_eq_neg_one).1 this).2
    simp only [ccubeFlipPhase, hfwv, hbwv, hg, h1.1, true_and]
  · by_cases h2 : CCubeGood t fw bw G a x ∧ x ∈ bw w
    · obtain ⟨hg, ht⟩ := ccube_good_flip_bw hd h2.1 h2.2
      have hnf : x ∉ fw w := fun h => Set.disjoint_left.1 (hd w) h h2.2
      have hfl : ccubeFlip t fw bw G a w x = x - t w := by simp [ccubeFlip, h2, hnf]
      rw [hfl]
      have htv := ht v
      have hs : (Pi.single w (-1) : Fin N → ℤ) v = 0 := by simp [hvw]
      rw [hs, mul_zero, sub_zero] at htv
      have hfwv : x - t w ∈ fw v ↔ x ∈ fw v := by rw [← ccube_typ_eq_one, htv, ccube_typ_eq_one]
      have hbwv : x - t w ∈ bw v ↔ x ∈ bw v := by
        constructor
        · intro h
          by_cases h' : x - t w ∈ fw v
          · exact absurd h (Set.disjoint_left.1 (hd v) h')
          · have := (ccube_typ_eq_neg_one (fw := fw) (bw := bw)).2 ⟨h', h⟩
            rw [htv] at this; exact ((ccube_typ_eq_neg_one).1 this).2
        · intro h
          by_cases h' : x ∈ fw v
          · exact absurd h (Set.disjoint_left.1 (hd v) h')
          · have := (ccube_typ_eq_neg_one (fw := fw) (bw := bw)).2 ⟨h', h⟩
            rw [← htv] at this; exact ((ccube_typ_eq_neg_one).1 this).2
      simp only [ccubeFlipPhase, hfwv, hbwv, hg, h2.1, true_and]
    · have hfl : ccubeFlip t fw bw G a w x = x := by simp [ccubeFlip, h1, h2]
      rw [hfl]

omit [MeasurableSpace X] in
theorem ccube_flip_phase_eq (v : Fin N) (x : X) :
    G (ccubeFlip t fw bw G a v x) = G x * ccubeFlipPhase t fw bw G a v x := by
  classical
  have h0 : CCubeAllowed fw bw x 0 := fun w => Or.inl rfl
  by_cases h1 : CCubeGood t fw bw G a x ∧ x ∈ fw v
  · simp only [ccubeFlip, ccubeFlipPhase, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have := (h1.1 0 (ccube_allowed_signs h0) h0).2
    rw [ccube_shift_zero] at this
    exact this v h1.2
  · by_cases h2 : CCubeGood t fw bw G a x ∧ x ∈ bw v
    · simp only [ccubeFlip, ccubeFlipPhase, ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
      obtain ⟨hg, ht⟩ := ccube_good_flip_bw hd h2.1 h2.2
      have hf : x - t v ∈ fw v := by
        have := ht v
        rw [ccube_typ_bw hd h2.2, Pi.single_eq_same] at this
        exact (ccube_typ_eq_one).1 (by rw [this]; norm_num)
      have h0' : CCubeAllowed fw bw (x - t v) 0 := fun w => Or.inl rfl
      have := (hg 0 (ccube_allowed_signs h0') h0').2
      rw [ccube_shift_zero] at this
      have h3 := this v hf
      rw [sub_add_cancel] at h3
      have hn : eR (a v) * eR (-a v) = 1 := by
        unfold eR; rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
      rw [h3, mul_assoc, hn, mul_one]
    · simp [ccubeFlip, ccubeFlipPhase, h1, h2]

/-- Paper: c:cube (the involutions and the averaging). For a bounded measurable `G` with the
forward/changed structure above, `|∫ G| ≤ ∫ ∏_v |1 + φ_v|/2`, where `φ_v = e(±a_v)` at good
forward/changed points and `1` elsewhere. -/
theorem ccube_orbit_avg [MeasurableAdd X] [IsFiniteMeasure μ] (hfw : ∀ v, MeasurableSet (fw v))
    (hbw : ∀ v, MeasurableSet (bw v)) (hG : Measurable G) (hG1 : ∀ x, ‖G x‖ ≤ 1)
    (htr : ∀ s : X, MeasurePreserving (· + s) μ μ) :
    ‖∫ x, G x ∂μ‖ ≤ ∫ x, ∏ v, ‖1 + ccubeFlipPhase t fw bw G a v x‖ / 2 ∂μ := by
  classical
  have hg : MeasurableSet {x | CCubeGood t fw bw G a x} := ccube_good_measurable hfw hbw hG
  refine ccube_avg_le G hG hG1 (ccubeFlip t fw bw G a)
    (ccube_flip_measurePreserving hd hfw hbw hG htr) (ccubeFlipPhase t fw bw G a) (fun v => ?_)
    (fun v x => ?_) (fun v => Filter.Eventually.of_forall fun x => ccube_flip_phase_eq hd v x)
    (fun v w hvw => Filter.Eventually.of_forall fun x => ccube_flip_phase_comm hd v w hvw x)
  · unfold ccubeFlipPhase
    exact Measurable.ite (hg.inter (hfw v)) measurable_const
      (Measurable.ite (hg.inter (hbw v)) measurable_const measurable_const)
  · unfold ccubeFlipPhase
    split_ifs <;> simp [ccube_norm_eR]

end measure

end GelfondSarnak.PisotNumeration
