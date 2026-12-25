import GelfondSarnak.PisotNumeration.CMatKMove
import GelfondSarnak.PisotNumeration.CMatCycle
import GelfondSarnak.PisotNumeration.CCubeLData

/-!
# Class domains at the centres (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "Define the class at a centre by
these finite reference prescriptions … With offsets and directions fixed, cycling through a class
is piecewise translation of the Haar base by the common physical displacement."

A centre carries, for every factor `i`, a family of window conditions `C i k`: alternative windows
`(p, P)` whose pattern `P s` depends on the class state `s`. The domain of the state `s` at the
band top `b` asks that every factor point carries, for every condition, one alternative with the
pattern of `s` in all its codings. The position `cmatKPos` reads the state, the translation
`cmatKT` is `π(physPoint(−D(s)/β^b))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A window condition: alternative windows `(p, P)` with the pattern `P s` of the state `s`, the
displacement of the condition, and the range `[lo, hi)` of its windows (relative places). -/
structure CMatKCnd (St : Type) where
  alts : Finset (ℕ × (St → List ℕ))
  disp : St → ℝ
  lo : ℕ
  hi : ℕ

variable (β) in
/-- Validity of a condition: guarded patterns of one length inside the range, and the shift of
the change `s → s'` is the difference of the displacements. -/
def CMatKCndOK {St : Type} (c : CMatKCnd St) : Prop :=
  ∀ a ∈ c.alts, (∀ s, CCubeGuarded β (a.2 s)) ∧ (∀ s s', (a.2 s').length = (a.2 s).length) ∧
    (∀ s, c.lo ≤ a.1 ∧ a.1 + (a.2 s).length ≤ c.hi) ∧
    ∀ s s', ccubeKDelta β (a.1, a.2 s, a.2 s') = c.disp s' - c.disp s

section Defs

variable {ι St : Type} {κ : ι → Type}

variable (β) in
/-- Validity of the conditions of all factors in a band of length `len` with displacement `D`. -/
def CMatKSpecOK [∀ i, Fintype (κ i)] (len : ℕ) (D : St → ℝ)
    (C : (i : ι) → κ i → CMatKCnd St) : Prop :=
  ∀ i, (∀ k, CMatKCndOK β (C i k) ∧ (C i k).hi ≤ len) ∧
    (∀ k k', k ≠ k' → (C i k).hi ≤ (C i k').lo ∨ (C i k').hi ≤ (C i k).lo) ∧
    ∀ s, ∑ k, (C i k).disp s = D s

/-- The domain of the state `s` at the band top `b`. -/
def CMatKDom (n : ℕ) (pt : ι → CTorV β) (C : (i : ι) → κ i → CMatKCnd St) (b : ℕ)
    (s : St) : Prop :=
  ∀ i k, ∃ a ∈ (C i k).alts, ∀ w ∈ ccubeWords n (pt i), CCubeHas (b + a.1) (a.2 s) w

open Classical in
/-- The position of the centre `v`: the state read at `x`, if any. -/
def cmatKPos [Fintype St] {N : ℕ} (n : ℕ) (pt : CTorV β → ι → CTorV β)
    (C : (i : ι) → κ i → CMatKCnd St) (b : Fin N → ℕ) (v : Fin N) (x : CTorV β) :
    Option (Fin (Fintype.card St)) :=
  if h : ∃ s, CMatKDom n (pt x) C (b v) s then some (Fintype.equivFin St h.choose) else none

open Classical in
/-- The current state of the centre `v` at `x`. -/
def cmatKCur [Inhabited St] {N : ℕ} (n : ℕ) (pt : CTorV β → ι → CTorV β)
    (C : (i : ι) → κ i → CMatKCnd St) (b : Fin N → ℕ) (v : Fin N) (x : CTorV β) : St :=
  if h : ∃ s, CMatKDom n (pt x) C (b v) s then h.choose else default

/-- The translation of the member `k` of the class at the band top `b v`. -/
def cmatKT [Fintype St] {N : ℕ} (D : St → ℝ) (b : Fin N → ℕ) (v : Fin N)
    (k : Fin (Fintype.card St)) : CTorV β :=
  ctorProj (physPoint β (-(D ((Fintype.equivFin St).symm k) / β ^ b v)))

open Classical in
/-- The window of the condition `k` of the factor `i` carried at the centre `v`. -/
def cmatKWit [Inhabited St] {N : ℕ} (n : ℕ) (pt : CTorV β → ι → CTorV β)
    (C : (i : ι) → κ i → CMatKCnd St) (b : Fin N → ℕ) (x : CTorV β) (i : ι) (k : κ i)
    (v : Fin N) : ℕ × (St → List ℕ) :=
  if h : ∃ a ∈ (C i k).alts, ∀ w ∈ ccubeWords n (pt x i),
      CCubeHas (b v + a.1) (a.2 (cmatKCur n pt C b v x)) w then h.choose
  else (0, fun _ => [])

/-- The next state of the centre `v` after the move `m`. -/
def cmatKNext [Inhabited St] [Fintype St] {N : ℕ} (n : ℕ) (pt : CTorV β → ι → CTorV β)
    (C : (i : ι) → κ i → CMatKCnd St) (b : Fin N → ℕ) (x : CTorV β)
    (m : Fin N → Fin (Fintype.card St)) (v : Fin N) : St :=
  (Fintype.equivFin St).symm (Fintype.equivFin St (cmatKCur n pt C b v x) + m v)

variable (β) in
/-- Regularity of the base: every factor point is read below a marker at a depth `m` with
`m + J₀ ≤ W`, with a generic forced remainder and room for all translations. -/
def CMatKReg (J₀ : ℕ) (a : Fin (dimP β) → ℝ) (ε : ℝ) (c₀ : Fin (dimP β) → ℤ) (n W : ℕ)
    (Dsum : ℝ) (pt : ι → CTorV β) : Prop :=
  ∀ i, ∃ (m : ℕ) (yy : Fin (dimP β) → ℝ), m + J₀ ≤ W ∧ W ≤ n ∧
    yy ∈ ctorBox a (ε / 2) ∧ (ctorA β)^[m] (pt i) = ctorProj yy ∧
    (betaMap β)^[n - (m + J₀)] (ccubeKRem β J₀ c₀ yy) ≠ 0 ∧
    ∀ k, β ^ m * Dsum * |eta β k| < ε / 2

end Defs

/-! ### Positions and states -/

section Pos

variable {ι St : Type} {κ : ι → Type} {N n : ℕ}
  {pt : CTorV β → ι → CTorV β} {C : (i : ι) → κ i → CMatKCnd St} {b : Fin N → ℕ}

theorem cmatK_cur_spec [Inhabited St] {v : Fin N} {x : CTorV β} (h : ∃ s, CMatKDom n (pt x) C (b v) s) :
    CMatKDom n (pt x) C (b v) (cmatKCur n pt C b v x) := by
  classical
  unfold cmatKCur
  rw [dite_eq_left h]
  exact h.choose_spec

theorem cmatK_cur_eq [Inhabited St]
    (huniq : ∀ q v s s', CMatKDom n (pt q) C (b v) s → CMatKDom n (pt q) C (b v) s' → s = s')
    {v : Fin N} {x : CTorV β} {s : St} (h : CMatKDom n (pt x) C (b v) s) :
    cmatKCur n pt C b v x = s :=
  huniq x v _ _ (cmatK_cur_spec ⟨s, h⟩) h

theorem cmatK_pos_of_dom [Fintype St]
    (huniq : ∀ q v s s', CMatKDom n (pt q) C (b v) s → CMatKDom n (pt q) C (b v) s' → s = s')
    {v : Fin N} {x : CTorV β} {s : St} (h : CMatKDom n (pt x) C (b v) s) :
    cmatKPos n pt C b v x = some (Fintype.equivFin St s) := by
  classical
  have hex : ∃ s, CMatKDom n (pt x) C (b v) s := ⟨s, h⟩
  unfold cmatKPos
  rw [dite_eq_left hex, huniq x v _ _ hex.choose_spec h]

theorem cmatK_pos_none [Fintype St] {v : Fin N} {x : CTorV β} (h : ∀ s, ¬ CMatKDom n (pt x) C (b v) s) :
    cmatKPos n pt C b v x = none := by
  classical
  unfold cmatKPos
  rw [dite_eq_right (fun ⟨s, hs⟩ => h s hs)]

theorem cmatK_pos_ne_none [Fintype St] {v : Fin N} {x : CTorV β} :
    cmatKPos n pt C b v x ≠ none ↔ ∃ s, CMatKDom n (pt x) C (b v) s := by
  classical
  unfold cmatKPos
  by_cases h : ∃ s, CMatKDom n (pt x) C (b v) s
  · rw [dite_eq_left h]; simp [h]
  · rw [dite_eq_right h]; simp [h]

theorem cmatK_pos_active [Fintype St] [Inhabited St] {v : Fin N} {x : CTorV β} (h : ∃ s, CMatKDom n (pt x) C (b v) s) :
    cmatKPos n pt C b v x = some (Fintype.equivFin St (cmatKCur n pt C b v x)) := by
  classical
  unfold cmatKPos cmatKCur
  rw [dite_eq_left h, dite_eq_left h]

theorem cmatK_wit_spec [Inhabited St] {x : CTorV β} {v : Fin N} (h : ∃ s, CMatKDom n (pt x) C (b v) s)
    (i : ι) (k : κ i) :
    cmatKWit n pt C b x i k v ∈ (C i k).alts ∧ ∀ w ∈ ccubeWords n (pt x i),
      CCubeHas (b v + (cmatKWit n pt C b x i k v).1)
        ((cmatKWit n pt C b x i k v).2 (cmatKCur n pt C b v x)) w := by
  classical
  have hd := cmatK_cur_spec h i k
  unfold cmatKWit
  rw [dite_eq_left hd]
  exact hd.choose_spec

open Classical in
/-- The displacement of a class move. -/
theorem cmatK_disp_eq [Fintype St] [Inhabited St] (D : St → ℝ) {x : CTorV β} (m : Fin N → Fin (Fintype.card St))
    (v : Fin N) :
    cmatDisp (cmatKT (β := β) D b v) (cmatKPos n pt C b v x) (m v) =
      if ∃ s, CMatKDom n (pt x) C (b v) s then
        ctorProj (physPoint β (-((D (cmatKNext n pt C b x m v) -
          D (cmatKCur n pt C b v x)) / β ^ b v)))
      else 0 := by
  classical
  split_ifs with h
  · rw [cmatK_pos_active h]
    simp only [cmatDisp, Option.elim_some, cmatKT, cmatKNext, Equiv.symm_apply_apply]
    rw [← ctorProj_sub]
    congr 1
    funext k
    simp only [physPoint, Pi.sub_apply]
    ring
  · rw [cmatK_pos_none (fun s hs => h ⟨s, hs⟩)]
    rfl

end Pos

end GelfondSarnak.PisotNumeration
