import GelfondSarnak.PisotNumeration.CXStmtAddr

/-!
# Address system × automaton

Paper, Appendix `pisot.tex`, Theorem `c:finite-state-orbit`, case 3, and Section `c:frames`:
"A low-first machine stores the transformation `L` of that state set and updates
`L ← L ∘ δ_j`." An automaton read in either direction on the addresses becomes a label of the
end vertex of a product address system, so that Theorem `c:trace-address` (whose labels sit on
the end vertex and the terminal choice) applies.

* `cxadrUpd δ dir e T`: one step of the transformation presentation (`δ_e ∘ T` high first,
  `T ∘ δ_e` low first); `cxadrTrans δ dir T l`: the transformation after the path `l`;
  `cxadrTrans_id`: from the identity it is the reading `cxstmtRead`.
* `cxadrProd A δ s₀ dir out`: vertices `(y, T)` and edges `(e, T)` with `T : S → S`, the same
  costs and terminal choices, start `(start, id)`, and label `out (T s₀) y b`.
* `cxadrLift T l`: the lift of a path of `A` (`cxadrLift_isPath`, `cxadrLift_map`), and the
  projection of a product path (`cxadrProd_isPath_proj`), with equal values
  (`cxadrProd_pathValue`).
* `cxadrProd_exists_address`, `cxadrProd_label_of_address`: the product system inherits the
  existence of addresses, and its labels are the automaton outputs.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {L : Type} (A : AddressSystem L) {S : Type}

/-- One step of the transformation presentation of the automaton on the addresses. -/
def cxadrUpd (δ : A.E → S → S) : CReadDir → A.E → (S → S) → (S → S)
  | .highFirst, e, T => δ e ∘ T
  | .lowFirst, e, T => T ∘ δ e

/-- The transformation after a path (high first), from `T`. -/
def cxadrTrans (δ : A.E → S → S) (dir : CReadDir) (T : S → S) (l : List A.E) : S → S :=
  l.foldl (fun T e => cxadrUpd A δ dir e T) T

theorem cxadrTrans_high (δ : A.E → S → S) (T : S → S) (l : List A.E) (s : S) :
    cxadrTrans A δ .highFirst T l s = l.foldl (fun s e => δ e s) (T s) := by
  induction l generalizing T with
  | nil => rfl
  | cons e l ih => exact ih (δ e ∘ T)

theorem cxadrTrans_low (δ : A.E → S → S) (T : S → S) (l : List A.E) (s : S) :
    cxadrTrans A δ .lowFirst T l s = T (l.foldr δ s) := by
  induction l generalizing T with
  | nil => rfl
  | cons e l ih => exact ih (T ∘ δ e)

/-- From the identity, the transformation after a path, evaluated at `s₀`, is the reading of
the path in the direction `dir`. -/
theorem cxadrTrans_id (δ : A.E → S → S) (s₀ : S) (dir : CReadDir) (l : List A.E) :
    cxadrTrans A δ dir id l s₀ = cxstmtRead δ s₀ dir l := by
  cases dir with
  | highFirst => exact cxadrTrans_high A δ id l s₀
  | lowFirst => exact cxadrTrans_low A δ id l s₀

variable [Fintype S] [DecidableEq S]

/-- Paper: c:finite-state-orbit, case 3, with c:frames: the product of the address system
with the transformation presentation of an automaton on the addresses. Vertices `(y, T)`, edges
`(e, T)` from `(src e, T)` to `(tgt e, upd e T)`, the costs and terminal choices of `A`, and the
label `out (T s₀) y b`. -/
def cxadrProd (δ : A.E → S → S) (s₀ : S) (dir : CReadDir) (out : S → A.V → ℤ → ℂ) :
    AddressSystem ℂ where
  V := A.V × (S → S)
  E := A.E × (S → S)
  src p := (A.src p.1, p.2)
  tgt p := (A.tgt p.1, cxadrUpd A δ dir p.1 p.2)
  start := (A.start, id)
  cost p i := A.cost p.1 i
  term y := A.term y.1
  label y b := out (y.2 s₀) y.1 b

variable (δ : A.E → S → S) (s₀ : S) (dir : CReadDir) (out : S → A.V → ℤ → ℂ)

/-- The lift of a path of `A`, starting with the transformation `T`. -/
def cxadrLift : (S → S) → List A.E → List (A.E × (S → S))
  | _, [] => []
  | T, e :: l => (e, T) :: cxadrLift (cxadrUpd A δ dir e T) l

omit [Fintype S] [DecidableEq S] in
theorem cxadrLift_map (T : S → S) (l : List A.E) :
    (cxadrLift A δ dir T l).map Prod.fst = l := by
  induction l generalizing T with
  | nil => rfl
  | cons e l ih => simp [cxadrLift, ih]

/-- The value of a product path is the value of its projection. -/
theorem cxadrProd_pathValue (l : List (A.E × (S → S))) :
    (cxadrProd A δ s₀ dir out).pathValue l = A.pathValue (l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change A.cost p.1 l.length + (cxadrProd A δ s₀ dir out).pathValue l =
      A.cost p.1 (l.map Prod.fst).length + A.pathValue (l.map Prod.fst)
    rw [ih, List.length_map]

/-- A path of `A` lifts to a path of the product system. -/
theorem cxadrLift_isPath (T : S → S) {x y : A.V} {l : List A.E} (h : A.IsPathFrom x l y) :
    (cxadrProd A δ s₀ dir out).IsPathFrom (x, T) (cxadrLift A δ dir T l)
      (y, cxadrTrans A δ dir T l) := by
  induction l generalizing x T with
  | nil =>
    change (x, T) = (y, T)
    have : x = y := h
    rw [this]
  | cons e l ih =>
    obtain ⟨hsrc, hl⟩ := h
    refine ⟨?_, ih (cxadrUpd A δ dir e T) hl⟩
    change (A.src e, T) = (x, T)
    rw [hsrc]

/-- A path of the product system projects to a path of `A`, and its end vertex carries the
transformation of the projected path. -/
theorem cxadrProd_isPath_proj (T : S → S) {x : A.V} {y : A.V × (S → S)}
    {l : List (A.E × (S → S))} (h : (cxadrProd A δ s₀ dir out).IsPathFrom (x, T) l y) :
    A.IsPathFrom x (l.map Prod.fst) y.1 ∧ y.2 = cxadrTrans A δ dir T (l.map Prod.fst) := by
  induction l generalizing x T with
  | nil =>
    have h' : (x, T) = y := h
    subst h'
    exact ⟨rfl, rfl⟩
  | cons p l ih =>
    obtain ⟨hsrc, hl⟩ := h
    have hsrc' : (A.src p.1, p.2) = (x, T) := hsrc
    simp only [Prod.mk.injEq] at hsrc'
    obtain ⟨h1, h2⟩ := hsrc'
    obtain ⟨ih1, ih2⟩ := ih (cxadrUpd A δ dir p.1 p.2) hl
    refine ⟨⟨h1, ih1⟩, ?_⟩
    rw [ih2, h2]
    rfl

/-- Every address of `A` lifts to an address of the product system with the label of the
automaton output. -/
theorem cxadrProd_exists_address {v : ℤ} {l : List A.E} {y : A.V} {b : ℤ}
    (h : A.IsAddress v l y b) :
    (cxadrProd A δ s₀ dir out).IsAddress v (cxadrLift A δ dir id l)
      (y, cxadrTrans A δ dir id l) b := by
  obtain ⟨hp, hb, hv⟩ := h
  refine ⟨cxadrLift_isPath A δ s₀ dir out id hp, hb, ?_⟩
  rw [cxadrProd_pathValue, cxadrLift_map]
  exact hv

/-- An address of the product system projects to an address of `A`, and its label is the
automaton output on the projected address. -/
theorem cxadrProd_label_of_address {v : ℤ} {l : List (A.E × (S → S))} {y : A.V × (S → S)}
    {b : ℤ} (h : (cxadrProd A δ s₀ dir out).IsAddress v l y b) :
    A.IsAddress v (l.map Prod.fst) y.1 b ∧
      (cxadrProd A δ s₀ dir out).label y b =
        out (cxstmtRead δ s₀ dir (l.map Prod.fst)) y.1 b := by
  obtain ⟨hp, hb, hv⟩ := h
  obtain ⟨hp', hy⟩ := cxadrProd_isPath_proj A δ s₀ dir out id hp
  refine ⟨⟨hp', hb, ?_⟩, ?_⟩
  · rw [hv, cxadrProd_pathValue]
  · change out (y.2 s₀) y.1 b = _
    rw [hy, cxadrTrans_id]

end GelfondSarnak.PisotNumeration
