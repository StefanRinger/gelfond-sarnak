import GelfondSarnak.PisotNumeration.CXFscWords

/-!
# The guessing machine of `c:full-shift-coding` and its determinization

Paper, proof of Lemma `c:full-shift-coding`: "Guess the finite deficits and output entry
states. Require a nonzero prescribed top, zeros above, and the prescribed bottom cycle. For
positive entry depth, the predecessor `(e_{−j(v+j)} + C(v+j))/β` must be nonperiodic; a finite
table imposes this. At depth zero require only that `r_0` is the specified periodic state, with
no condition above the radix. [...] To impose `y = v + j`, descend from above the top with carry
zero and update `z ← βz + e_i(v) − e_i(y) + j·1_{i=0}` [...] keep them and a failure state. The
sign change identifies index zero. [...] Guess that output, apply its prescribed finite-state
test, and determinize the projected state set. Insert the bounded padding through finite
initial and terminal transitions."

The guessing machine reads the (padded) word of `v` high first and guesses the digits of
`y = v + j` letter by letter. A state `CXFscQ` holds

* `z`: the carry `z_l = Σ_{i ≥ l} (e_i(v) − e_i(y)) β^{i−l} + j β^{−l} 1_{l ≤ 0}` in the finite
  set `cxfscZSet β B` (the update `z ← βz + d − f`, and `z ← z + j` at the radix);
* `κ`: the guessed cell of the current remainder of `y` (exact backward legality);
* `a`: the state of the reading of `y` (ignoring leading zeros);
* `rad`: whether the radix has been passed (the sign of the index);
* `ent`: after the guessed first periodic entry of `y`, the entry state `C(y)` and the current
  periodic remainder of `y` (from then on the digits of `y` are forced).

`cxfscRel` is the transition relation, `cxfscStep` and `cxfscRunSet` the determinized (subset)
machine, `cxfscFinal` the terminal transitions: the continuation of `v` below its entry (fixed
by `C(v)`), the bottom test `z = r_b(y) − r_b(v)`, and the output of an accepting state.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ}

/-- A state of the guessing machine. -/
structure CXFscQ (β : ℝ) (B : ℝ) (S : Type) where
  /-- The carry -/
  z : ↥(cxfscZSet β B)
  /-- The guessed cell of the current remainder of `y` -/
  κ : CXFscPt β → Bool
  /-- The state of the reading of `y` -/
  a : Option S
  /-- The radix has been passed -/
  rad : Bool
  /-- The entry state of `y` and its current periodic remainder, once entered -/
  ent : Option (↥(cxfscESet β) × ↥(cxfscESet β))

theorem cxfsc_Q_finite [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hd : 2 ≤ dimP β) (B : ℝ)
    (S : Type) [Finite S] : Finite (CXFscQ β B S) := by
  have : Finite ↥(cxfscZSet β B) := (cxfsc_ZSet_finite B).to_subtype
  have : Finite (CXFscPt β) := (cxfsc_PSet_finite hP hd).to_subtype
  have : Finite ↥(cxfscESet β) := (cxfsc_ESet_finite hP hd).to_subtype
  refine Finite.of_injective (fun q : CXFscQ β B S => (q.z, q.κ, q.a, q.rad, q.ent)) ?_
  rintro ⟨z, κ, a, r, e⟩ ⟨z', κ', a', r', e'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Paper: c:full-shift-coding. The transition relation of the guessing machine for the shift
`j` and the reading `(δ, s₀)` of `y = v + j`. -/
def cxfscRel (B : ℝ) {S : Type} (j : ℕ) (δ : CXFscLetter β → S → S) (s₀ : S) :
    CXFscLetter β → CXFscQ β B S → CXFscQ β B S → Prop
  | some d, q, q' =>
    (q.ent = none ∧ ∃ f : Fin (⌊β⌋₊ + 1),
      ((q'.z : Fld β) = gen β * q.z + ((d : ℕ) : Fld β) - ((f : ℕ) : Fld β)) ∧
      q'.a = cxfscSkip δ s₀ (some f) q.a ∧ q'.rad = q.rad ∧
      ((q'.ent = none ∧ cxfscPhi (f : ℕ) q'.κ = q.κ ∧ cxfscLegal (f : ℕ) q'.κ) ∨
       (q.rad = true ∧ ∃ s : ↥(cxfscESet β), q'.ent = some (s, s) ∧
          cxfscPhi (f : ℕ) (cxfscCell β s) = q.κ ∧ cxfscLegal (f : ℕ) (cxfscCell β s) ∧
          ¬ CXFscPer β (((f : ℕ) + (s : ℝ)) / β)))) ∨
    (∃ s ρ : ↥(cxfscESet β), q.ent = some (s, ρ) ∧
      ((q'.z : Fld β) = gen β * q.z + ((d : ℕ) : Fld β) - ((⌊β * (ρ : ℝ)⌋₊ : ℕ) : Fld β)) ∧
      q'.a = q.a ∧ q'.rad = q.rad ∧
      ∃ ρ' : ↥(cxfscESet β), (ρ' : ℝ) = betaMap β ρ ∧ q'.ent = some (s, ρ'))
  | none, q, q' =>
    q.ent = none ∧ q.rad = false ∧ ((q'.z : Fld β) = q.z + (j : Fld β)) ∧
      q'.a = cxfscSkip δ s₀ none q.a ∧ q'.rad = true ∧ q'.κ = q.κ ∧
      (q'.ent = none ∨ ∃ s : ↥(cxfscESet β), q'.ent = some (s, s) ∧ cxfscCell β s = q.κ)

/-! ### Determinization -/

section Subset

variable {α Q : Type}

/-- One step of the determinized machine: the image of a set of states. -/
def cxfscStep (R : α → Q → Q → Prop) (e : α) (P : Set Q) : Set Q := {q' | ∃ q ∈ P, R e q q'}

/-- The determinized machine run high first. -/
def cxfscRunSet (R : α → Q → Q → Prop) (w : List α) (P : Set Q) : Set Q :=
  cxfscRead (cxfscStep R) P .highFirst w

theorem cxfsc_runSet_append (R : α → Q → Q → Prop) (w₁ w₂ : List α) (P : Set Q) :
    cxfscRunSet R (w₁ ++ w₂) P = cxfscRunSet R w₂ (cxfscRunSet R w₁ P) := by
  simp [cxfscRunSet, cxfscRead, List.foldl_append]

theorem cxfsc_runSet_cons (R : α → Q → Q → Prop) (e : α) (w : List α) (P : Set Q) :
    cxfscRunSet R (e :: w) P = cxfscRunSet R w (cxfscStep R e P) := rfl

theorem cxfsc_runSet_nil (R : α → Q → Q → Prop) (P : Set Q) : cxfscRunSet R [] P = P := rfl

/-- Invariants of all runs (soundness). -/
theorem cxfsc_runSet_inv (R : α → Q → Q → Prop) (a : ℕ → α) (I : ℕ → Q → Prop) (n : ℕ)
    (P : Set Q) (h0 : ∀ q ∈ P, I 0 q)
    (hs : ∀ k < n, ∀ q q', I k q → R (a k) q q' → I (k + 1) q') :
    ∀ q ∈ cxfscRunSet R ((List.range n).map a) P, I n q := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro q hq
    rw [List.range_succ, List.map_append, cxfsc_runSet_append] at hq
    obtain ⟨q₀, hq₀, hR⟩ := hq
    exact hs n (by omega) q₀ q (ih (fun k hk => hs k (by omega)) q₀ hq₀) hR

/-- A run exists along any chain of transitions (completeness). -/
theorem cxfsc_runSet_comp (R : α → Q → Q → Prop) (a : ℕ → α) (I : ℕ → Q → Prop) (n : ℕ)
    (P : Set Q) (h0 : ∃ q ∈ P, I 0 q)
    (hs : ∀ k < n, ∀ q, I k q → ∃ q', R (a k) q q' ∧ I (k + 1) q') :
    ∃ q ∈ cxfscRunSet R ((List.range n).map a) P, I n q := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨q₀, hq₀, hI⟩ := ih (fun k hk => hs k (by omega))
    obtain ⟨q', hR, hI'⟩ := hs n (by omega) q₀ hI
    refine ⟨q', ?_, hI'⟩
    rw [List.range_succ, List.map_append, cxfsc_runSet_append]
    exact ⟨q₀, hq₀, hR⟩

theorem cxfsc_finite_set [Finite Q] : Finite (Set Q) := inferInstance

end Subset

/-! ### Initial and terminal transitions -/

section Terminal

variable {B : ℝ} {S : Type}

/-- The initial states: carry zero, nothing read, before the radix, not entered, any cell. -/
def cxfscInit (β B : ℝ) (S : Type) : Set (CXFscQ β B S) :=
  {q | (q.z : Fld β) = 0 ∧ q.a = none ∧ q.rad = false ∧ q.ent = none}

/-- The letters of the continuation of `v` below its entry: the periodic digits of `C(v)`. -/
def cxfscCont (β : ℝ) (D' : ℕ) (c : ℝ) : List (CXFscLetter β) :=
  cxfscLett β ((List.range D').map fun k => ⌊β * (betaMap β)^[k] c⌋₊)

/-- The bottom test: entered, and the carry is `r_b(y) − r_b(v)` with `r_b(v) = T^{D'}(C(v))`. -/
def cxfscAccept (D' : ℕ) (c : ℝ) (q : CXFscQ β B S) : Prop :=
  ∃ s ρ : ↥(cxfscESet β), q.ent = some (s, ρ) ∧
    (((q.z : Fld β) : ℝ)) = (ρ : ℝ) - (betaMap β)^[D'] c

/-- The output of a state: the reading of `y` and its entry state. -/
def cxfscOut (s₀ : S) (q : CXFscQ β B S) : S × ℝ :=
  ((q.a).getD s₀, match q.ent with
    | some (s, _) => (s : ℝ)
    | none => 0)

open Classical in
/-- Paper: c:full-shift-coding. The terminal transitions of the determinized machine: read the
continuation of `v` below its entry state `c = C(v)`, and output an accepting state. -/
def cxfscFinal (j D' : ℕ) (δ : CXFscLetter β → S → S) (s₀ : S) (P : Set (CXFscQ β B S))
    (c : ℝ) : S × ℝ :=
  if h : ∃ q ∈ cxfscRunSet (cxfscRel B j δ s₀) (cxfscCont β D' c) P, cxfscAccept D' c q then
    cxfscOut s₀ h.choose
  else (s₀, 0)

theorem cxfsc_final_eq (j D' : ℕ) (δ : CXFscLetter β → S → S) (s₀ : S)
    (P : Set (CXFscQ β B S)) (c : ℝ) (T : S × ℝ)
    (hex : ∃ q ∈ cxfscRunSet (cxfscRel B j δ s₀) (cxfscCont β D' c) P, cxfscAccept D' c q)
    (hall : ∀ q ∈ cxfscRunSet (cxfscRel B j δ s₀) (cxfscCont β D' c) P, cxfscAccept D' c q →
      cxfscOut s₀ q = T) :
    cxfscFinal j D' δ s₀ P c = T := by
  unfold cxfscFinal
  simp only [hex, dite_true]
  exact hall _ hex.choose_spec.1 hex.choose_spec.2

/-- The padded input of the guessing machine for `v`: `D` high zeros, the complete word and the
continuation of length `D'` below the entry, as two-sided digits. -/
theorem cxfsc_input_eq (hβ : 1 < β) (D D' : ℕ) (v : ℕ) :
    List.replicate D (some 0) ++ cxfscWord β v ++
        cxfscCont β D' (ccharEntryState β (v : ℝ)) =
      cxfscLett β (cxfscDigs β (v : ℝ) ((topPlace β (v : ℝ) + D : ℕ) : ℤ)
          (topPlace β (v : ℝ) + D)) ++
        none :: cxfscLett β (cxfscDigs β (v : ℝ) 0 (ccharEntryIndex β (v : ℝ) + D')) := by
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  rw [cxfsc_word_eq_digs hβ, cxfsc_digs_pad hβ hx, cxfsc_digs_add, cxfsc_lett_append,
    cxfsc_lett_append, show (0 : ℤ) - (ccharEntryIndex β (v : ℝ) : ℕ) =
      -((ccharEntryIndex β (v : ℝ) : ℕ) : ℤ) by ring, cxfsc_digs_cont hβ hx]
  have hrep : cxfscLett β (List.replicate D 0) = List.replicate D (some 0) := by
    unfold cxfscLett
    rw [List.map_replicate]
    congr 2
  rw [hrep]
  unfold cxfscCont ccharEntryState
  simp only [List.append_assoc, List.cons_append]

theorem cxfsc_lett_digs (x : ℝ) (hi : ℤ) (n : ℕ) :
    cxfscLett β (cxfscDigs β x hi n) =
      (List.range n).map fun k : ℕ => some (digitLetter ⌊β⌋₊ (cqDig β x (hi - 1 - (k : ℤ)))) := by
  unfold cxfscLett cxfscDigs
  rw [List.map_map]
  rfl

end Terminal

end GelfondSarnak.PisotNumeration
