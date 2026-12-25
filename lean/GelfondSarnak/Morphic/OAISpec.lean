import GelfondSarnak.Morphic.OAIResidue

/-!
# Path specifications and the deleted set `Y`: OAI Definition 13.1 and Lemma 13.2

OAI, Section 13.1. A *specification* is a path with distinct integer offsets
`z₀ = 0, z₁, …, z_m`, `1 ≤ m ≤ L = ⌊B^{1−ρ}⌋`, steps `z_i − z_{i−1} = ε_i h e_i` with `e_i ∈ D`,
an extra prime `p ∈ S` dividing none of the `e_i`, and an index `i₀` with `p ∣ z_m − z_{i₀−1}`.
It *qualifies* at `x` when `p ∣ x` and `e_i ∣ x + z_{i−1}` for all `i`. It is *primitive* if its
cylinder is nonempty and no shorter nonempty contiguous subpath, in either orientation, can be
made into a specification with an extra prime from the prime support `Π` that qualifies at its
own initial vertex for `x` in that cylinder. Then
`Y = {x ∈ ℤ : no primitive specification qualifies at x}`.

Lean conventions: paths are indexed from `0`, so the paper's `e_i, ε_i` (`1 ≤ i ≤ m`) are
`lab (i−1), sgn (i−1)`, the offset `z_j` is `pathOff h sgn lab j`, and the paper's `i₀ − 1` is
the field `i0 ∈ {0, …, m−1}`. The data are functions on `ℕ`; only their values below `m` are
used. A contiguous subpath is given by `a < b ≤ m` (vertices `z_a, …, z_b`) and an orientation;
`PathSpec.sub` translates it to start at zero.

* `PathSpec.qual_dvd_sub`: "All these tests are constant as `x` ranges over a nonempty original
  cylinder, since they use only its fixed prime coordinates";
* `PathSpec.sub_edge_qual`: "Full edge divisibility survives reversal";
* `exists_primitive_qual`: Lemma 13.2 (descent to a primitive path);
* `oaiY_periodic`: "The set `Y` is periodic modulo `∏_{p∈S} p`".
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs
open scoped BigOperators

/-- (10.1) `ρ = 1/20`. -/
def oaiRho : ℝ := 1 / 20

/-- (13.1) `L = ⌊B^{1−ρ}⌋`, the maximal specification length. -/
def oaiSpecLen (B : ℝ) : ℕ := ⌊B ^ (1 - oaiRho)⌋₊

/-! ### Offsets of ℕ-indexed paths -/

/-- Offsets of an ℕ-indexed path, `z_j = ∑_{i<j} ε_i h e_i`. -/
def pathOff (h : ℕ) (ε : ℕ → Bool) (e : ℕ → ℕ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, oaiSgn (ε i) * (h : ℤ) * (e i : ℤ)

section PathOff

variable (h : ℕ) (ε : ℕ → Bool) (e : ℕ → ℕ)

@[simp] theorem pathOff_zero : pathOff h ε e 0 = 0 := by simp [pathOff]

theorem pathOff_succ (j : ℕ) :
    pathOff h ε e (j + 1) = pathOff h ε e j + oaiSgn (ε j) * (h : ℤ) * (e j : ℤ) := by
  simp [pathOff, Finset.sum_range_succ]

theorem pathOff_congr {ε' : ℕ → Bool} {e' : ℕ → ℕ} (j : ℕ) (hε : ∀ i < j, ε i = ε' i)
    (he : ∀ i < j, e i = e' i) : pathOff h ε e j = pathOff h ε' e' j := by
  unfold pathOff
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [hε i hi', he i hi']

theorem oaiSgn_not (b : Bool) : oaiSgn (!b) = -oaiSgn b := by cases b <;> simp [oaiSgn]

theorem oaiSgn_mul_self (b : Bool) : oaiSgn b * oaiSgn b = 1 := by cases b <;> simp [oaiSgn]

/-- The step from `z_j` to `z_{j+1}` is a multiple of `e_j`. -/
theorem lab_dvd_pathOff_step (j : ℕ) :
    (e j : ℤ) ∣ pathOff h ε e (j + 1) - pathOff h ε e j := by
  rw [pathOff_succ]
  exact ⟨oaiSgn (ε j) * h, by ring⟩

/-- Offsets of a forward subpath starting at `z_a`. -/
theorem pathOff_shift (a j : ℕ) :
    pathOff h (fun i => ε (a + i)) (fun i => e (a + i)) j =
      pathOff h ε e (a + j) - pathOff h ε e a := by
  unfold pathOff
  rw [Finset.sum_range_add]
  ring

/-- Offsets of a reversed subpath starting at `z_b`. -/
theorem pathOff_rev (b j : ℕ) (hj : j ≤ b) :
    pathOff h (fun i => !ε (b - 1 - i)) (fun i => e (b - 1 - i)) j =
      pathOff h ε e (b - j) - pathOff h ε e b := by
  have hsplit : pathOff h ε e b = pathOff h ε e (b - j) +
      ∑ i ∈ Finset.range j, oaiSgn (ε (b - j + i)) * (h : ℤ) * (e (b - j + i) : ℤ) := by
    unfold pathOff
    rw [← Finset.sum_range_add, Nat.sub_add_cancel hj]
  have hrefl : ∑ i ∈ Finset.range j, oaiSgn (ε (b - j + i)) * (h : ℤ) * (e (b - j + i) : ℤ) =
      ∑ i ∈ Finset.range j, oaiSgn (ε (b - 1 - i)) * (h : ℤ) * (e (b - 1 - i) : ℤ) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have : b - j + (j - 1 - i) = b - 1 - i := by omega
    rw [this]
  rw [hsplit, hrefl]
  unfold pathOff
  simp only [oaiSgn_not]
  rw [show ∀ A S : ℤ, A - (A + S) = -S from fun A S => by ring, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end PathOff

/-! ### Specifications -/

/-- Data of a path specification (Definition 13.1), indexed from `0`: length `m`, signs and edge
labels (values below `m` are used), extra prime `p`, and suffix index `i0` (the paper's `i₀ − 1`).
-/
structure PathSpec where
  /-- The length `m` -/
  m : ℕ
  /-- The signs `ε_{i+1}` -/
  sgn : ℕ → Bool
  /-- The edge labels `e_{i+1}` -/
  lab : ℕ → ℕ
  /-- The extra prime -/
  p : ℕ
  /-- The suffix start (the paper's `i₀ − 1`) -/
  i0 : ℕ

namespace PathSpec

variable (h : ℕ)

/-- The offsets `z_j`. -/
def off (σ : PathSpec) (j : ℕ) : ℤ := pathOff h σ.sgn σ.lab j

/-- Definition 13.1: `1 ≤ m ≤ L`, labels in `D`, distinct offsets `z_0, …, z_m`, extra prime
`p ∈ S` dividing no label, `i₀ ∈ {1, …, m}` and `p ∣ z_m − z_{i₀−1}`. -/
def Valid (B : ℝ) (L : ℕ) (D : Finset ℕ) (σ : PathSpec) : Prop :=
  1 ≤ σ.m ∧ σ.m ≤ L ∧ (∀ i < σ.m, σ.lab i ∈ D) ∧
    (∀ j ≤ σ.m, ∀ k ≤ σ.m, σ.off h j = σ.off h k → j = k) ∧
    σ.p ∈ bandSet B ∧ (∀ i < σ.m, ¬ σ.p ∣ σ.lab i) ∧ σ.i0 < σ.m ∧
    (σ.p : ℤ) ∣ σ.off h σ.m - σ.off h σ.i0

/-- Qualification at `x`: `p ∣ x` and `e_i ∣ x + z_{i−1}` for `1 ≤ i ≤ m`. -/
def Qual (σ : PathSpec) (x : ℤ) : Prop :=
  (σ.p : ℤ) ∣ x ∧ ∀ i < σ.m, (σ.lab i : ℤ) ∣ x + σ.off h i

/-- The prime support `Π`: the extra prime and the prime factors of all edge labels. -/
def supp (σ : PathSpec) : Finset ℕ :=
  insert σ.p ((Finset.range σ.m).biUnion fun i => (σ.lab i).primeFactors)

/-- The contiguous subpath `z_a, …, z_b` (`rev = false`) or `z_b, …, z_a` (`rev = true`),
translated to start at zero, with extra prime `p'` and suffix index `i0'`. -/
def sub (σ : PathSpec) (a b : ℕ) (rev : Bool) (p' i0' : ℕ) : PathSpec :=
  if rev then ⟨b - a, fun i => !σ.sgn (b - 1 - i), fun i => σ.lab (b - 1 - i), p', i0'⟩
  else ⟨b - a, fun i => σ.sgn (a + i), fun i => σ.lab (a + i), p', i0'⟩

/-- The index of the initial vertex of a subpath. -/
def subStart (a b : ℕ) (rev : Bool) : ℕ := if rev then b else a

/-- Definition 13.1: the cylinder is nonempty, and no shorter nonempty contiguous subpath, in
either orientation, can be made into a specification with an extra prime from `Π` that
qualifies at its own initial vertex for `x` in that cylinder. -/
def Primitive (B : ℝ) (L : ℕ) (D : Finset ℕ) (σ : PathSpec) : Prop :=
  (∃ x, σ.Qual h x) ∧ ∀ x, σ.Qual h x → ∀ (a b : ℕ) (rev : Bool) (p' i0' : ℕ), a < b →
    b ≤ σ.m → b - a < σ.m → p' ∈ σ.supp → (σ.sub a b rev p' i0').Valid h B L D →
    ¬ (σ.sub a b rev p' i0').Qual h (x + σ.off h (subStart a b rev))

@[simp] theorem off_zero (σ : PathSpec) : σ.off h 0 = 0 := pathOff_zero h _ _

@[simp] theorem sub_m (σ : PathSpec) (a b : ℕ) (rev : Bool) (p' i0' : ℕ) :
    (σ.sub a b rev p' i0').m = b - a := by
  unfold sub; cases rev <;> rfl

@[simp] theorem sub_p (σ : PathSpec) (a b : ℕ) (rev : Bool) (p' i0' : ℕ) :
    (σ.sub a b rev p' i0').p = p' := by
  unfold sub; cases rev <;> rfl

/-- The labels of a subpath. -/
theorem sub_lab (σ : PathSpec) (a b : ℕ) (rev : Bool) (p' i0' : ℕ) (i : ℕ) :
    (σ.sub a b rev p' i0').lab i = σ.lab (if rev then b - 1 - i else a + i) := by
  unfold sub; cases rev <;> rfl

/-- The offsets of a subpath, measured from the original origin. -/
theorem off_sub (σ : PathSpec) (a b : ℕ) (rev : Bool) (p' i0' : ℕ) (j : ℕ) (hj : j ≤ b) :
    σ.off h (subStart a b rev) + (σ.sub a b rev p' i0').off h j =
      σ.off h (if rev then b - j else a + j) := by
  unfold sub subStart off
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pathOff_shift]; ring
  · simp only [↓reduceIte]
    rw [pathOff_rev h σ.sgn σ.lab b j hj]; ring

/-- Two points of a cylinder have the same residue at every prime of the support. -/
theorem qual_dvd_sub (σ : PathSpec) {x x' : ℤ} (hx : σ.Qual h x) (hx' : σ.Qual h x')
    {q : ℕ} (hq : q ∈ σ.supp) : (q : ℤ) ∣ x - x' := by
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact dvd_sub hx.1 hx'.1
  · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq
    have hi' := Finset.mem_range.1 hi
    have hqd : (q : ℤ) ∣ (σ.lab i : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hqi)
    have h1 := hqd.trans (hx.2 i hi')
    have h2 := hqd.trans (hx'.2 i hi')
    have := dvd_sub h1 h2
    rwa [show x + σ.off h i - (x' + σ.off h i) = x - x' by ring] at this

/-- Edge qualification of a subpath at its initial vertex follows from qualification of the
whole path ("Full edge divisibility survives reversal"). -/
theorem sub_edge_qual (σ : PathSpec) {x : ℤ} (hx : σ.Qual h x) {a b : ℕ} (hab : a < b)
    (hb : b ≤ σ.m) (rev : Bool) (p' i0' : ℕ) :
    ∀ i < (σ.sub a b rev p' i0').m, ((σ.sub a b rev p' i0').lab i : ℤ) ∣
      x + σ.off h (subStart a b rev) + (σ.sub a b rev p' i0').off h i := by
  intro i hi
  rw [sub_m] at hi
  rw [add_assoc, off_sub h σ a b rev p' i0' i (by omega), sub_lab]
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hx.2 (a + i) (by omega)
  · simp only [↓reduceIte]
    have hk : b - 1 - i < σ.m := by omega
    have h1 := hx.2 (b - 1 - i) hk
    have h2 := lab_dvd_pathOff_step h σ.sgn σ.lab (b - 1 - i)
    have hbi : b - 1 - i + 1 = b - i := by omega
    rw [hbi] at h2
    have := dvd_add h1 h2
    unfold off at this ⊢
    rwa [show x + pathOff h σ.sgn σ.lab (b - 1 - i) +
        (pathOff h σ.sgn σ.lab (b - i) - pathOff h σ.sgn σ.lab (b - 1 - i)) =
        x + pathOff h σ.sgn σ.lab (b - i) by ring] at this

/-- The support of a subpath with an extra prime from `Π` lies in `Π`. -/
theorem sub_supp_subset (σ : PathSpec) {a b : ℕ} (hab : a < b) (hb : b ≤ σ.m) (rev : Bool)
    {p' : ℕ} (hp' : p' ∈ σ.supp) (i0' : ℕ) : (σ.sub a b rev p' i0').supp ⊆ σ.supp := by
  intro q hq
  unfold supp at hq
  rw [sub_p, sub_m] at hq
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact hp'
  · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq
    have hi' := Finset.mem_range.1 hi
    rw [sub_lab] at hqi
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 ?_, hqi⟩)
    split_ifs <;> omega

end PathSpec

/-- Definition 13.1: `Y = {x ∈ ℤ : no primitive specification qualifies at x}`. -/
def oaiY (B : ℝ) (h : ℕ) (D : Finset ℕ) : Set ℤ :=
  {x | ∀ σ : PathSpec, σ.Valid h B (oaiSpecLen B) D → σ.Primitive h B (oaiSpecLen B) D →
    ¬ σ.Qual h x}

open PathSpec in
/-- Lemma 13.2 (Descent to a primitive path). If a specification qualifies, a primitive
specification using only its prime support qualifies at one of its path vertices. -/
theorem exists_primitive_qual (h : ℕ) (B : ℝ) (L : ℕ) (D : Finset ℕ) :
    ∀ (σ : PathSpec) (x : ℤ), σ.Valid h B L D → σ.Qual h x →
      ∃ τ : PathSpec, τ.Valid h B L D ∧ τ.Primitive h B L D ∧ τ.supp ⊆ σ.supp ∧
        ∃ k ≤ σ.m, τ.Qual h (x + σ.off h k) := by
  intro σ
  induction hn : σ.m using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    intro x hV hQ
    by_cases hP : σ.Primitive h B L D
    · exact ⟨σ, hV, hP, subset_rfl, 0, Nat.zero_le _, by simpa using hQ⟩
    · have hP' : ∃ x', σ.Qual h x' ∧ ∃ (a b : ℕ) (rev : Bool) (p' i0' : ℕ), a < b ∧
          b ≤ σ.m ∧ b - a < σ.m ∧ p' ∈ σ.supp ∧ (σ.sub a b rev p' i0').Valid h B L D ∧
          (σ.sub a b rev p' i0').Qual h (x' + σ.off h (subStart a b rev)) := by
        unfold Primitive at hP
        push Not at hP
        obtain ⟨x', hx', a, b, rev, p', i0', h1, h2, h3, h4, h5, h6⟩ := hP ⟨x, hQ⟩
        exact ⟨x', hx', a, b, rev, p', i0', h1, h2, h3, h4, h5, h6⟩
      obtain ⟨x', hx', a, b, rev, p', i0', hab, hb, hlt, hp', hV', hQ'⟩ := hP'
      set σ' := σ.sub a b rev p' i0' with hσ'
      -- transfer the qualification of the subpath from `x'` to `x`
      have hQx : σ'.Qual h (x + σ.off h (subStart a b rev)) := by
        refine ⟨?_, sub_edge_qual h σ hQ hab hb rev p' i0'⟩
        have h1 := hQ'.1
        rw [hσ', sub_p] at h1 ⊢
        have h2 := qual_dvd_sub h σ hQ hx' hp'
        have := dvd_add h1 h2
        rwa [show x' + σ.off h (subStart a b rev) + (x - x') =
          x + σ.off h (subStart a b rev) by ring] at this
      have hm' : σ'.m < n := by rw [hσ', sub_m]; omega
      obtain ⟨τ, hτV, hτP, hτS, k', hk', hτQ⟩ := ih σ'.m hm' σ' rfl _ hV' hQx
      refine ⟨τ, hτV, hτP, hτS.trans (sub_supp_subset σ hab hb rev hp' i0'), ?_⟩
      rw [hσ', sub_m] at hk'
      refine ⟨if rev then b - k' else a + k', ?_, ?_⟩
      · split_ifs <;> omega
      · rw [← off_sub h σ a b rev p' i0' k' (by omega), ← add_assoc]
        exact hτQ

/-- A squarefree `S`-product divides `Q_B`. -/
theorem dvd_oaiQ_of_admissible {B : ℝ} {d : ℕ} (hsq : Squarefree d)
    (hS : ∀ p ∈ d.primeFactors, p ∈ bandSet B) : d ∣ oaiQ B := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hS

/-- Qualification of a valid specification is periodic modulo `Q_B`. -/
theorem PathSpec.qual_add_oaiQ (h : ℕ) {B : ℝ} {L : ℕ} {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ∣ oaiQ B) {σ : PathSpec} (hV : σ.Valid h B L D) (x : ℤ) :
    σ.Qual h (x + oaiQ B) ↔ σ.Qual h x := by
  have hpQ : (σ.p : ℤ) ∣ (oaiQ B : ℤ) := dvd_oaiQ_int hV.2.2.2.2.1
  have hlQ : ∀ i < σ.m, (σ.lab i : ℤ) ∣ (oaiQ B : ℤ) :=
    fun i hi => Int.natCast_dvd_natCast.2 (hD _ (hV.2.2.1 i hi))
  unfold PathSpec.Qual
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using dvd_sub h1 hpQ, fun i hi => ?_⟩
    have := dvd_sub (h2 i hi) (hlQ i hi)
    rwa [show x + (oaiQ B : ℤ) + σ.off h i - oaiQ B = x + σ.off h i by ring] at this
  · rintro ⟨h1, h2⟩
    refine ⟨dvd_add h1 hpQ, fun i hi => ?_⟩
    have := dvd_add (h2 i hi) (hlQ i hi)
    rwa [show x + σ.off h i + oaiQ B = x + (oaiQ B : ℤ) + σ.off h i by ring] at this

/-- "The set `Y` is periodic modulo `∏_{p∈S} p`." -/
theorem oaiY_periodic {B : ℝ} (h : ℕ) {D : Finset ℕ} (hD : ∀ d ∈ D, d ∣ oaiQ B) (x : ℤ) :
    x + (oaiQ B : ℤ) ∈ oaiY B h D ↔ x ∈ oaiY B h D := by
  unfold oaiY
  constructor
  · intro H σ hV hP hQ
    exact H σ hV hP ((PathSpec.qual_add_oaiQ h hD hV x).2 hQ)
  · intro H σ hV hP hQ
    exact H σ hV hP ((PathSpec.qual_add_oaiQ h hD hV x).1 hQ)

end

end GelfondSarnak.Morphic
