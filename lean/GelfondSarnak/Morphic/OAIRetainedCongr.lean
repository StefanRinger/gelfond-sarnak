import GelfondSarnak.Morphic.OAIRetainedZero

/-!
# The retained conditions depend only on the fixed residues

OAI, proof of Proposition 14.1: "Every activity and occurrence status of a fixed label is
determined by `n_F`; fixed forbidden qualifications use only those coordinates; corruption uses
only numerical offsets. ... Thus `R_d` depends on no free center residue."

`FixedEq F x x'` says `x ≡ x' (mod p)` for every `p ∈ F`. For `F = fixedSet` of a line, the
conditions entering the retained predicate are invariant under `FixedEq`:

* `qual_congr`: qualification of a valid specification (squarefree labels) depends only on the
  residues modulo its prime support;
* `coreLit_congr`, `noFixedQual_congr`, `unlitCount_congr`;
* `actSet_congr`, `cutEdges_congr`, `isGap_congr`, `manyGaps_congr`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical

/-- `x ≡ x' (mod p)` for every `p ∈ F`. -/
def FixedEq (F : Finset ℕ) (x x' : ℤ) : Prop := ∀ p ∈ F, (p : ℤ) ∣ x' - x

theorem dvd_add_iff_of_dvd_sub {p : ℕ} {x x' : ℤ} (hp : (p : ℤ) ∣ x' - x) (c : ℤ) :
    (p : ℤ) ∣ x + c ↔ (p : ℤ) ∣ x' + c := by
  constructor
  · intro h1
    have : x' + c = (x + c) + (x' - x) := by ring
    rw [this]; exact dvd_add h1 hp
  · intro h1
    have : x + c = (x' + c) - (x' - x) := by ring
    rw [this]; exact dvd_sub h1 hp

/-- A squarefree `d` divides `y` iff all its prime factors do. -/
theorem squarefree_dvd_iff {d : ℕ} (hd : Squarefree d) (y : ℤ) :
    (d : ℤ) ∣ y ↔ ∀ q ∈ d.primeFactors, (q : ℤ) ∣ y := by
  constructor
  · intro h q hq
    exact (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hq)).trans h
  · exact dvd_of_primeFactors_dvd hd

/-- Qualification of a specification with squarefree labels depends only on the residues modulo
its prime support. -/
theorem qual_congr (h : ℕ) (σ : PathSpec) (hsq : ∀ i < σ.m, Squarefree (σ.lab i)) {x x' : ℤ}
    (hx : ∀ q ∈ σ.supp, (q : ℤ) ∣ x' - x) (y : ℤ) : σ.Qual h (x + y) ↔ σ.Qual h (x' + y) := by
  have hp : σ.p ∈ σ.supp := Finset.mem_insert_self _ _
  have hlab : ∀ i < σ.m, ∀ q ∈ (σ.lab i).primeFactors, q ∈ σ.supp := fun i hi q hq =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hq⟩)
  unfold PathSpec.Qual
  have e1 : (σ.p : ℤ) ∣ x + y ↔ (σ.p : ℤ) ∣ x' + y := dvd_add_iff_of_dvd_sub (hx _ hp) y
  have e2 : ∀ i < σ.m, ((σ.lab i : ℤ) ∣ x + y + σ.off h i ↔ (σ.lab i : ℤ) ∣ x' + y + σ.off h i) := by
    intro i hi
    rw [squarefree_dvd_iff (hsq i hi), squarefree_dvd_iff (hsq i hi)]
    refine forall₂_congr fun q hq => ?_
    have := dvd_add_iff_of_dvd_sub (hx q (hlab i hi q hq)) (y + σ.off h i)
    rw [show x + y + σ.off h i = x + (y + σ.off h i) by ring,
      show x' + y + σ.off h i = x' + (y + σ.off h i) by ring]
    exact this
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨e1.1 h1, fun i hi => (e2 i hi).1 (h2 i hi)⟩
  · rintro ⟨h1, h2⟩; exact ⟨e1.2 h1, fun i hi => (e2 i hi).2 (h2 i hi)⟩

variable {h n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ}

theorem coreBand_mem_fixedSet {B : ℝ} {i p : ℕ} (hi : i < n) (hp : p ∈ (lab i).primeFactors)
    (hpC : p ∈ coreBand B) : p ∈ fixedSet B n lab :=
  Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hp⟩, Or.inl hpC⟩

theorem repCenter_subset_fixedSet (B : ℝ) : repCenter B n lab ⊆ fixedSet B n lab := by
  intro p hp
  obtain ⟨hp1, -, hp2⟩ := Finset.mem_filter.1 hp
  exact Finset.mem_filter.2 ⟨hp1, Or.inr hp2⟩

theorem coreLit_congr {B : ℝ} {x x' : ℤ} (hx : FixedEq (fixedSet B n lab) x x') :
    CoreLit h B n sg lab x ↔ CoreLit h B n sg lab x' := by
  unfold CoreLit
  refine forall₂_congr fun i hi => forall₂_congr fun p hp => forall_congr' fun hpC => ?_
  exact dvd_add_iff_of_dvd_sub (hx p (coreBand_mem_fixedSet hi hp hpC)) _

theorem unlitCount_congr (B : ℝ) (b : ℕ → ℤ) {x x' : ℤ} (hx : FixedEq (fixedSet B n lab) x x') :
    unlitCount n lab b (repCenter B n lab) x = unlitCount n lab b (repCenter B n lab) x' := by
  unfold unlitCount
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpF := repCenter_subset_fixedSet B hp
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [dvd_add_iff_of_dvd_sub (hx p hpF) (b i)]

theorem actSet_congr {F : Finset ℕ} {p : ℕ} (hp : p ∈ F) {x x' : ℤ} (hx : FixedEq F x x') :
    actSet h n sg lab p x = actSet h n sg lab p x' := by
  unfold actSet
  refine Finset.filter_congr fun v _ => ?_
  exact dvd_add_iff_of_dvd_sub (hx p hp) _

theorem cutEdges_congr {F : Finset ℕ} {x x' : ℤ} (hx : FixedEq F x x') :
    cutEdges h n sg lab F x = cutEdges h n sg lab F x' := by
  unfold cutEdges
  refine Finset.filter_congr fun c _ => ?_
  refine exists_congr fun q => and_congr_right fun hq => and_congr_right' (not_congr ?_)
  exact dvd_add_iff_of_dvd_sub (hx q hq) _

theorem isGap_congr {F : Finset ℕ} {L p : ℕ} (hp : p ∈ F) {x x' : ℤ} (hx : FixedEq F x x')
    (u v : ℕ) : IsGap h n sg lab F L p x u v ↔ IsGap h n sg lab F L p x' u v := by
  unfold IsGap
  rw [actSet_congr hp hx, cutEdges_congr hx]

theorem noFixedQual_congr (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ} (ε : Fin n → Bool)
    (e : Fin n → D) (hsq : ∀ d ∈ D, Squarefree d) {x x' : ℤ}
    (hx : FixedEq (fixedSet B n (extLab e)) x x') :
    NoFixedQual h B D ε e x ↔ NoFixedQual h B D ε e x' := by
  unfold NoFixedQual
  refine forall_congr' fun τ => forall_congr' fun hV => forall_congr' fun _ =>
    forall_congr' fun hsupp => forall₂_congr fun w _ => not_congr ?_
  have hsqτ : ∀ i < τ.m, Squarefree (τ.lab i) := fun i hi => hsq _ (hV.2.2.1 i hi)
  exact qual_congr h τ hsqτ (fun q hq => hx q (hsupp hq)) _

theorem manyGaps_congr (h : ℕ) (B : ℝ) (K : ℕ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool)
    (e : Fin n → D) {x x' : ℤ} (hx : FixedEq (fixedSet B n (extLab e)) x x') :
    ManyGaps h B K ε e x ↔ ManyGaps h B K ε e x' := by
  unfold ManyGaps
  refine exists_congr fun g => and_congr_left' (forall_congr' fun k => ?_)
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (isGap_congr h1 hx _ _).1 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (isGap_congr h1 hx _ _).2 h3⟩

end

end GelfondSarnak.Morphic
