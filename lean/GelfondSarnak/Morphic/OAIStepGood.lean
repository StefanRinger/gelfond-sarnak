import GelfondSarnak.Morphic.OAIStepTests

/-!
# Admissibility and triangularity of step tests

Continuation of `OAIStepTests` (OAI Lemma 13.7, "Test `j` uses only `q_j`, the earlier variables
`q_1, …, q_{j−1}`, and nonselected variables"):

* `linTest_good`, `dvdTest_good`: the step tests are admissible (`OAITest.Good`); for type 1 the
  logarithmic size is `log(|K₀| + |P| h e^{BJ})`.
* `linTest_congr`, `dvdTest_congr`: a step test depends only on the coordinates
  `{sel, mod} ∪ ⋃_{(i,o)∈P} s i`.
* `triangular_of_coords`: if every test depends only on a coordinate set `C j` and no later
  selected coordinate lies in `C j`, the family is triangular.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

variable {ℓ r : ℕ}

/-- The coordinates of a step test. -/
def testCoords (s : Fin ℓ → Finset (Fin r)) (P : Finset (Fin ℓ × Bool)) (sel modc : Fin r) :
    Finset (Fin r) :=
  insert sel (insert modc (stepCoords s P))

theorem mem_testCoords_of_mem {s : Fin ℓ → Finset (Fin r)} {P : Finset (Fin ℓ × Bool)}
    {sel modc : Fin r} {io : Fin ℓ × Bool} (hio : io ∈ P) {j : Fin r} (hj : j ∈ s io.1) :
    j ∈ testCoords s P sel modc :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨io, hio, hj⟩))

section

variable (h : ℕ) (ε : Fin ℓ → Bool) (s : Fin ℓ → Finset (Fin r)) (P : Finset (Fin ℓ × Bool))
  (K₀ : ℤ)

theorem stepTerm_congr {f g : Fin r → ℕ} {io : Fin ℓ × Bool} (hfg : ∀ j ∈ s io.1, f j = g j) :
    stepTerm h ε s f io = stepTerm h ε s g io := by
  unfold stepTerm
  rw [Finset.prod_congr rfl fun j hj => by rw [hfg j hj]]

theorem linTest_good {B M : ℝ} (sel modc : Fin r) (hne : modc ≠ sel) :
    (linTest h ε s P K₀ sel modc).Good B M where
  modc_ne := fun _ => hne
  Z_upd := fun _ _ => rfl
  a_upd := fun f q => by
    simp only [linTest]
    refine Finset.sum_congr rfl fun io _ => ?_
    rw [Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  c_upd := fun f q => by
    simp only [linTest]
    congr 1
    refine Finset.sum_congr rfl fun io hio => stepTerm_congr h ε s fun j hj => ?_
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact (Finset.mem_filter.1 hio).2 hj
  logZ := fun f _ hZ => absurd rfl hZ

theorem dvdTest_good {B : ℝ} (hB0 : 0 ≤ B) {J : ℕ} (hs : ∀ i, (s i).card ≤ J) (sel : Fin r) :
    (dvdTest h ε s P K₀ sel).Good B
      (Real.log (|(K₀ : ℝ)| + P.card * h * Real.exp B ^ J)) where
  modc_ne := fun h1 => absurd h1 (by simp [dvdTest])
  Z_upd := fun f q => by
    simp only [dvdTest]
    congr 1
    refine Finset.sum_congr rfl fun io hio => stepTerm_congr h ε s fun j hj => ?_
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact (Finset.mem_filter.1 hio).2 hj
  a_upd := fun _ _ => rfl
  c_upd := fun _ _ => rfl
  logZ := fun f hf hZ => by
    have hZ' : ((dvdTest h ε s P K₀ sel).Z f : ℝ) ≠ 0 := by exact_mod_cast hZ
    have habs : 0 < |((dvdTest h ε s P K₀ sel).Z f : ℝ)| := abs_pos.2 hZ'
    refine Real.log_le_log habs ?_
    simp only [dvdTest]
    push_cast
    have h1 := abs_stepDisp_le h ε s hB0 hs hf (P.filter fun io => sel ∉ s io.1)
    push_cast at h1
    have h2 : ((P.filter fun io => sel ∉ s io.1).card : ℝ) ≤ P.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h3 : 0 ≤ (h : ℝ) * Real.exp B ^ J := by positivity
    calc |(K₀ : ℝ) + ∑ io ∈ P.filter (fun io => sel ∉ s io.1), ((stepTerm h ε s f io : ℤ) : ℝ)|
        ≤ |(K₀ : ℝ)| + |∑ io ∈ P.filter (fun io => sel ∉ s io.1),
            ((stepTerm h ε s f io : ℤ) : ℝ)| := abs_add_le _ _
      _ ≤ |(K₀ : ℝ)| + (P.filter fun io => sel ∉ s io.1).card * h * Real.exp B ^ J := by
          linarith
      _ ≤ |(K₀ : ℝ)| + P.card * h * Real.exp B ^ J := by nlinarith

theorem linTest_congr (sel modc : Fin r) {f g : Fin r → ℕ}
    (hfg : ∀ j ∈ testCoords s P sel modc, f j = g j) :
    (linTest h ε s P K₀ sel modc).Holds f ↔ (linTest h ε s P K₀ sel modc).Holds g := by
  have ha : (linTest h ε s P K₀ sel modc).a f = (linTest h ε s P K₀ sel modc).a g := by
    simp only [linTest]
    refine Finset.sum_congr rfl fun io hio => ?_
    rw [Finset.prod_congr rfl fun j hj => by
      rw [hfg j (mem_testCoords_of_mem (Finset.mem_filter.1 hio).1 (Finset.mem_of_mem_erase hj))]]
  have hc : (linTest h ε s P K₀ sel modc).c f = (linTest h ε s P K₀ sel modc).c g := by
    simp only [linTest]
    congr 1
    refine Finset.sum_congr rfl fun io hio => stepTerm_congr h ε s fun j hj =>
      hfg j (mem_testCoords_of_mem (Finset.mem_filter.1 hio).1 hj)
  have hsel : f sel = g sel := hfg sel (Finset.mem_insert_self _ _)
  have hmod : f modc = g modc :=
    hfg modc (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  unfold OAITest.Holds
  simp only [linTest, Bool.false_eq_true, ↓reduceIte] at ha hc ⊢
  rw [ha, hc, hsel, hmod]

theorem dvdTest_congr (sel : Fin r) {f g : Fin r → ℕ}
    (hfg : ∀ j ∈ testCoords s P sel sel, f j = g j) :
    (dvdTest h ε s P K₀ sel).Holds f ↔ (dvdTest h ε s P K₀ sel).Holds g := by
  have hZ : (dvdTest h ε s P K₀ sel).Z f = (dvdTest h ε s P K₀ sel).Z g := by
    simp only [dvdTest]
    congr 1
    refine Finset.sum_congr rfl fun io hio => stepTerm_congr h ε s fun j hj =>
      hfg j (mem_testCoords_of_mem (Finset.mem_filter.1 hio).1 hj)
  have hsel : f sel = g sel := hfg sel (Finset.mem_insert_self _ _)
  unfold OAITest.Holds
  simp only [dvdTest, ↓reduceIte] at hZ ⊢
  rw [hZ, hsel]

end

/-- Triangularity from coordinate sets: test `j` depends only on `C j`, and no later selected
coordinate lies in `C j`. -/
theorem triangular_of_coords {B M : ℝ} (tests : ℕ → OAITest r) (K : ℕ)
    (C : ℕ → Finset (Fin r))
    (hC : ∀ j < K, ∀ f g : Fin r → ℕ, (∀ i ∈ C j, f i = g i) →
      ((tests j).Holds f ↔ (tests j).Holds g))
    (hinj : Set.InjOn (fun l => (tests l).sel) (Set.Iio K))
    (hlater : ∀ j < K, ∀ l < K, j < l → (tests l).sel ∉ C j)
    (hgood : ∀ j < K, (tests j).Good B M) : OAITest.Triangular tests K B M where
  inj := hinj
  dep := fun j hj f g hfg => hC j hj f g fun i hi => hfg i fun l hl hli => by
    by_contra hlt
    push Not at hlt
    exact hlater j hj l hl hlt (hli ▸ hi)
  good := hgood

end

end GelfondSarnak.Morphic
