import GelfondSarnak.PisotNumeration.COstLCell
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Ostrowski local estimate: grids of mesh `1/n` on `[0,1)^ι`

Paper, c:ostrowski-local (proof): "For an intermediate window use squares … each has mass
`O(Δ²)`", "Replace the remaining common base `y + tv` by Haar using a grid of mesh between `Δ`
and `2Δ`".

* `costlCube n k`: the grid cube `∏_i [k_i/n, (k_i+1)/n)`; measurable, pairwise disjoint, of
  volume `n^{-|ι|}`, covering `[0,1)^ι` (`costl_mem_cube`);
* `costl_count_cubes`: points of a finite family lying in a set `S` are counted by the cubes
  meeting `S`; `costl_card_bad_cubes`: the number of cubes meeting `S` is at most `n^{|ι|}`
  times the volume of the `1/n`-neighbourhood of `S` in `[0,1)^ι`;
* `costl_integral_cubes`: `∫_{[0,1)^ι} f = ∑_k ∫_{cube k} f`;
* `costl_fract_mem`: `{z} ∈ [c, c + u)` gives `{z − c} < u`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The grid cube `∏_i [k_i/n, (k_i + 1)/n)`. -/
def costlCube (n : ℕ) (k : ι → Fin n) : Set (ι → ℝ) :=
  Set.pi Set.univ fun i => Set.Ico (((k i : ℕ) : ℝ) / n) ((((k i : ℕ) : ℝ) + 1) / n)

/-- The unit cube `[0,1)^ι`. -/
def costlUnit : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1

lemma costl_cube_measurable (n : ℕ) (k : ι → Fin n) : MeasurableSet (costlCube n k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma costl_cube_volume {n : ℕ} (hn : 0 < n) (k : ι → Fin n) :
    volume (costlCube n k) = ENNReal.ofReal (1 / n) ^ Fintype.card ι := by
  unfold costlCube
  rw [Real.volume_pi_Ico]
  have : ∀ i, ((((k i : ℕ) : ℝ) + 1) / n - ((k i : ℕ) : ℝ) / n) = 1 / n := by
    intro i; field_simp; ring
  simp only [this, prod_const, card_univ]

lemma costl_cube_subset_unit {n : ℕ} (k : ι → Fin n) : costlCube n k ⊆ costlUnit := by
  intro y hy i _
  have h := hy i (Set.mem_univ i)
  have hk := (k i).isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk1 : (((k i : ℕ) : ℝ) + 1) / n ≤ 1 := by
    rw [div_le_one hn]; exact_mod_cast hk
  exact ⟨le_trans (by positivity) h.1, lt_of_lt_of_le h.2 hk1⟩

lemma costl_cube_disjoint {n : ℕ} {k k' : ι → Fin n} (hne : k ≠ k') :
    Disjoint (costlCube n k) (costlCube n k') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  apply hne
  funext i
  have h := hy i (Set.mem_univ i)
  have h' := hy' i (Set.mem_univ i)
  have hn : (0 : ℝ) < n := by
    have := (k i).isLt
    exact_mod_cast (show 0 < n by omega)
  rw [Set.mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn] at h h'
  have e1 : ((k i : ℕ) : ℝ) < ((k' i : ℕ) : ℝ) + 1 := by linarith
  have e2 : ((k' i : ℕ) : ℝ) < ((k i : ℕ) : ℝ) + 1 := by linarith
  have e1' : (k i : ℕ) < (k' i : ℕ) + 1 := by exact_mod_cast e1
  have e2' : (k' i : ℕ) < (k i : ℕ) + 1 := by exact_mod_cast e2
  exact Fin.ext (by omega)

lemma costl_cube_pairwise (n : ℕ) (s : Finset (ι → Fin n)) :
    Set.PairwiseDisjoint (s : Set (ι → Fin n)) (costlCube n) := fun _ _ _ _ hne => costl_cube_disjoint hne

/-- Every point of `[0,1)^ι` lies in a grid cube. -/
lemma costl_mem_cube {n : ℕ} (hn : 0 < n) {y : ι → ℝ} (hy : y ∈ costlUnit) :
    ∃ k : ι → Fin n, y ∈ costlCube n k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ∀ i, ⌊(n : ℝ) * y i⌋₊ < n := by
    intro i
    have h := hy i (Set.mem_univ i)
    rw [Nat.floor_lt (by nlinarith [h.1])]
    nlinarith [h.2]
  refine ⟨fun i => ⟨⌊(n : ℝ) * y i⌋₊, hlt i⟩, fun i _ => ?_⟩
  have h := hy i (Set.mem_univ i)
  have h0 : 0 ≤ (n : ℝ) * y i := by nlinarith [h.1]
  simp only [Set.mem_Ico]
  rw [div_le_iff₀ hn0, lt_div_iff₀ hn0]
  exact ⟨by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one ((n : ℝ) * y i)]⟩

/-- The unit cube is the disjoint union of the grid cubes. -/
lemma costl_unit_eq_iUnion {n : ℕ} (hn : 0 < n) :
    (costlUnit : Set (ι → ℝ)) = ⋃ k ∈ (univ : Finset (ι → Fin n)), costlCube n k := by
  ext y
  simp only [Set.mem_iUnion]
  refine ⟨fun hy => ?_, fun ⟨k, _, hk⟩ => costl_cube_subset_unit k hk⟩
  obtain ⟨k, hk⟩ := costl_mem_cube hn hy
  exact ⟨k, mem_univ _, hk⟩

/-- Two points of one grid cube differ by less than `1/n` in every coordinate. -/
lemma costl_cube_close {n : ℕ} {k : ι → Fin n} {y z : ι → ℝ} (hy : y ∈ costlCube n k)
    (hz : z ∈ costlCube n k) (i : ι) : |y i - z i| < 1 / n := by
  have h1 : y i ∈ Set.Ico (((k i : ℕ) : ℝ) / n) ((((k i : ℕ) : ℝ) + 1) / n) :=
    hy i (Set.mem_univ i)
  have h2 : z i ∈ Set.Ico (((k i : ℕ) : ℝ) / n) ((((k i : ℕ) : ℝ) + 1) / n) :=
    hz i (Set.mem_univ i)
  have e : (((k i : ℕ) : ℝ) + 1) / n = ((k i : ℕ) : ℝ) / n + 1 / n := by ring
  rw [e] at h1 h2
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

open Classical in
/-- Counting the points of a finite family in a set `S` by the grid cubes meeting `S`. -/
lemma costl_count_cubes {X : Type} (s : Finset X) {n : ℕ} (hn : 0 < n) (p : X → ι → ℝ)
    (hp : ∀ x, p x ∈ costlUnit) (S : Set (ι → ℝ)) :
    (s.filter fun x => p x ∈ S).card ≤
      ∑ k ∈ univ.filter (fun k : ι → Fin n => (costlCube n k ∩ S).Nonempty),
        (s.filter fun x => p x ∈ costlCube n k).card := by
  refine (card_le_card ?_).trans card_biUnion_le
  intro x hx
  obtain ⟨hxs, hxS⟩ := mem_filter.1 hx
  obtain ⟨k, hk⟩ := costl_mem_cube hn (hp x)
  exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, p x, hk, hxS⟩, mem_filter.2 ⟨hxs, hk⟩⟩

open Classical in
/-- The number of grid cubes meeting `S`, times `n^{-|ι|}`, is at most the volume of the
`1/n`-neighbourhood of `S` in `[0,1)^ι`. -/
lemma costl_card_bad_cubes {n : ℕ} (hn : 0 < n) (S : Set (ι → ℝ)) :
    ((univ.filter (fun k : ι → Fin n => (costlCube n k ∩ S).Nonempty)).card : ENNReal) *
        ENNReal.ofReal (1 / n) ^ Fintype.card ι ≤
      volume {y : ι → ℝ | y ∈ costlUnit ∧ ∃ z ∈ S, ∀ i, |y i - z i| < 1 / n} := by
  set Bad := univ.filter (fun k : ι → Fin n => (costlCube n k ∩ S).Nonempty)
  have hU : volume (⋃ k ∈ Bad, costlCube n k) = ∑ k ∈ Bad, volume (costlCube n k) :=
    measure_biUnion_finset (costl_cube_pairwise n Bad) fun k _ => costl_cube_measurable n k
  have hsum : ∑ k ∈ Bad, volume (costlCube n k) =
      (Bad.card : ENNReal) * ENNReal.ofReal (1 / n) ^ Fintype.card ι := by
    rw [sum_congr rfl fun k _ => costl_cube_volume hn k, sum_const, nsmul_eq_mul]
  rw [← hsum, ← hU]
  refine measure_mono fun y hy => ?_
  simp only [Set.mem_iUnion] at hy
  obtain ⟨k, hkB, hyk⟩ := hy
  obtain ⟨z, hzk, hzS⟩ := (mem_filter.1 hkB).2
  exact ⟨costl_cube_subset_unit k hyk, z, hzS, fun i => costl_cube_close hyk hzk i⟩

/-- `∫_{[0,1)^ι} f = ∑_k ∫_{cube k} f`. -/
lemma costl_integral_cubes {n : ℕ} (hn : 0 < n) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ι → ℝ) → E) (hf : IntegrableOn f costlUnit) :
    ∫ y in costlUnit, f y = ∑ k : ι → Fin n, ∫ y in costlCube n k, f y := by
  rw [costl_unit_eq_iUnion hn] at hf ⊢
  exact integral_biUnion_finset _ (fun k _ => costl_cube_measurable n k)
    (costl_cube_pairwise n _) fun k hk => hf.mono_set (Set.subset_biUnion_of_mem hk)

/-- `{z} ∈ [c, c + u)` with `0 ≤ c` gives `{z − c} < u`. -/
lemma costl_fract_mem {z c u : ℝ} (hc : 0 ≤ c) (h : Int.fract z ∈ Set.Ico c (c + u)) :
    Int.fract (z - c) < u := by
  have hf : Int.fract (z - c) = Int.fract z - c := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [h.1], by linarith [Int.fract_lt_one z], ⌊z⌋, ?_⟩
    rw [Int.fract]; ring
  rw [hf]; linarith [h.2]

/-- The fractional parts lie in the unit cube. -/
lemma costl_fract_mem_unit (y : ι → ℝ) : (fun i => Int.fract (y i)) ∈ costlUnit :=
  fun i _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

end GelfondSarnak.PisotNumeration.COst
