import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Short progressions through open dense colours

A fixed fine step is chosen first. Translating the starting point inside
one small open interval meets all finitely many translates of the open
dense colour set. Thus the endpoints and initial colours are preserved
without a measure-theoretic random-endpoint argument.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open Set

/-- A finite collection of translates of an open dense real set has
an open dense common domain. Only the density assertion is needed below. -/
theorem finite_translates_dense (C : Set ℝ) (hopen : IsOpen C) (hdense : Dense C)
    (t : ℝ) (s : Finset ℕ) : Dense {x : ℝ | ∀ i ∈ s, x + (i : ℝ) * t ∈ C} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (dense_univ : Dense (Set.univ : Set ℝ))
  | @insert i s hi ih =>
    have hd : Dense {x : ℝ | x + (i : ℝ) * t ∈ C} :=
      hdense.preimage (isOpenMap_add_right ((i : ℝ) * t))
    have ho : IsOpen {x : ℝ | x + (i : ℝ) * t ∈ C} :=
      hopen.preimage (continuous_id.add continuous_const)
    simpa only [Finset.mem_insert, forall_eq_or_imp, Set.setOf_and] using
      hd.inter_of_isOpen_left ih ho

/-- Subdivide a positive span finely enough that a prescribed initial
number of steps stays inside any positive radius. -/
theorem exists_fine_subdivision (a : ℕ) (d r : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ∃ n : ℕ, a < n ∧ (a : ℝ) * (d / n) < r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (a : ℝ) ((a : ℝ) * d / r))
  have han : a < n := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le a) han
  have hmul : (a : ℝ) * d < (n : ℝ) * r :=
    (div_lt_iff₀ hr).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  refine ⟨n, han, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ hnpos]
  nlinarith

/-- Paper: b:finite-window (short coloured progression construction).
Let the open coloured set be dense throughout a closed interval. Given
ordered points in two prescribed open colour sets, a progression of the
same span can be chosen entirely in the original coloured set, with the
prescribed endpoint colours and all first `a + 1` points in the initial
colour. No full-measure or independence hypothesis is used. -/
theorem exists_colored_progression
    (A B C : Set ℝ) (l r u v : ℝ)
    (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C)
    (hAdomain : A ⊆ Ioo l r) (hBdomain : B ⊆ Ioo l r)
    (hCdense : Icc l r ⊆ closure C)
    (hu : u ∈ A) (hv : v ∈ B) (huv : u < v) (a : ℕ) :
    ∃ (n : ℕ) (x t : ℝ), a < n ∧ 0 < t ∧ (n : ℝ) * t = v - u ∧
      x ∈ A ∧ x + (n : ℝ) * t ∈ B ∧
      (∀ i ≤ a, x + (i : ℝ) * t ∈ A) ∧
      (∀ i ≤ n, x + (i : ℝ) * t ∈ C) := by
  let D : Set ℝ := C ∪ (Icc l r)ᶜ
  have hDopen : IsOpen D := hC.union isClosed_Icc.isOpen_compl
  have hDdense : Dense D := by
    intro y
    by_cases hy : y ∈ Icc l r
    · exact closure_mono (subset_union_left : C ⊆ D) (hCdense hy)
    · exact subset_closure (Or.inr hy : y ∈ D)
  obtain ⟨rA, hrA, hballA⟩ := Metric.isOpen_iff.mp hA u hu
  obtain ⟨rB, hrB, hballB⟩ := Metric.isOpen_iff.mp hB v hv
  let ρ := min rA rB
  have hρ : 0 < ρ := lt_min hrA hrB
  have hρA : ρ ≤ rA := min_le_left _ _
  have hρB : ρ ≤ rB := min_le_right _ _
  obtain ⟨n, han, hsmall⟩ := exists_fine_subdivision a (v - u) (ρ / 2)
    (sub_pos.mpr huv) (by linarith)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le a) han
  let t : ℝ := (v - u) / n
  have ht : 0 < t := div_pos (sub_pos.mpr huv) hnpos
  have hspan : (n : ℝ) * t = v - u := by
    dsimp [t]
    field_simp
  have hsmall' : (a : ℝ) * t < ρ / 2 := hsmall
  have htrans := finite_translates_dense D hDopen hDdense t (Finset.range (n + 1))
  obtain ⟨x, hxD, hxball⟩ := htrans.exists_mem_open Metric.isOpen_ball
    (show (Metric.ball u (ρ / 2)).Nonempty from ⟨u, by simpa using (show 0 < ρ / 2 by linarith)⟩)
  have hxnear : |x - u| < ρ / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hxball
  have hfirst : ∀ i ≤ a, x + (i : ℝ) * t ∈ A := by
    intro i hi
    apply hballA
    rw [Metric.mem_ball, Real.dist_eq]
    have hi0 : 0 ≤ (i : ℝ) * t := mul_nonneg (Nat.cast_nonneg i) ht.le
    have hia : (i : ℝ) * t ≤ (a : ℝ) * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ht.le
    calc
      |x + (i : ℝ) * t - u| = |(x - u) + (i : ℝ) * t| := by congr 1 <;> ring
      _ ≤ |x - u| + |(i : ℝ) * t| := abs_add_le _ _
      _ = |x - u| + (i : ℝ) * t := by rw [abs_of_nonneg hi0]
      _ < ρ := by linarith
      _ ≤ rA := hρA
  have hxA : x ∈ A := by simpa using hfirst 0 (Nat.zero_le a)
  have hxB : x + (n : ℝ) * t ∈ B := by
    apply hballB
    rw [Metric.mem_ball, Real.dist_eq]
    have heq : x + (n : ℝ) * t - v = x - u := by linarith
    rw [heq]
    exact lt_of_lt_of_le (by linarith : |x - u| < ρ) hρB
  refine ⟨n, x, t, han, ht, hspan, hxA, hxB, hfirst, ?_⟩
  intro i hi
  have hxi := hxD i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  rcases hxi with hxi | hxi
  · exact hxi
  · exfalso
    apply hxi
    have hleft := (hAdomain hxA).1
    have hright := (hBdomain hxB).2
    have hi0 : 0 ≤ (i : ℝ) * t := mul_nonneg (Nat.cast_nonneg i) ht.le
    have hin : (i : ℝ) * t ≤ (n : ℝ) * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ht.le
    constructor <;> linarith

/-- Paper: b:finite-window. The preceding construction applies to the
actual union of open colours. All its progression points belong to some
original colour, and its span equals that of the given close witnesses. -/
theorem exists_progression_through_open_colors
    {I : Type*} (C : I → Set ℝ) (l r u v : ℝ) (p q : I)
    (hopen : ∀ c, IsOpen (C c)) (hdomain : ∀ c, C c ⊆ Ioo l r)
    (hdense : Icc l r ⊆ closure (⋃ c, C c))
    (hu : u ∈ C p) (hv : v ∈ C q) (huv : u < v) (a : ℕ) :
    ∃ (n : ℕ) (x t : ℝ), a < n ∧ 0 < t ∧ (n : ℝ) * t = v - u ∧
      x ∈ C p ∧ x + (n : ℝ) * t ∈ C q ∧
      (∀ i ≤ a, x + (i : ℝ) * t ∈ C p) ∧
      (∀ i ≤ n, ∃ c, x + (i : ℝ) * t ∈ C c) := by
  simpa only [mem_iUnion] using exists_colored_progression (C p) (C q) (⋃ c, C c)
    l r u v (hopen p) (hopen q) (isOpen_iUnion hopen) (hdomain p) (hdomain q)
    hdense hu hv huv a

end GelfondSarnak.Automata
