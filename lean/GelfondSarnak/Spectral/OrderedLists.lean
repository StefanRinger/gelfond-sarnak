import GelfondSarnak.Differencing.FiniteLaw
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- Paper: e:ordered. Equality in distribution with a list of equally likely
values. Repetitions are retained, and the sample-space law may be arbitrary. -/
def HasUniformListLaw {m : ℕ} (p : FiniteLaw Ω) (U : Ω → ℝ)
    (u : Fin m → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, p.real (fun ω => f (U ω)) = (m : ℝ)⁻¹ * ∑ i, f (u i)

/-- Paper: e:ordered. Relabeling list positions preserves its distribution,
including repeated values. -/
theorem uniformListLaw_permute {m : ℕ} (p : FiniteLaw Ω) (U : Ω → ℝ)
    (u : Fin m → ℝ) (h : HasUniformListLaw p U u) (e : Equiv.Perm (Fin m)) :
    HasUniformListLaw p U (u ∘ e) := by
  intro f
  rw [h f]
  congr 1
  exact (Equiv.sum_comp e (fun i => f (u i))).symm

/-- Paper: e:ordered. The finite-law intersection bound requires no independence. -/
theorem finiteLaw_intersection_lower (p : FiniteLaw Ω) (P Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] :
    p.real (fun ω => if P ω then 1 else 0) +
      p.real (fun ω => if Q ω then 1 else 0) - 1 ≤
        p.real (fun ω => if P ω ∧ Q ω then 1 else 0) := by
  classical
  have h := p.real_mono (f := fun ω =>
      (if P ω then 1 else 0) + (if Q ω then 1 else 0) - 1)
    (g := fun ω => if P ω ∧ Q ω then 1 else 0) (by
      intro ω
      by_cases hp : P ω <;> by_cases hq : Q ω <;> norm_num [hp, hq])
  simpa only [p.real_sub, p.real_add, p.real_const] using h

/-- Paper: e:ordered. A monotone list gives the exact lower bound on each
upper-tail event; ties can only increase the probability. -/
theorem uniformListLaw_tail_lower {m : ℕ} (p : FiniteLaw Ω) (U : Ω → ℝ)
    (u : Fin m → ℝ) (h : HasUniformListLaw p U u) (hu : Monotone u) (i : Fin m) :
    (m : ℝ)⁻¹ * ((m - i.val : ℕ) : ℝ) ≤
      p.real (fun ω => if u i ≤ U ω then 1 else 0) := by
  classical
  rw [h (fun x => if u i ≤ x then 1 else 0)]
  have hcount : (∑ j : Fin m, if i ≤ j then (1 : ℝ) else 0) =
      ((m - i.val : ℕ) : ℝ) := by
    rw [Finset.sum_boole]
    have hset : Finset.univ.filter (fun j : Fin m => i ≤ j) = Finset.Ici i := by
      ext j
      simp
    rw [hset, Fin.card_Ici]
  rw [← hcount]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i ≤ j
  · simp [hij, hu hij]
  · simp only [hij, ↓reduceIte]
    split_ifs <;> norm_num

/-- Paper: e:ordered. The opposite ordered pairing has a nonnegative entry
whenever the expectation of the sum is nonnegative. -/
theorem orderedList_exists_pair {m : ℕ} (hm : 0 < m) (p : FiniteLaw Ω)
    (U V : Ω → ℝ) (u v : Fin m → ℝ)
    (hU : HasUniformListLaw p U u) (hV : HasUniformListLaw p V v)
    (hmean : 0 ≤ p.real (fun ω => U ω + V ω)) :
    ∃ i : Fin m, 0 ≤ u i + v i.rev := by
  classical
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hrepr : p.real (fun ω => U ω + V ω) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (u i + v i.rev) := by
    rw [p.real_add]
    rw [show p.real U = (m : ℝ)⁻¹ * ∑ i, u i from hU id]
    rw [show p.real V = (m : ℝ)⁻¹ * ∑ i, v i from hV id]
    rw [Finset.sum_add_distrib]
    have hrev : (∑ i : Fin m, v i.rev) = ∑ i : Fin m, v i :=
      Equiv.sum_comp Fin.revPerm v
    rw [hrev]
    ring
  rw [hrepr] at hmean
  have hsum : 0 ≤ ∑ i : Fin m, (u i + v i.rev) :=
    nonneg_of_mul_nonneg_right hmean (inv_pos.mpr hmreal)
  by_contra hnone
  have hneg : ∀ i : Fin m, u i + v i.rev < 0 := by
    intro i
    exact lt_of_not_ge (fun hi => hnone ⟨i, hi⟩)
  have hstrict : (∑ i : Fin m, (u i + v i.rev)) < ∑ _i : Fin m, (0 : ℝ) := by
    apply Finset.sum_lt_sum (fun i _ => (hneg i).le)
    exact ⟨⟨0, hm⟩, Finset.mem_univ _, hneg _⟩
  simpa using (not_lt_of_ge hsum) (by simpa using hstrict)

/-- Paper: e:ordered. Ordered-list form of the probability bound, with no
assumption on the coupling of the two random variables. -/
theorem orderedList_nonneg_probability_of_monotone {m : ℕ} (hm : 0 < m)
    (p : FiniteLaw Ω) (U V : Ω → ℝ) (u v : Fin m → ℝ)
    (hu : Monotone u) (hv : Monotone v)
    (hU : HasUniformListLaw p U u) (hV : HasUniformListLaw p V v)
    (hmean : 0 ≤ p.real (fun ω => U ω + V ω)) :
    (m : ℝ)⁻¹ ≤ p.real (fun ω => if 0 ≤ U ω + V ω then 1 else 0) := by
  classical
  obtain ⟨i, hi⟩ := orderedList_exists_pair hm p U V u v hU hV hmean
  have hUt := uniformListLaw_tail_lower p U u hU hu i
  have hVt := uniformListLaw_tail_lower p V v hV hv i.rev
  have hinter := finiteLaw_intersection_lower p (fun ω => u i ≤ U ω)
    (fun ω => v i.rev ≤ V ω)
  have hmono : p.real (fun ω => if u i ≤ U ω ∧ v i.rev ≤ V ω then 1 else 0) ≤
      p.real (fun ω => if 0 ≤ U ω + V ω then 1 else 0) := by
    apply p.real_mono
    intro ω
    by_cases hboth : u i ≤ U ω ∧ v i.rev ≤ V ω
    · have hgood : 0 ≤ U ω + V ω := by linarith [hboth.1, hboth.2]
      simp [hboth, hgood]
    · simp only [hboth, ↓reduceIte]
      split_ifs <;> norm_num
  have hcard : (m - i.val) + (m - i.rev.val) = m + 1 := by
    simp only [Fin.val_rev]
    have := i.isLt
    omega
  have hmreal : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have htotal : (m : ℝ)⁻¹ * ((m - i.val : ℕ) : ℝ) +
      (m : ℝ)⁻¹ * ((m - i.rev.val : ℕ) : ℝ) - 1 = (m : ℝ)⁻¹ := by
    rw [← mul_add, ← Nat.cast_add, hcard, Nat.cast_add, Nat.cast_one, mul_add,
      inv_mul_cancel₀ hmreal, mul_one]
    ring
  linarith

/-- Paper: e:ordered. The full ordered-list lemma, for arbitrary lists and
arbitrary coupling. Repetitions are allowed and no independence is assumed. -/
theorem orderedLists_nonneg_probability {m : ℕ} (hm : 0 < m)
    (p : FiniteLaw Ω) (U V : Ω → ℝ) (u v : Fin m → ℝ)
    (hU : HasUniformListLaw p U u) (hV : HasUniformListLaw p V v)
    (hmean : 0 ≤ p.real (fun ω => U ω + V ω)) :
    (m : ℝ)⁻¹ ≤ p.real (fun ω => if 0 ≤ U ω + V ω then 1 else 0) := by
  exact orderedList_nonneg_probability_of_monotone hm p U V
    (u ∘ Tuple.sort u) (v ∘ Tuple.sort v) (Tuple.monotone_sort u) (Tuple.monotone_sort v)
    (uniformListLaw_permute p U u hU (Tuple.sort u))
    (uniformListLaw_permute p V v hV (Tuple.sort v)) hmean

end GelfondSarnak.Spectral
