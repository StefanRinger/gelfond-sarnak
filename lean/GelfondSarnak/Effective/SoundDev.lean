import GelfondSarnak.SpectralGap.BinDeviation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Simultaneous lacunary deviations with explicit constants

Paper: e:effective. The deviation bound of `BinDeviation` with an explicit rate, for finitely many
frequency families along arithmetic progressions of times, all start times and all lengths.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace BinCharacterBase

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {Γ : Type*} [AddCommGroup Γ] (B : BinCharacterBase μ Γ)
variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

/-- Paper: e:effective. Deviation of one lacunary partial sum with an explicit rate. -/
theorem effS_measure_le (U ν s : ℝ) (hU : 0 < U) (hs : 0 < s) (hs1 : s * U ≤ 1)
    (hs2 : s * U ^ 2 ≤ ν / 2) (c : ℂ) (n : ℕ → Γ) (ℓ : Γ →+ ℝ) (hc : ‖c‖ ≤ U)
    (h : ∀ m, (∑ r ∈ Finset.range m, |ℓ (n r)|) < |ℓ (n m)|) (m K : ℕ) (hmK : m ≤ K) :
    μ.real {x | ν * K ≤ ∑ r ∈ Finset.range m, B.term c (n r) x} ≤
      Real.exp (-(s * ν / 2) * K) := by
  have hcont : Continuous (fun x => ∑ r ∈ Finset.range m, B.term c (n r) x) :=
    continuous_finsetSum _ (fun r _ => B.continuous_term c (n r))
  have hm := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ)
    (X := fun x => ∑ r ∈ Finset.range m, B.term c (n r) x) (ν * K) hs.le
    (integrable_cont μ (Real.continuous_exp.comp (continuous_const.mul hcont)))
  refine hm.trans ?_
  have hmgf : ProbabilityTheory.mgf (fun x => ∑ r ∈ Finset.range m, B.term c (n r) x) μ s ≤
      Real.exp ((s * U) ^ 2 * m) := B.integral_exp_le c n ℓ h U s hs.le hc hs1 m
  refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hK : (m : ℝ) ≤ K := by exact_mod_cast hmK
  have h1 : (s * U) ^ 2 * m ≤ s * (ν / 2) * K := by
    calc (s * U) ^ 2 * m ≤ (s * U) ^ 2 * K := by gcongr
      _ = s * (s * U ^ 2) * K := by ring
      _ ≤ s * (ν / 2) * K := by gcongr
  linarith

/-- Paper: e:effective. One exceptional set for finitely many frequency families, all start
times and all lengths. -/
theorem effS_simultaneous {ι : Type*} (P : Finset ι) (c : ι → ℂ) (n : ι → ℕ → Γ) (n₀ G : ℕ)
    (h : ∀ p ∈ P, ∃ ℓ : Γ →+ ℝ, ∀ t, n₀ ≤ t →
      0 < |ℓ (n p t)| ∧ 3 * |ℓ (n p t)| ≤ |ℓ (n p (t + G))|)
    (U ν s : ℝ) (hU : 0 < U) (hs : 0 < s) (hs1 : s * U ≤ 1) (hs2 : s * U ^ 2 ≤ ν / 2)
    (hc : ∀ p ∈ P, ‖c p‖ ≤ U) (K : ℕ) :
    ∃ E : Set X, MeasurableSet E ∧
      μ.real E ≤ P.card * ((K : ℝ) + 1) ^ 2 * Real.exp (-(s * ν / 2) * K) ∧
      ∀ x ∉ E, ∀ p ∈ P, ∀ t l : ℕ, n₀ ≤ t → t ≤ K → l ≤ K →
        ∑ r ∈ Finset.range l, B.term (c p) (n p (t + G * r)) x ≤ ν * K := by
  classical
  let F : ι × ℕ × ℕ → Set X := fun q =>
    {x | n₀ ≤ q.2.1 ∧ ν * K ≤ ∑ r ∈ Finset.range q.2.2, B.term (c q.1) (n q.1 (q.2.1 + G * r)) x}
  let I : Finset (ι × ℕ × ℕ) := P ×ˢ (Finset.range (K + 1) ×ˢ Finset.range (K + 1))
  refine ⟨⋃ q ∈ I, F q, ?_, ?_, ?_⟩
  · apply Finset.measurableSet_biUnion
    intro q _
    refine MeasurableSet.inter (MeasurableSet.const _) ?_
    exact (isClosed_le continuous_const
      (continuous_finsetSum _ (fun r _ => B.continuous_term _ _))).measurableSet
  · have hF : ∀ q ∈ I, μ.real (F q) ≤ Real.exp (-(s * ν / 2) * K) := by
      rintro ⟨p, t, m⟩ hq
      simp only [I, Finset.mem_product, Finset.mem_range] at hq
      obtain ⟨hp, ht, hm⟩ := hq
      by_cases hn : n₀ ≤ t
      · obtain ⟨ℓ, hℓ⟩ := h p hp
        refine (measureReal_mono (fun x hx => hx.2)).trans
          (B.effS_measure_le U ν s hU hs hs1 hs2 (c p) (fun r => n p (t + G * r)) ℓ (hc p hp) ?_ m K
            (by omega))
        intro m
        refine (lacunary_sum_lt (fun r => |ℓ (n p (t + G * r))|) (hℓ _ (by simpa using hn)).1
          (fun r => ?_) m).2
        have := (hℓ (t + G * r) (by omega)).2
        rwa [show t + G * (r + 1) = t + G * r + G by ring]
      · have : F (p, t, m) = ∅ := by
          ext x; simp only [F, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun hx => hn hx.1
        rw [this, measureReal_empty]
        exact (Real.exp_pos _).le
    calc μ.real (⋃ q ∈ I, F q) ≤ ∑ q ∈ I, μ.real (F q) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ I, Real.exp (-(s * ν / 2) * K) := Finset.sum_le_sum hF
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [I, Finset.card_product, Finset.card_range]
        push_cast; ring
  · intro x hx p hp t l h1 h2 h3
    by_contra hcon
    apply hx
    simp only [Set.mem_iUnion]
    refine ⟨(p, t, l), ?_, h1, (not_le.mp hcon).le⟩
    simp only [I, Finset.mem_product, Finset.mem_range]
    exact ⟨hp, by omega, by omega⟩

end BinCharacterBase

/-- Paper: e:effective. Absorption of the number of events with an explicit constant. -/
theorem effS_absorb (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (K : ℕ) :
    ((K : ℝ) + 1) ^ 2 * Real.exp (-(2 * r) * K) ≤ 6 / r ^ 2 * Real.exp (-r * K) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := r * (K + 1)) (by positivity)
  have h3 : Real.exp r ≤ 3 := by
    have := Real.exp_one_lt_three
    have := Real.exp_le_exp.mpr hr1
    linarith
  have h2 : (r * (K + 1)) ^ 2 / 2 ≤ 3 * Real.exp (r * K) := by
    have h0 : 0 ≤ r * ((K : ℝ) + 1) := by positivity
    calc (r * ((K : ℝ) + 1)) ^ 2 / 2 ≤ Real.exp (r * (K + 1)) := by linarith
      _ = Real.exp r * Real.exp (r * K) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr
  calc ((K : ℝ) + 1) ^ 2 * Real.exp (-(2 * r) * K)
      = 2 / r ^ 2 * ((r * (K + 1)) ^ 2 / 2) * Real.exp (-(2 * r) * K) := by field_simp
    _ ≤ 2 / r ^ 2 * (3 * Real.exp (r * K)) * Real.exp (-(2 * r) * K) := by gcongr
    _ = 6 / r ^ 2 * (Real.exp (r * K) * Real.exp (-(2 * r) * K)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- Splitting of a sum over consecutive blocks into residue classes. -/
theorem effS_residues (g : ℕ) (hg : 1 ≤ g) (q : ℕ) : ∃ L : ℕ → ℕ, (∀ ρ, L ρ ≤ q) ∧
    (∀ ρ < g, L ρ ≠ 0 → ρ < q) ∧ ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range q, f j =
      ∑ ρ ∈ Finset.range g, ∑ l ∈ Finset.range (L ρ), f (ρ + g * l) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.lt_or_ge q g with hq | hq
    · refine ⟨fun ρ => if ρ < q then 1 else 0, fun ρ => ?_, fun ρ _ h => ?_, fun f => ?_⟩
      · dsimp only; split_ifs <;> omega
      · by_contra hc; simp [hc] at h
      · have h1 : ∀ ρ, ∑ l ∈ Finset.range (if ρ < q then 1 else 0), f (ρ + g * l) =
            if ρ < q then f ρ else 0 := fun ρ => by split_ifs <;> simp
        simp_rw [h1]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp only [Finset.mem_range, Finset.mem_filter]; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
      obtain ⟨L, h1, h2, h3⟩ := ih m (by omega)
      refine ⟨fun ρ => L ρ + 1, fun ρ => by have := h1 ρ; dsimp only; omega, fun ρ hρ _ => by omega,
        fun f => ?_⟩
      rw [Finset.sum_range_add, h3 fun j => f (g + j), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_range_succ', add_comm]
      simp only [mul_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1; ring

end GelfondSarnak.Spectral
