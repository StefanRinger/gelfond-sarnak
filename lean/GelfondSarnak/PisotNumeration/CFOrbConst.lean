import GelfondSarnak.PisotNumeration.CFOrbDensity
import GelfondSarnak.PisotNumeration.CAperPhase
import GelfondSarnak.PisotNumeration.CCharDyadic
import GelfondSarnak.GRH.PolynomialHigherMinorArcs
import GelfondSarnak.GRH.Exponents
import Mathlib.Analysis.Polynomial.Basic

/-!
# The value set, the leading coefficient, and constant `P`

Paper, proof of Theorem `c:finite-state-orbit`: "A constant `P` is immediate from Theorem
`a:polynomial-twist` for the quantitative assertion, and from mean zero on progressions for the
qualitative one. Otherwise `P` has positive leading coefficient."

* `cfOrbVals`, `cfOrb_creadSeq_mem`, `cfOrb_closure_vals`: the sequence `a = creadSeq …` and
  every point of `X_a` take values in a fixed finite set;
* `cfOrb_leading_pos`: a nonconstant `P` nonnegative on positive integers has positive leading
  coefficient;
* `cfOrb_twist_cut`: Theorem `a:polynomial-twist` (from `GRHDirichlet`) in the cut convention;
* `cfOrb_const_power`, `cfOrb_const_qual`: the two assertions of `c:finite-state-orbit` for
  constant `P`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-! ### The finite value set -/

section Vals

variable {q : ℕ} {S : Type} [Fintype S]

/-- The finite set of values of the reading: the outputs and the prescribed value at zero. -/
def cfOrbVals (A : Automaton (q + 1) S) (o : S → ℂ) (z : Option ℂ) : Finset ℂ :=
  insert (z.getD (o A.initial)) (Finset.univ.image o)

theorem cfOrb_creadOutput_mem (A : Automaton (q + 1) S) (o : S → ℂ) (dir : CReadDir)
    (z : Option ℂ) (w : List (Fin (q + 1))) : creadOutput A o dir z w ∈ cfOrbVals A o z := by
  unfold creadOutput cfOrbVals
  split_ifs
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem cfOrb_creadSeq_mem (β c : ℝ) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) (v : ℕ) : creadSeq β c A o dir z v ∈ cfOrbVals A o z :=
  cfOrb_creadOutput_mem A o dir z _

theorem cfOrb_creadSeq_finite (β c : ℝ) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) : (Set.range (creadSeq β c A o dir z)).Finite :=
  (cfOrbVals A o z).finite_toSet.subset fun _ ⟨v, hv⟩ => hv ▸ cfOrb_creadSeq_mem β c A o dir z v

theorem cfOrb_closure_vals (β c : ℝ) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) {x : ℕ → ℂ}
    (hx : x ∈ cfOrbClosure (creadSeq β c A o dir z)) (i : ℕ) : x i ∈ cfOrbVals A o z := by
  obtain ⟨v, hv⟩ := cfOrb_mem_range (cfOrb_creadSeq_finite β c A o dir z) hx i
  rw [← hv]
  exact cfOrb_creadSeq_mem β c A o dir z v

end Vals

/-! ### The leading coefficient -/

/-- Paper, c:finite-state-orbit: a nonconstant polynomial that is nonnegative on the positive
integers has positive leading coefficient. -/
theorem cfOrb_leading_pos {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) : 0 < P.leadingCoeff := by
  by_contra hneg
  push Not at hneg
  have hdeg' : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have ht := (P.tendsto_atBot_of_leadingCoeff_nonpos hdeg' hneg).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_atBot (0 : ℚ)))
  have h1 := hN (N + 1) (by omega)
  have h2 := hnn (N + 1) (by omega)
  simp only [Function.comp] at h1
  push_cast at h1 h2
  linarith

/-- For `n ≥ 1` the value `P(n)` of a polynomial nonnegative on positive integers is the natural
number `(intEval P n).toNat`. -/
theorem cfOrb_intEval_nonneg {P : Polynomial ℚ} (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ intEval P n :=
  Int.floor_nonneg.mpr (hnn n hn)

/-! ### Theorem `a:polynomial-twist` on progression cuts -/

theorem cfOrb_cut_lower_one (cut : ProgressionCut) (N : ℕ) :
    cut.indices N = ({ cut with lower := max cut.lower 1 } : ProgressionCut).indices N := by
  classical
  ext n
  simp only [ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc, max_le_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, by exact_mod_cast h1⟩, h4, h5⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩, h4, h5⟩
    exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

/-- Paper: a:polynomial-twist (under `GRHDirichlet`), in the cut convention: uniformly for
`X ≥ 2`, `u ∈ {μ, λ}`, intervals and progressions in `[1, X]` and real polynomials of degree
`≤ k`, `|∑_{n ∈ I ∩ 𝒫} u(n) e(Q₀(n))| ≤ C X^{1−η_k}`. -/
theorem cfOrb_twist_cut (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X → ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ))‖ ≤
          C * X ^ (1 - GRH.polynomialExponent k) := by
  classical
  obtain ⟨C, hC, hest⟩ := GRH.grh_polynomialTwistEstimate_all_degrees hGRH k
  refine ⟨C, hC, fun X hX u hu cut hcut Q₀ hQ₀ => ?_⟩
  set cut' : ProgressionCut := { cut with lower := max cut.lower 1 } with hcut'
  rw [cfOrb_cut_lower_one cut ⌊X⌋₊,
    cchar_cut_indices cut' (le_max_right _ _) (by simpa [hcut'] using hcut)]
  have hN : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hlow : 1 ≤ ⌈cut'.lower⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have := Nat.ceil_eq_zero.mp h0
    have : (1 : ℝ) ≤ cut'.lower := le_max_right _ _
    linarith
  have hup : ⌊cut'.upper⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by simpa [hcut'] using hcut)
  have h := hest ⌊X⌋₊ hN Q₀ hQ₀ cut'.modulus cut'.modulus_pos (cut'.residue : ZMod cut'.modulus)
    ⌈cut'.lower⌉₊ ⌊cut'.upper⌋₊ hlow hup u hu
  unfold GRH.polynomialProgressionSum at h
  simp_rw [eR_eq_e]
  convert h.trans ?_ using 2
  have hX0 : 0 ≤ X := by linarith
  have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  have hexp : 0 ≤ 1 - GRH.polynomialExponent k := by
    linarith [GRH.polynomialExponent_lt_half k]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNX hexp) hC.le

/-! ### Constant `P` -/

variable {S : Type} [Fintype S] [DecidableEq S]

/-- For a constant polynomial the shift `T^{P(n)}` does not depend on `n`. -/
theorem cfOrb_intEval_const {P : Polynomial ℚ} (hP : P.natDegree = 0) (n : ℕ) :
    intEval P n = intEval P 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hP]
  simp [intEval]

/-- Paper, c:finite-state-orbit, constant `P`, quantitative part: Theorem
`a:polynomial-twist`. -/
theorem cfOrb_const_power (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (β c : ℝ) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir) (z : Option ℂ)
    {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {P : Polynomial ℚ} (hP : P.natDegree = 0) (k : ℕ) :
    ∃ η C : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure (creadSeq β c A o dir z),
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)‖ ≤ C * X ^ (1 - η) := by
  obtain ⟨C, hC, htw⟩ := cfOrb_twist_cut hGRH k
  set V := cfOrbVals A o z
  set B := cfOrbTruncBound Φ V
  refine ⟨GRH.polynomialExponent k, C * B, GRH.polynomialExponent_pos k,
    fun X hX x hx u hu cut hcut Q₀ hQ₀ => ?_⟩
  have hxV : ∀ i, cfOrbShift (intEval P 0).toNat x i ∈ V := fun i =>
    cfOrb_closure_vals β c A o dir z hx _
  have hκ : ‖cfOrbCyl Φ (cfOrbShift (intEval P 0).toNat x)‖ ≤ B := by
    rw [← cfOrb_cyl_trunc Φ hxV]
    exact cfOrb_trunc_le Φ V _
  simp_rw [cfOrb_intEval_const hP]
  rw [← Finset.sum_mul, norm_mul]
  calc _ ≤ C * X ^ (1 - GRH.polynomialExponent k) * B :=
        mul_le_mul (htw X hX u hu cut hcut Q₀ hQ₀) hκ (norm_nonneg _)
          (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _))
    _ = C * B * X ^ (1 - GRH.polynomialExponent k) := by ring

/-- Paper, c:finite-state-orbit, constant `P`, qualitative part: mean zero on progressions
(with `Q = 0` in `ccost:aperiodic-phase`). -/
theorem cfOrb_const_qual (β c : ℝ) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir)
    (z : Option ℂ) {P : Polynomial ℚ} (hP : P.natDegree = 0) {u : ℕ → ℂ}
    (hu : Morphic.CoprimeMultiplicative u) (hap : Morphic.ProgressionAperiodic u)
    {F : (ℕ → ℂ) → ℂ} (hF : ContinuousOn F (cfOrbClosure (creadSeq β c A o dir z)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cfOrbClosure (creadSeq β c A o dir z),
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * F (cfOrbShift (intEval P n).toNat x)‖ ≤ ε * X := by
  set K := cfOrbClosure (creadSeq β c A o dir z)
  obtain ⟨B, hB⟩ := (cfOrb_isCompact (cfOrb_creadSeq_finite β c A o dir z)).exists_bound_of_continuousOn hF
  set B' := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev := caper_aperiodic_phase hu hap 0 (ε / B') (div_pos hε hB')
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀ + 1, fun X hX x hx m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX0 : 0 ≤ X := by linarith [show (0 : ℝ) ≤ N₀ from Nat.cast_nonneg _]
  have hN : N₀ ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
  have hm₂' : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
  have hs := hN₀ ⌊X⌋₊ hN m₁ m₂ hm₁ hm₂'
  simp only [Polynomial.eval_zero, eR, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hs
  simp_rw [cfOrb_intEval_const hP]
  rw [← Finset.sum_mul, norm_mul]
  have hFx : ‖F (cfOrbShift (intEval P 0).toNat x)‖ ≤ B' :=
    (hB _ (cfOrb_shift_mem hx _)).trans (le_max_left _ _)
  have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  calc _ ≤ ε / B' * ⌊X⌋₊ * B' := mul_le_mul hs hFx (norm_nonneg _) (by positivity)
    _ = ε * ⌊X⌋₊ := by field_simp
    _ ≤ ε * X := mul_le_mul_of_nonneg_left hNX hε.le

end GelfondSarnak.PisotNumeration
