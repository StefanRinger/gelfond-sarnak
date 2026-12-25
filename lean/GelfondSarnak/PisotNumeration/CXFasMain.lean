import GelfondSarnak.PisotNumeration.CXFasPower
import GelfondSarnak.PisotNumeration.CFOrbSplitQual
import GelfondSarnak.PisotNumeration.CXQudBridge
import GelfondSarnak.Pisot.ParamCount
import GelfondSarnak.PisotNumeration.CTermStatement
import GelfondSarnak.PisotNumeration.CAlgMatrix
import GelfondSarnak.PisotNumeration.CXTwoRange
import GelfondSarnak.PisotNumeration.MasterCCaseOne

/-!
# Theorem `c:full-automata` (master:C (ii), full-preperiod readings)

Paper, Appendix `pisot.tex`, Theorem `c:full-automata`: the continuous clause for Möbius and
Liouville, the quadratic-unit branch, and the assembly of `CXStmtPreTwo`.

## The continuous clause of `c:full-automata` for Möbius and Liouville

Paper, Appendix `pisot.tex`, Theorem `c:full-automata`: "For continuous `F` the normalized
untwisted sums tend uniformly to zero", with the proof's last paragraph: "Apply the concluding
argument of Theorem `c:residue-orbits`: uniformity in `b ≥ 0` gives all orbit points, then take
the sample limit before cylinder approximation." Theorem C (ii): "For general
full-preperiod readings, the continuous conclusion here is stated for Möbius and Liouville".

* `cxfas_qualML_of_power`: for a finitely-valued sequence `a`, the power clause
  `CXStmtOrbPower a` gives the qualitative clause `CXStmtOrbQualW cxstmtMLWeight a`: a continuous
  observable on the compact `X_a` is a uniform limit of cylinders (`cfOrb_cyl_approx`), and for
  each cylinder the power bound `C X^{1−η}` on intervals (modulus one, no twist) is `o(X)`.

## The quadratic-unit branch of `c:full-automata` (`d = 2`, `N_β = 1`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, paragraph "Quadratic units":
"The entry state is zero by Lemma `c:quadratic-finiteness`. This fixed automaton on genuine
nonnegative digits gives the full-word output, including sign labels. Theorem
`c:finite-state-orbit` applies".

For a nonintegral Pisot number with `d = 2` and `N_β = 1` (the complement of case (B)):

* `cxfasQuadData`: the quadratic-unit data `β² − aβ + σ = 0`, `σ = ±1`, of Section
  `c:quadratic-units` (`a = −c₁`, `σ = c₀` from the minimal polynomial `X² + c₁X + c₀`);
* `cxfas_entryState_zero`: the entry state `C(v)` of every integer `v ≥ 0` is zero
  (`c:quadratic-finiteness`);
* `cxfas_isQuad_of`: a full-preperiod reading in a quadratic unit (with a prescribed value at
  zero) is a complete finite quadratic-unit expansion reading (`CXStmtIsQuad`), so
  `cxqud_quadTwo_of_case1` applies.

## Assembly of Theorem `c:full-automata` (master:C (ii), full-preperiod readings)

Paper, Appendix `pisot.tex`, Theorem `c:full-automata` ("Complete preperiod"): for every
nonintegral Pisot number, a fixed automaton read in either direction on the complete word of `v`
from its highest digit through the first periodic entry, with the radix marker and the entry
state `C(v)` as a terminal symbol and a prescribed value at zero, has the cylinder power bound
for `u ∈ {μ, λ}` (Dirichlet GRH), and for continuous `F` the normalized untwisted sums with
`u ∈ {μ, λ}` tend uniformly to zero. This is `CXStmtPreTwo`

`cxfas_preTwo_of`: from Barge's weak finiteness, Dirichlet GRH, the Subspace input
`CSmallCoefficientsStatement` (through `c:negative-frequency`), the centred comparison
(c:full-centred) `CXFcmStatement` and the table law `CXFtbOrbitSum`.

* Case (B) `d ≥ 3` or `N_β > 1`: `cxfas_orbPower_caseB` (`CXFasPower.lean`).
* `d = 2`, `N_β = 1`: the reading is a complete finite quadratic-unit expansion reading
  (`cxfas_isQuad_of`), and case 1 of `c:finite-state-orbit` gives the power clause
  (`cxqud_quadTwo_of_case1`, `finiteStateOrbitCase1_holds`).
* The continuous clause for `μ` and `λ` from the power clause (`cxfas_qualML_of_power`).

Deviation from the paper: none in substance; in the quadratic branch the paper applies
c:finite-state-orbit "including its stronger qualitative assertion", while here (as in the
statement `CXStmtPreTwo`) only the Möbius and Liouville clause is concluded, from the power
clause.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

section Qual

open GelfondSarnak.Pisot GelfondSarnak.Targets Filter Topology

variable {a : ℕ → ℂ}

theorem cxfas_card_Icc_le {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) {X : ℝ} (hm₂ : (m₂ : ℝ) ≤ X) :
    ((Finset.Icc m₁ m₂).card : ℝ) ≤ X := by
  rw [Nat.card_Icc]
  have : m₂ + 1 - m₁ ≤ m₂ := by omega
  exact (Nat.cast_le.2 this).trans hm₂

/-- An `X^{1−η}` bound is eventually at most `δ X`. -/
theorem cxfas_rpow_small {η : ℝ} (hη : 0 < η) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → 0 < X → C * X ^ (1 - η) ≤ δ * X := by
  set C' := max C 1 with hC'def
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlim : Tendsto (fun X : ℝ => X ^ (-η)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hη
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1
    (hlim.eventually (ge_mem_nhds (show (0 : ℝ) < δ / C' by positivity)))
  refine ⟨X₁, fun X hX hX0 => ?_⟩
  have hr : X ^ (1 - η) = X * X ^ (-η) := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  have hp : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg hX0.le _
  have h1 := hX₁ X hX
  calc C * X ^ (1 - η) ≤ C' * X ^ (1 - η) := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    _ = X * (C' * X ^ (-η)) := by rw [hr]; ring
    _ ≤ X * (C' * (δ / C')) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC'.le) hX0.le
    _ = δ * X := by field_simp

/-- Paper: c:full-automata (continuous clause) and master:C (ii) ("For general full-preperiod
readings, the continuous conclusion here is stated for Möbius and Liouville"): for a
finitely-valued sequence, the power clause gives the qualitative clause for `u ∈ {μ, λ}` and
every observable continuous on `X_a`, by uniform cylinder approximation (sample limit first,
then approximation limit). -/
theorem cxfas_qualML_of_power (ha : (Set.range a).Finite) (hpow : CXStmtOrbPower a) :
    CXStmtOrbQualW cxstmtMLWeight a := by
  intro P hPi hnn u hu F hF ε hε
  obtain ⟨w, hw, rfl⟩ := hu
  obtain ⟨BF, hBF⟩ := (cfOrb_isCompact ha).exists_bound_of_continuousOn hF
  have hB0 : 0 ≤ max BF 0 := le_max_right _ _
  have hB : ∀ x ∈ cfOrbClosure a, ‖F x‖ ≤ max BF 0 :=
    fun x hx => (hBF x hx).trans (le_max_left _ _)
  obtain ⟨H, Φ, -, hΦ⟩ := cfOrb_cyl_approx ha hF hB hB0 (η := ε / 2) (by positivity)
  obtain ⟨η, C, hη, hpb⟩ := hpow H Φ P hPi hnn 0
  obtain ⟨X₁, hX₁⟩ := cxfas_rpow_small hη C (δ := ε / 2) (by positivity)
  refine ⟨max X₁ 2, fun X hX x hx m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hu1 : ∀ n, ‖(w.value n : ℂ)‖ ≤ 1 := cfOrb_signed_norm_le hw
  set idx := Finset.Icc m₁ m₂ with hidx
  have hsplit : ∑ n ∈ idx, (fun n => (w.value n : ℂ)) n * F (cfOrbShift (intEval P n).toNat x) =
      ∑ n ∈ idx, (w.value n : ℂ) * (F (cfOrbShift (intEval P n).toNat x) -
        cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)) +
      ∑ n ∈ idx, (w.value n : ℂ) * cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h1 : ‖∑ n ∈ idx, (w.value n : ℂ) * (F (cfOrbShift (intEval P n).toNat x) -
      cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x))‖ ≤ ε / 2 * X := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _n ∈ idx, (1 : ℝ) * (ε / 2) := Finset.sum_le_sum fun n _ => by
          rw [norm_mul]
          exact mul_le_mul (hu1 n) (hΦ _ (cfOrb_shift_mem hx _)) (norm_nonneg _) zero_le_one
      _ = idx.card * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ X * (ε / 2) :=
          mul_le_mul_of_nonneg_right (cxfas_card_Icc_le hm₁ hm₂) (by positivity)
      _ = ε / 2 * X := by ring
  have h2 : ‖∑ n ∈ idx, (w.value n : ℂ) * cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)‖ ≤
      ε / 2 * X := by
    have hb := hpb X hX2 x hx w hw (cfOrbIntervalCut m₁ m₂) hm₂ 0 (by simp)
    rw [cfOrb_intervalCut_indices hm₁ hm₂] at hb
    simp only [Polynomial.eval_zero, eR, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at hb
    exact hb.trans (hX₁ X ((le_max_left _ _).trans hX) hX0)
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 * X + ε / 2 * X := add_le_add h1 h2
    _ = ε * X := by ring

end Qual

section Quad

open GelfondSarnak.Pisot GelfondSarnak.Automata Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The minimal polynomial of a Pisot number of degree two: `β² + c₁β + c₀ = 0`. -/
theorem cxfas_minpoly_root (hd : dimP β = 2) :
    β ^ 2 + ((minpoly ℤ β).coeff 1 : ℝ) * β + ((minpoly ℤ β).coeff 0 : ℝ) = 0 := by
  have hint : IsIntegral ℤ β := Fact.out
  have hnd : (minpoly ℤ β).natDegree = 2 := by rw [← dimP_eq]; exact hd
  have hlead : (minpoly ℤ β).coeff 2 = 1 := by
    have := (minpoly.monic hint).coeff_natDegree
    rwa [hnd] at this
  have h0 := minpoly.aeval ℤ β
  rw [aeval_eq_sum_range, hnd, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hlead] at h0
  simp only [zsmul_eq_mul, pow_zero, mul_one, pow_one, one_smul] at h0
  linear_combination h0

variable (β) in
/-- Paper, Section `c:quadratic-units`: the quadratic-unit data of a nonintegral Pisot number
with `d = 2` and `N_β = 1`. -/
def cxfasQuadData (hP : IsPisot β) (hd : dimP β = 2) (hN : cTermNβ β = 1) : CQuadData where
  β := β
  a := -(minpoly ℤ β).coeff 1
  σ := (minpoly ℤ β).coeff 0
  hσ := by
    have h := Int.natAbs_eq_iff.1 hN
    simpa using h
  root := by
    have h := cxfas_minpoly_root hd
    push_cast
    linear_combination h
  one_lt := hP.2.1

/-- Paper: c:quadratic-finiteness ("The entry state is zero"): in a quadratic unit the entry
state of every integer `v ≥ 0` is zero. -/
theorem cxfas_entryState_zero (q : CQuadData) (v : ℕ) : ccharEntryState q.β (v : ℝ) = 0 := by
  unfold ccharEntryState
  rw [q.cxqud_entryIndex_eq v, ← cqRem_neg_eq q.one_lt (Nat.cast_nonneg v)]
  exact (q.cxqud_rem_zero_iff v _).2 fun i hi => q.cxqudDepth_spec v hi

/-- Paper, proof of c:full-automata, "Quadratic units": a full-preperiod reading in a
quadratic unit, with a prescribed value at zero, is a reading of the complete finite
quadratic-unit expansions (the entry state is zero, so the output table is fixed). -/
theorem cxfas_isQuad_of (q : CQuadData) {S : Type} [Fintype S] [DecidableEq S]
    (δ : Option (Fin (⌊q.β⌋₊ + 1)) → S → S) (s₀ : S) (dir : CReadDir) (o : S → ℝ → ℂ)
    (z : Option ℂ) : CXStmtIsQuad (cxstmtPrescribe (cxstmtPreSeq q.β δ s₀ dir o) z) := by
  refine ⟨q, S, inferInstance, inferInstance, δ, s₀, dir, fun s => o s 0, z, ?_⟩
  congr 1
  funext v
  unfold cxstmtPreSeq cxstmtQuadSeq
  rw [cxfas_entryState_zero]

/-- Outside case (B) a nonintegral Pisot number has `d = 2` and `N_β = 1`. -/
theorem cxfas_not_caseB (hP : IsPisot β) (hint : ∀ m : ℤ, β ≠ m)
    (hB : ¬ (3 ≤ dimP β ∨ 1 < cTermNβ β)) : dimP β = 2 ∧ cTermNβ β = 1 := by
  push Not at hB
  have h2 : 2 ≤ dimP β := two_le_dimP fun n h => hint n h.symm
  have hN : 0 < cTermNβ β := calgNβ_pos (by linarith [hP.2.1])
  exact ⟨by omega, by omega⟩

end Quad

section Main

open GelfondSarnak.Pisot

/-- Paper: c:full-automata, power clause, for every full-preperiod reading of master:C (ii)
(both cases: (B) `d ≥ 3` or `N_β > 1`, and quadratic units). -/
theorem cxfas_orbPower_of (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hS : CSmallCoefficientsStatement) (hCmp : CXFcmStatement) (hTab : CXFtbOrbitSum)
    {a : ℕ → ℂ} (ha : CXStmtIsPre a) : CXStmtOrbPower a := by
  have hfin := cxtwo_range_pre ha
  obtain ⟨β, hP, hint, S, i1, i2, δ, s₀, dir, o, z, rfl⟩ := ha
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  by_cases hB : 3 ≤ dimP β ∨ 1 < cTermNβ β
  · have h0 : CXFscIsFull β dir (cxstmtPreSeq β δ s₀ dir o) :=
      ⟨S, i1, i2, δ, s₀, o, cxfsc_preSeq_eq δ s₀ dir o⟩
    have hfull : CXFscIsFull β .highFirst (cxstmtPrescribe (cxstmtPreSeq β δ s₀ dir o) z) :=
      cxfsc_isFull_prescribe hP.2.1 h0 (z.getD (cxstmtPreSeq β δ s₀ dir o 0)) .highFirst
    exact cxfas_orbPower_caseB hW hGRH hS.2 hCmp hTab hP hint hB hfull hfin
  · obtain ⟨hd, hN⟩ := cxfas_not_caseB hP hint hB
    exact (cxqud_quadTwo_of_case1 (finiteStateOrbitCase1_holds hW hGRH)
      (finiteStateOrbitQualCase1_holds hW) _
      (cxfas_isQuad_of (cxfasQuadData β hP hd hN) δ s₀ dir o z)).1

/-- Paper: c:full-automata and master:C (ii), full-preperiod readings with the entry state as
a terminal symbol (`CXStmtPreTwo`): the cylinder power bound eq:main-pisot-orbit for
`u ∈ {μ, λ}`, and the continuous conclusion for Möbius and Liouville. Hypotheses: Barge's
weak finiteness, Dirichlet GRH, `CSmallCoefficientsStatement`, the centred comparison
`CXFcmStatement` (c:full-centred, proved as `cxfcm_comparison_holds`) and the table law
`CXFtbOrbitSum` (proved as `cxftbOrbitSum_holds`). -/
theorem cxfas_preTwo_of (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hS : CSmallCoefficientsStatement) (hCmp : CXFcmStatement) (hTab : CXFtbOrbitSum) :
    CXStmtPreTwo := fun _ ha =>
  have hpow := cxfas_orbPower_of hW hGRH hS hCmp hTab ha
  ⟨hpow, cxfas_qualML_of_power (cxtwo_range_pre ha) hpow⟩

end Main

end GelfondSarnak.PisotNumeration
