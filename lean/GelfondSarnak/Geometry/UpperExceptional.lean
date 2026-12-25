module

public import GelfondSarnak.Geometry.UpperPairPhase
public import GelfondSarnak.Geometry.GridScales

@[expose] public section

/-! # One original exceptional set for all upper mixed tests -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Filter Classical

/-- Paper: b:mb-upper. All structural and frequency test choices, before inspecting any multiplier.
-/
abbrev UpperTestIndex (ι : Type*) (heightCap : ℕ) (cutoff : ℝ) :=
  (Bool × ι × Fin (heightCap + 1)) × ↥(frequencyWindow cutoff) × ↥(frequencyWindow cutoff)

/-- Paper: b:mb-upper. The root-test data contain no local interval origin. -/
structure UpperTestSystem (ι : Type*) where
  degree : ℕ
  returnModulus : ℕ
  targetModulus : ℕ
  radix : ι → ℕ
  lowerHeight : ι → ℕ
  leading : ℝ

/-- Paper: b:mb-upper. One actual upper test fails only when its height and nonzero target frequency
are admissible. -/
def upperTestEvent {ι : Type*} (system : UpperTestSystem ι) {heightCap : ℕ} {cutoff : ℝ}
    (test : UpperTestIndex ι heightCap cutoff) (radius first second : ℝ) : Prop :=
  system.lowerHeight test.1.2.1 ≤ test.1.2.2.val ∧ test.2.2.val ≠ 0 ∧
    circleNorm (typeIIRootPhase system.degree system.returnModulus
      (system.radix test.1.2.1 ^ test.1.2.2.val) system.targetModulus system.leading
      test.1.1 test.2.1.val test.2.2.val first second) < radius

/-- Paper: b:mb-upper. A single exceptional set is chosen simultaneously for all upper tests. -/
def upperFailure {ι : Type*} (system : UpperTestSystem ι) (heightCap : ℕ)
    (cutoff radius first second : ℝ) : Prop :=
  ∃ test : UpperTestIndex ι heightCap cutoff, upperTestEvent system test radius first second

/-- Paper: b:mb-upper. Outside the exceptional set every original test in the height and frequency
ranges succeeds. -/
theorem upperFailure_complement {ι : Type*} (system : UpperTestSystem ι)
    {heightCap : ℕ} {cutoff radius first second : ℝ} (hcutoff : 0 ≤ cutoff)
    (hgood : ¬ upperFailure system heightCap cutoff radius first second)
    (referenceGroup : Bool) (i : ι) (h : ℕ) (hh : h ≤ heightCap)
    (hlower : system.lowerHeight i ≤ h) (u v : ℤ) (hv : v ≠ 0)
    (hu : |(u : ℝ)| ≤ cutoff) (hvbound : |(v : ℝ)| ≤ cutoff) :
    radius ≤ circleNorm (typeIIRootPhase system.degree system.returnModulus
      (system.radix i ^ h) system.targetModulus system.leading referenceGroup u v first second) := by
  by_contra h
  apply hgood
  refine ⟨((referenceGroup, i, ⟨_, by omega⟩),
    ⟨u, (mem_frequencyWindow hcutoff u).2 hu⟩,
    ⟨v, (mem_frequencyWindow hcutoff v).2 hvbound⟩), hlower, hv, ?_⟩
  exact lt_of_not_ge h

/-- Paper: b:mb-upper. The frequency and height union costs only the explicit constant
`126 t (H+1)`. -/
theorem upper_failure_mass_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (system : UpperTestSystem ι) (outer : FiniteLaw κ) (first : κ → ℝ)
    (heightCap : ℕ) {N nu : ℝ} (hN : 1 ≤ N) (hnu : 0 ≤ nu)
    (origin : ℤ) {L : ℕ} (hL : 0 < L)
    (hcount : ∀ (referenceGroup : Bool) (i : ι) (h : ℕ) (u v : ℤ) (m : ℝ),
      h ≤ heightCap → system.lowerHeight i ≤ h → v ≠ 0 →
      |(u : ℝ)| ≤ N ^ nu → |(v : ℝ)| ≤ N ^ nu →
      ((Finset.univ.filter (fun n : Fin L => circleNorm
        (typeIIRootPhase system.degree system.returnModulus (system.radix i ^ h)
          system.targetModulus system.leading referenceGroup u v m (((origin + (n.val : ℤ) : ℤ) : ℝ))) <
            N ^ (-(1 / 2 : ℝ)))).card : ℝ) / L ≤ 7 * N ^ (-5 * nu)) :
    letI : NeZero L := ⟨hL.ne'⟩
    (outer.prod (FiniteLaw.uniform (Fin L))).real
      (fun z => if upperFailure system heightCap (N ^ nu) (N ^ (-(1 / 2 : ℝ)))
        (first z.1) (((origin + (z.2.val : ℤ) : ℤ) : ℝ)) then 1 else 0) ≤
          126 * (Fintype.card ι : ℝ) * (heightCap + 1 : ℕ) * N ^ (-3 * nu) := by
  letI : NeZero L := ⟨hL.ne'⟩
  have hNpos := zero_lt_one.trans_le hN
  have hB : 1 ≤ N ^ nu := Real.one_le_rpow hN hnu
  let K : ℝ := 18 * (Fintype.card ι : ℝ) * (heightCap + 1 : ℕ)
  have hcard : (Fintype.card (UpperTestIndex ι heightCap (N ^ nu)) : ℝ) ≤ K * N ^ (2 * nu) := by
    have h := test_index_card_le (ι := Bool × ι × Fin (heightCap + 1)) hB
    have hp : (N ^ nu) ^ 2 = N ^ (2 * nu) := by
      rw [Parameters.rpow_nat_power hNpos.le]
      congr 1
      norm_num
      ring
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, hp] at h
    dsimp only [UpperTestIndex]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    convert h using 1 <;> dsimp only [K] <;> ring
  have hcount' (a : κ) (j : UpperTestIndex ι heightCap (N ^ nu)) :
      ((Finset.univ.filter (fun n : Fin L => upperTestEvent system j (N ^ (-(1 / 2 : ℝ)))
        (first a) (((origin + (n.val : ℤ) : ℤ) : ℝ)))).card : ℝ) / L ≤ 7 * N ^ (-5 * nu) := by
    by_cases hj : system.lowerHeight j.1.2.1 ≤ j.1.2.2.val ∧ j.2.2.val ≠ 0
    · have h := hcount j.1.1 j.1.2.1 j.1.2.2.val j.2.1.val j.2.2.val (first a)
        (by omega) hj.1 hj.2
        ((mem_frequencyWindow (zero_le_one.trans hB) _).1 j.2.1.property)
        ((mem_frequencyWindow (zero_le_one.trans hB) _).1 j.2.2.property)
      have heq : Finset.univ.filter (fun n : Fin L =>
          upperTestEvent system j (N ^ (-(1 / 2 : ℝ))) (first a)
            (((origin + (n.val : ℤ) : ℤ) : ℝ))) =
          Finset.univ.filter (fun n : Fin L => circleNorm
            (typeIIRootPhase system.degree system.returnModulus
              (system.radix j.1.2.1 ^ j.1.2.2.val) system.targetModulus system.leading
              j.1.1 j.2.1.val j.2.2.val (first a) (((origin + (n.val : ℤ) : ℤ) : ℝ))) <
                N ^ (-(1 / 2 : ℝ))) := by
        apply Finset.filter_congr
        intro n hnmem
        change (_ ∧ _ ∧ _) ↔ _
        exact ⟨fun hn => hn.2.2, fun hn => ⟨hj.1, hj.2, hn⟩⟩
      rw [heq]
      exact h
    · have hfalse : ∀ n : Fin L, ¬ upperTestEvent system j (N ^ (-(1 / 2 : ℝ)))
          (first a) (((origin + (n.val : ℤ) : ℤ) : ℝ)) := by
        intro n hn
        exact hj ⟨hn.1, hn.2.1⟩
      simp only [Finset.filter_eq_empty_iff.mpr (fun n _ => hfalse n), Finset.card_empty,
        Nat.cast_zero, zero_div]
      positivity
  have h := paired_test_union_count outer hL hNpos
    (fun j a n => upperTestEvent system j (N ^ (-(1 / 2 : ℝ))) (first a)
      (((origin + (n.val : ℤ) : ℤ) : ℝ))) hcard hcount'
  convert h using 1 <;> dsimp only [upperFailure, K] <;> ring

/-- Paper: b:mb-upper. The system built from the actual common-polynomial moduli. -/
def paperUpperSystem {ι : Type*} (q k : ι → ℕ) (star : ι) (s p : ℕ) (N A : ℝ) : UpperTestSystem ι where
  degree := s
  returnModulus := p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p))
  targetModulus := selectedTargetModulus (q star) (k star) N
    (testAlpha s (primeProportion (q star) p)) (degreeConstant s)
  radix i := q i ^ k i
  lowerHeight i := ceilingHeight (q i ^ k i) N
    (bottomExponent star s (testRho s (primeProportion (q star) p))
      (testAlpha s (primeProportion (q star) p)) (degreeConstant s) i)
  leading := A

/-- Paper: b:mb-upper. All actual upper tests fail on at most `O(N^(-3ν))` of the original
multiplier pairs. The exceptional set is defined without a local interval origin. -/
theorem eventual_typeII_upper_failure {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (star : ι)
    (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star))
    {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hpdvd : p ∣ q star) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ (k : ι → ℕ) (epsilon : ℝ),
      (∀ i, 0 < k i) → epsilon ≤ 1 / 1000 →
      epsilon ≤ testOmega s (primeProportion (q star) p) (baseSeparation q star) ^ 4 →
      (∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon) →
      A ≤ N ^ (testOmega s (primeProportion (q star) p) (baseSeparation q star) ^ 4) →
      ∀ (heightCap : ℕ) (outer : FiniteLaw κ) (first : κ → ℝ) (origin : ℤ) (L : ℕ) (hL : 0 < L),
      N ^ (5000 * modulusConstant (Fintype.card ι) s) ≤ L →
      letI : NeZero L := ⟨hL.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin L))).real
        (fun z => if upperFailure (paperUpperSystem q k star s p N A) heightCap
          (N ^ testNu s (primeProportion (q star) p) (baseSeparation q star))
          (N ^ (-(1 / 2 : ℝ))) (first z.1) (((origin + (z.2.val : ℤ) : ℤ) : ℝ)) then 1 else 0) ≤
            126 * (Fintype.card ι : ℝ) * (heightCap + 1 : ℕ) *
              N ^ (-3 * testNu s (primeProportion (q star) p) (baseSeparation q star)) := by
  have hlambda := primeProportion_pos (hq star) hp hpdvd
  have hsep := baseSeparation_pos q hq star hindep
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventual_typeII_single_failure q hq star hindep hs hp hpdvd hA] with N hN hsingle
  intro k epsilon hk heps hepsomega hgrid hAscale heightCap outer first origin L hL hlength
  letI : NeZero L := ⟨hL.ne'⟩
  apply upper_failure_mass_bound _ outer first heightCap hN (testNu_bounds hs hlambda hsep).1.le origin hL
  intro referenceGroup i h u v m hh hlower hv hu hvbound
  exact hsingle k epsilon hk heps hepsomega hgrid hAscale i h u v referenceGroup m origin L
    hlower hv hu hvbound hlength

end GelfondSarnak.TestGeometry
