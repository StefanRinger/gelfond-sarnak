import GelfondSarnak.AutomaticOrbits.CompareClosing

/-!
# The closing of `b:fixed-dilation-correlation`

Paper, `appendices/integer-fixed.tex`, proof of Proposition `b:fixed-dilation-correlation`,
first sentences: "We work on `[1,X]` directly with intervals cut at all real roots of the input
arguments. This creates at most `O(1+st)` intervals where `t` is the base count."

This file contains the elementary part of the proof:

* `dil_sum_le_of_positive_blocks`: cutting a sum at the integer points next to the real roots of
  finitely many real polynomials of bounded degree; a bound on every subinterval on which all
  polynomials are nonnegative gives a bound on the whole interval, times `2 k s + 1`;
* the block statements `DilProductBlockStatement Case` and `DilScalarBlockStatement Case`: the
  bound `C X^{1−η}` for `X ≥ X₀` on intervals on which all input arguments are nonnegative, for
  polynomials in a class `Case`;
* the three cases of the paper (`DilSeparated`: two or more positive-degree terms, `s ≥ 2`;
  `DilPurePower`: a pure power plus a constant, `s ≥ 2`; `DilAffine`: `s = 1`) and
  `fixedDilationCorrelation_of_cases`, which assembles `FixedDilationCorrelationStatement` from
  the six block statements (three cases, product and scalar part).
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets

/-! ## Cutting at the roots of finitely many polynomials -/

/-- A family of propositions that does not change along consecutive integers of `[m, m']` is
constant on `[m, m']`. -/
theorem dil_constant_of_no_boundary {Pos : ℕ → Prop} {m m' : ℕ}
    (h : ∀ n, m ≤ n → n < m' → (Pos n ↔ Pos (n + 1))) :
    ∀ n, m ≤ n → n ≤ m' → (Pos n ↔ Pos m) := by
  intro n hmn hnm
  induction n, hmn using Nat.le_induction with
  | base => exact Iff.rfl
  | succ n hmn ih => exact (h n hmn (by omega)).symm.trans (ih (by omega))

/-- One positive or vanishing block. -/
theorem dil_block_of_constant {g : ℕ → ℂ} {Pos : ℕ → Prop}
    (hzero : ∀ n, ¬ Pos n → g n = 0) {E : ℝ} (hE : 0 ≤ E) {m m' : ℕ}
    (hconst : ∀ n, m ≤ n → n < m' → (Pos n ↔ Pos (n + 1)))
    (hblock : (∀ n ∈ Finset.Icc m m', Pos n) → ‖∑ n ∈ Finset.Icc m m', g n‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc m m', g n‖ ≤ E := by
  by_cases hPm : Pos m
  · exact hblock (fun n hn => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      exact (dil_constant_of_no_boundary hconst n h1 h2).mpr hPm)
  · have hsum : ∑ n ∈ Finset.Icc m m', g n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      exact hzero n (fun hPn => hPm ((dil_constant_of_no_boundary hconst n h1 h2).mp hPn))
    rw [hsum, norm_zero]; exact hE

/-- Paper: `integer-fixed.tex`, "intervals cut at all real roots of the input arguments".
Abstract form: if every boundary point `n ∈ [m, hi)` of the positivity set (`Pos n` and
`Pos (n+1)` differ) lies in a finite set `C` with at most `K` elements, the summand vanishes off
`Pos`, and every positive subinterval of `[lo, hi]` has a sum of norm at most `E`, then the sum
over `[m, hi]` has norm at most `(K + 1) E`. -/
theorem dil_sum_le_of_cut_points {g : ℕ → ℂ} {Pos : ℕ → Prop}
    (hzero : ∀ n, ¬ Pos n → g n = 0) {E : ℝ} (hE : 0 ≤ E) (lo hi : ℕ)
    (hblock : ∀ a b, lo ≤ a → b ≤ hi → (∀ n ∈ Finset.Icc a b, Pos n) →
      ‖∑ n ∈ Finset.Icc a b, g n‖ ≤ E) :
    ∀ (K : ℕ) (C : Finset ℕ), C.card ≤ K → ∀ m, lo ≤ m →
      (∀ n, m ≤ n → n < hi → ¬ (Pos n ↔ Pos (n + 1)) → n ∈ C) →
      ‖∑ n ∈ Finset.Icc m hi, g n‖ ≤ ((K : ℝ) + 1) * E := by
  intro K
  induction K with
  | zero =>
    intro C hC m hm hbd
    have hCe : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hC)
    have hconst : ∀ n, m ≤ n → n < hi → (Pos n ↔ Pos (n + 1)) := by
      intro n h1 h2
      by_contra hn
      have := hbd n h1 h2 hn
      simp [hCe] at this
    have := dil_block_of_constant hzero hE hconst (hblock m hi hm le_rfl)
    simpa using this
  | succ K ih =>
    intro C hC m hm hbd
    by_cases hex : ∃ n, m ≤ n ∧ n < hi ∧ ¬ (Pos n ↔ Pos (n + 1))
    · let n₀ := Nat.find hex
      have hn₀ : m ≤ n₀ ∧ n₀ < hi ∧ ¬ (Pos n₀ ↔ Pos (n₀ + 1)) := Nat.find_spec hex
      have hmin : ∀ n, n < n₀ → ¬ (m ≤ n ∧ n < hi ∧ ¬ (Pos n ↔ Pos (n + 1))) :=
        fun n hn => Nat.find_min hex hn
      have hn₀C : n₀ ∈ C := hbd n₀ hn₀.1 hn₀.2.1 hn₀.2.2
      have hsplit : ∑ n ∈ Finset.Icc m hi, g n =
          ∑ n ∈ Finset.Icc m n₀, g n + ∑ n ∈ Finset.Icc (n₀ + 1) hi, g n := by
        have h1 : Finset.Icc m hi = Finset.Ico m (hi + 1) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have h2 : Finset.Icc m n₀ = Finset.Ico m (n₀ + 1) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have h3 : Finset.Icc (n₀ + 1) hi = Finset.Ico (n₀ + 1) (hi + 1) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [h1, h2, h3, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      have hleft : ‖∑ n ∈ Finset.Icc m n₀, g n‖ ≤ E := by
        have hconst : ∀ n, m ≤ n → n < n₀ → (Pos n ↔ Pos (n + 1)) := by
          intro n h1 h2
          by_contra hn
          exact hmin n h2 ⟨h1, by omega, hn⟩
        exact dil_block_of_constant hzero hE hconst (hblock m n₀ hm (by omega))
      have hright : ‖∑ n ∈ Finset.Icc (n₀ + 1) hi, g n‖ ≤ ((K : ℝ) + 1) * E := by
        apply ih (C.erase n₀)
        · have := Finset.card_erase_of_mem hn₀C
          omega
        · omega
        · intro n h1 h2 h3
          exact Finset.mem_erase.mpr ⟨by omega, hbd n (by omega) h2 h3⟩
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have : ((K + 1 : ℕ) : ℝ) + 1 = ((K : ℝ) + 1) + 1 := by push_cast; ring
      rw [this]
      linarith
    · push Not at hex
      have hconst : ∀ n, m ≤ n → n < hi → (Pos n ↔ Pos (n + 1)) := hex
      have hK : E ≤ (((K + 1 : ℕ) : ℝ) + 1) * E := by
        have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) + 1 := by
          have : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        nlinarith
      exact (dil_block_of_constant hzero hE hconst (hblock m hi hm le_rfl)).trans hK

/-- A sign change of a real polynomial between `n` and `n + 1` produces a root in `[n, n+1]`. -/
theorem dil_root_of_sign_change (f : Polynomial ℝ) (n : ℕ)
    (h : ¬ ((0 ≤ f.eval (n : ℝ)) ↔ (0 ≤ f.eval ((n + 1 : ℕ) : ℝ)))) :
    ∃ r ∈ f.roots.toFinset, (n : ℝ) ≤ r ∧ r ≤ (n : ℝ) + 1 := by
  have hcont : ContinuousOn (fun x => f.eval x) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    f.continuous.continuousOn
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h
  have hroot : ∃ r ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), f.eval r = 0 := by
    by_cases h0 : 0 ≤ f.eval (n : ℝ)
    · have h1 : f.eval ((n : ℝ) + 1) < 0 := by
        by_contra h1; exact h ⟨fun _ => le_of_not_gt h1, fun _ => h0⟩
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hle hcont ⟨h1.le, h0⟩
      exact ⟨r, hr, hr0⟩
    · have h1 : 0 ≤ f.eval ((n : ℝ) + 1) := by
        by_contra h1; exact h ⟨fun h2 => absurd h2 h0, fun h2 => absurd h2 h1⟩
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hle hcont ⟨(lt_of_not_ge h0).le, h1⟩
      exact ⟨r, hr, hr0⟩
  obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := hroot
  have hf : f ≠ 0 := by
    rintro rfl
    simp at h
  exact ⟨r, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr hr0), hr1, hr2⟩

/-- The integer points next to the roots of finitely many polynomials of degree at most `s`:
every boundary point of the common positivity set is among at most `2 · #ι · s` points. -/
theorem dil_boundary_finset {ι : Type*} [Fintype ι] (f : ι → Polynomial ℝ) (s : ℕ)
    (hs : ∀ i, (f i).natDegree ≤ s) :
    ∃ C : Finset ℕ, C.card ≤ 2 * Fintype.card ι * s ∧
      ∀ n : ℕ, ¬ ((∀ i, 0 ≤ (f i).eval (n : ℝ)) ↔ (∀ i, 0 ≤ (f i).eval ((n + 1 : ℕ) : ℝ))) →
        n ∈ C := by
  let C : Finset ℕ := Finset.univ.biUnion (fun i =>
    (f i).roots.toFinset.biUnion (fun r => {⌊r⌋₊, ⌊r⌋₊ - 1}))
  refine ⟨C, ?_, ?_⟩
  · calc C.card ≤ ∑ i, ((f i).roots.toFinset.biUnion
            (fun r => ({⌊r⌋₊, ⌊r⌋₊ - 1} : Finset ℕ))).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, 2 * s := by
          apply Finset.sum_le_sum
          intro i _
          calc _ ≤ ∑ r ∈ (f i).roots.toFinset, ({⌊r⌋₊, ⌊r⌋₊ - 1} : Finset ℕ).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _r ∈ (f i).roots.toFinset, 2 := by
                apply Finset.sum_le_sum
                intro r _
                exact (Finset.card_insert_le _ _).trans (by simp)
            _ = 2 * (f i).roots.toFinset.card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ 2 * s := by
                apply Nat.mul_le_mul_left
                exact (Multiset.toFinset_card_le _).trans
                  ((Polynomial.card_roots' _).trans (hs i))
      _ = 2 * Fintype.card ι * s := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  · intro n hn
    have : ∃ i, ¬ ((0 ≤ (f i).eval (n : ℝ)) ↔ (0 ≤ (f i).eval ((n + 1 : ℕ) : ℝ))) := by
      by_contra hall
      push Not at hall
      exact hn ⟨fun h i => (hall i).mp (h i), fun h i => (hall i).mpr (h i)⟩
    obtain ⟨i, hi⟩ := this
    obtain ⟨r, hr, hr1, hr2⟩ := dil_root_of_sign_change (f i) n hi
    have hfl1 : n ≤ ⌊r⌋₊ := Nat.le_floor hr1
    have hfl2 : ⌊r⌋₊ ≤ n + 1 := by
      have := Nat.floor_le_floor (show r ≤ ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
      rwa [Nat.floor_natCast] at this
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩⟩
    rcases Nat.lt_or_ge n ⌊r⌋₊ with h | h
    · have : ⌊r⌋₊ = n + 1 := by omega
      simp [this]
    · have : ⌊r⌋₊ = n := by omega
      simp [this]

/-- Paper: `integer-fixed.tex`, "We work on `[1,X]` directly with intervals cut at all real
roots of the input arguments. This creates at most `O(1+st)` intervals". If the summand vanishes
wherever one of finitely many real polynomials of degree at most `s` is negative, a bound `E` on
every subinterval of `[lo, hi]` on which all of them are nonnegative bounds the whole sum by
`(2 · #ι · s + 1) E`. -/
theorem dil_sum_le_of_positive_blocks {ι : Type*} [Fintype ι] (f : ι → Polynomial ℝ) (s : ℕ)
    (hs : ∀ i, (f i).natDegree ≤ s) {g : ℕ → ℂ}
    (hzero : ∀ n : ℕ, ¬ (∀ i, 0 ≤ (f i).eval (n : ℝ)) → g n = 0) {E : ℝ} (hE : 0 ≤ E)
    (lo hi : ℕ)
    (hblock : ∀ a b, lo ≤ a → b ≤ hi →
      (∀ n ∈ Finset.Icc a b, ∀ i, 0 ≤ (f i).eval (n : ℝ)) →
      ‖∑ n ∈ Finset.Icc a b, g n‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc lo hi, g n‖ ≤ (((2 * Fintype.card ι * s : ℕ) : ℝ) + 1) * E := by
  obtain ⟨C, hC, hbd⟩ := dil_boundary_finset f s hs
  exact dil_sum_le_of_cut_points (Pos := fun n => ∀ i, 0 ≤ (f i).eval (n : ℝ)) hzero hE lo hi
    hblock _ C hC lo le_rfl (fun n _ _ h => hbd n h)

/-! ## The dilated input arguments as real polynomials -/

/-- The real polynomial `x ↦ P(m x) + b`. -/
def dilShiftPoly (P : Polynomial ℚ) (m : ℕ) (b : ℤ) : Polynomial ℝ :=
  (P.map (Rat.castHom ℝ)).comp (Polynomial.C (m : ℝ) * Polynomial.X) + Polynomial.C (b : ℝ)

theorem dilShiftPoly_eval {P : Polynomial ℚ} (hP : IntegerValued P) (m : ℕ) (b : ℤ) (n : ℕ) :
    (dilShiftPoly P m b).eval (n : ℝ) = ((intEval P (m * n) + b : ℤ) : ℝ) := by
  obtain ⟨k, hk⟩ := hP (m * n)
  have hcast : (m : ℝ) * (n : ℝ) = ((m * n : ℕ) : ℝ) := by push_cast; ring
  simp only [dilShiftPoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, hcast, Polynomial.eval_natCast_map, hk]
  rw [intEval, hk, Int.floor_intCast]
  push_cast
  simp

theorem dilShiftPoly_natDegree_le (P : Polynomial ℚ) (m : ℕ) (b : ℤ) :
    (dilShiftPoly P m b).natDegree ≤ P.natDegree := by
  unfold dilShiftPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine Polynomial.natDegree_comp_le.trans ?_
  have h1 : (P.map (Rat.castHom ℝ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Rat.castHom ℝ).injective _
  have h2 : (Polynomial.C (m : ℝ) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  rw [h1]
  calc P.natDegree * (Polynomial.C (m : ℝ) * Polynomial.X).natDegree ≤ P.natDegree * 1 :=
        Nat.mul_le_mul_left _ h2
    _ = P.natDegree := mul_one _

theorem dil_nonneg_iff {P : Polynomial ℚ} (hP : IntegerValued P) (m : ℕ) (b : ℤ) (n : ℕ) :
    0 ≤ (dilShiftPoly P m b).eval (n : ℝ) ↔ 0 ≤ intEval P (m * n) + b := by
  rw [dilShiftPoly_eval hP]
  exact_mod_cast Iff.rfl

/-! ## Assembly on `[1, X]` -/

/-- Paper: `integer-fixed.tex`, first paragraph of the proof: positive blocks for `X ≥ X₀` and
the trivial bound for `2 ≤ X < X₀` give `C' X^{1−η}` on every interval `[m₁, m₂] ⊆ [1, X]`. -/
theorem dil_assemble {ι : Type*} [Fintype ι] (s : ℕ) {B : ℝ} (hB : 0 ≤ B) (C X₀ η : ℝ)
    (hη : 0 < η) {X : ℝ} (hX : 2 ≤ X) (f : ι → Polynomial ℝ) (hs : ∀ i, (f i).natDegree ≤ s)
    {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ B)
    (hzero : ∀ n : ℕ, ¬ (∀ i, 0 ≤ (f i).eval (n : ℝ)) → g n = 0)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : (m₂ : ℝ) ≤ X)
    (hblock : X₀ ≤ X → ∀ a b, m₁ ≤ a → b ≤ m₂ →
      (∀ n ∈ Finset.Icc a b, ∀ i, 0 ≤ (f i).eval (n : ℝ)) →
      ‖∑ n ∈ Finset.Icc a b, g n‖ ≤ C * X ^ (1 - η)) :
    ‖∑ n ∈ Finset.Icc m₁ m₂, g n‖ ≤
      ((((2 * Fintype.card ι * s : ℕ) : ℝ) + 1) * max C 0 + B * (max X₀ 1) ^ η) *
        X ^ (1 - η) := by
  have hXpos : 0 < X := by linarith
  have hXη : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg hXpos.le _
  have hsecond : 0 ≤ B * (max X₀ 1) ^ η * X ^ (1 - η) :=
    mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (by positivity) _)) hXη
  have hfirst : 0 ≤ (((2 * Fintype.card ι * s : ℕ) : ℝ) + 1) * max C 0 * X ^ (1 - η) :=
    mul_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) hXη
  by_cases hX₀ : X₀ ≤ X
  · have hE : 0 ≤ max C 0 * X ^ (1 - η) := mul_nonneg (le_max_right _ _) hXη
    have := dil_sum_le_of_positive_blocks f s hs hzero hE m₁ m₂ (fun a b ha hb hpos =>
      (hblock hX₀ a b ha hb hpos).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hXη))
    calc _ ≤ _ := this
      _ = (((2 * Fintype.card ι * s : ℕ) : ℝ) + 1) * max C 0 * X ^ (1 - η) := by ring
      _ ≤ _ := by nlinarith
  · push Not at hX₀
    have hcard : ((Finset.Icc m₁ m₂).card : ℝ) ≤ X := by
      rw [Nat.card_Icc]
      have : m₂ + 1 - m₁ ≤ m₂ := by omega
      exact (by exact_mod_cast this : ((m₂ + 1 - m₁ : ℕ) : ℝ) ≤ m₂).trans hm₂
    have hsum : ‖∑ n ∈ Finset.Icc m₁ m₂, g n‖ ≤ X * B := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _n ∈ Finset.Icc m₁ m₂, B := Finset.sum_le_sum (fun n _ => hg n)
        _ = ((Finset.Icc m₁ m₂).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ X * B := mul_le_mul_of_nonneg_right hcard hB
    have hsplit : X = X ^ η * X ^ (1 - η) := by
      rw [← Real.rpow_add hXpos]; simp
    have hpow : X ^ η ≤ (max X₀ 1) ^ η :=
      Real.rpow_le_rpow hXpos.le (hX₀.le.trans (le_max_left _ _)) hη.le
    have : X * B ≤ B * (max X₀ 1) ^ η * X ^ (1 - η) := by
      calc X * B = B * (X ^ η * X ^ (1 - η)) := by rw [← hsplit]; ring
        _ ≤ B * ((max X₀ 1) ^ η * X ^ (1 - η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hXη) hB
        _ = _ := by ring
    linarith

/-! ## The summands and the block statements -/

section Blocks

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a) {S : Fin t → Type}
  [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] {M : ∀ a, Automaton (q a) (S a)}
  (F : ∀ a, ResetFrame (M a))

/-- Paper: `b:fixed-dilation-correlation`, the summand `𝓑(pn) conj 𝓑(p'n) e(θn)`. -/
def dilTerm (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (P : Polynomial ℚ) (b : Fin t → ℤ) (p p' : ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  fdProduct hq F sel structured o P b (p * n) *
    conj (fdProduct hq F sel structured o P b (p' * n)) * eR (θ * n)

/-- All `2t` input arguments `P(pn) + b_a`, `P(p'n) + b_a` are nonnegative. -/
def DilPositive (P : Polynomial ℚ) (b : Fin t → ℤ) (p p' n : ℕ) : Prop :=
  ∀ a, 0 ≤ intEval P (p * n) + b a ∧ 0 ≤ intEval P (p' * n) + b a

theorem norm_dilTerm_le (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (ho : ∀ a s, ‖o a s‖ ≤ 1) (P : Polynomial ℚ) (b : Fin t → ℤ) (p p' : ℕ) (θ : ℝ)
    (n : ℕ) : ‖dilTerm hq F sel structured o P b p p' θ n‖ ≤ 4 := by
  unfold dilTerm
  rw [norm_mul, norm_mul, cmp_eR_eq_e, norm_e, mul_one, Complex.norm_conj]
  have h1 := cmp_norm_fdProduct_le hq F sel structured o ho P b (p * n)
  have h2 := cmp_norm_fdProduct_le hq F sel structured o ho P b (p' * n)
  nlinarith [norm_nonneg (fdProduct hq F sel structured o P b (p * n)),
    norm_nonneg (fdProduct hq F sel structured o P b (p' * n))]

/-- The summand vanishes as soon as one input argument is negative. -/
theorem dilTerm_eq_zero (sel : Fin t) (structured : Fin t → Bool) (o : ∀ a, S a → ℂ)
    (P : Polynomial ℚ) (b : Fin t → ℤ) (p p' : ℕ) (θ : ℝ) (n : ℕ)
    (hn : ¬ DilPositive P b p p' n) : dilTerm hq F sel structured o P b p p' θ n = 0 := by
  unfold DilPositive at hn
  push Not at hn
  obtain ⟨a, ha⟩ := hn
  unfold dilTerm
  by_cases h1 : 0 ≤ intEval P (p * n) + b a
  · have h2 := ha h1
    have : fdProduct hq F sel structured o P b (p' * n) = 0 := by
      unfold fdProduct
      split_ifs with hall
      · exact absurd (hall a) (not_le.mpr h2)
      · rfl
    rw [this]; simp
  · have : fdProduct hq F sel structured o P b (p * n) = 0 := by
      unfold fdProduct
      split_ifs with hall
      · exact absurd (hall a) h1
      · rfl
    rw [this]; simp

end Blocks

/-- Paper: `b:fixed-dilation-correlation`, product part, restricted to the polynomials of a
class `Case`, for `X ≥ X₀` and on intervals on which all input arguments are nonnegative. -/
def DilProductBlockStatement (Case : Polynomial ℚ → Prop) : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
    ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
      (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (sel : Fin t),
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff → Case P →
    ∀ B₀ : ℝ, 0 < B₀ →
    ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
      ∃ η C X₀ : ℝ, 0 < η ∧ ∀ X : ℝ, X₀ ≤ X → 2 ≤ X →
        ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
        ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
        (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
        ∀ structured : Fin t → Bool, ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
          (∀ n ∈ Finset.Icc m₁ m₂, DilPositive P b p p' n) →
          ‖∑ n ∈ Finset.Icc m₁ m₂, dilTerm hq F sel structured o P b p p' θ n‖ ≤
            C * X ^ (1 - η)

/-- Paper: `b:fixed-dilation-correlation`, the summand of the scalar part. -/
def dilScalarTerm (q : ℕ) (wt : ℕ → ℝ) (P : Polynomial ℚ) (b : ℤ) (p p' : ℕ) (θ : ℝ)
    (n : ℕ) : ℂ :=
  digitCharZ q wt (intEval P (p * n) + b) *
    conj (digitCharZ q wt (intEval P (p' * n) + b)) * eR (θ * n)

/-- Paper: `b:fixed-dilation-correlation`, scalar part ("a single active scalar digit
character in place of this product"), restricted to a class `Case`, for `X ≥ X₀` and on
intervals on which both input arguments are nonnegative. -/
def DilScalarBlockStatement (Case : Polynomial ℚ → Prop) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ wt : ℕ → ℝ, wt 0 = 0 → 0 < carryDefect q wt →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff → Case P →
    ∀ B₀ : ℝ, 0 < B₀ →
    ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
      ∃ η C X₀ : ℝ, 0 < η ∧ ∀ X : ℝ, X₀ ≤ X → 2 ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ →
        ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
          (∀ n ∈ Finset.Icc m₁ m₂, 0 ≤ intEval P (p * n) + b ∧ 0 ≤ intEval P (p' * n) + b) →
          ‖∑ n ∈ Finset.Icc m₁ m₂, dilScalarTerm q wt P b p p' θ n‖ ≤ C * X ^ (1 - η)

/-! ## The three cases of the proof -/

/-- Paper: `integer-fixed.tex`, "Two or more positive-degree terms. Here `s ≥ 2`." -/
def DilSeparated (P : Polynomial ℚ) : Prop :=
  2 ≤ P.natDegree ∧ ∃ j, 1 ≤ j ∧ j < P.natDegree ∧ P.coeff j ≠ 0

/-- Paper: `integer-fixed.tex`, "A pure power plus a constant", case `s ≥ 2`. -/
def DilPurePower (P : Polynomial ℚ) : Prop :=
  2 ≤ P.natDegree ∧ ∀ j, 1 ≤ j → j < P.natDegree → P.coeff j = 0

/-- Paper: `integer-fixed.tex`, "For `s = 1`". -/
def DilAffine (P : Polynomial ℚ) : Prop := P.natDegree = 1

theorem dil_cases (P : Polynomial ℚ) (h : 1 ≤ P.natDegree) :
    DilSeparated P ∨ DilPurePower P ∨ DilAffine P := by
  by_cases h1 : P.natDegree = 1
  · exact Or.inr (Or.inr h1)
  · have h2 : 2 ≤ P.natDegree := by omega
    by_cases h3 : ∃ j, 1 ≤ j ∧ j < P.natDegree ∧ P.coeff j ≠ 0
    · exact Or.inl ⟨h2, h3⟩
    · push Not at h3
      exact Or.inr (Or.inl ⟨h2, h3⟩)

theorem dilProductBlock_of_cases (h1 : DilProductBlockStatement DilSeparated)
    (h2 : DilProductBlockStatement DilPurePower) (h3 : DilProductBlockStatement DilAffine) :
    DilProductBlockStatement (fun _ => True) := by
  intro t q hq hind S _ _ M F sel P hPint hdeg hlc _ B₀ hB₀
  rcases dil_cases P hdeg with hc | hc | hc
  · exact h1 t q hq hind S M F sel P hPint hdeg hlc hc B₀ hB₀
  · exact h2 t q hq hind S M F sel P hPint hdeg hlc hc B₀ hB₀
  · exact h3 t q hq hind S M F sel P hPint hdeg hlc hc B₀ hB₀

theorem dilScalarBlock_of_cases (h1 : DilScalarBlockStatement DilSeparated)
    (h2 : DilScalarBlockStatement DilPurePower) (h3 : DilScalarBlockStatement DilAffine) :
    DilScalarBlockStatement (fun _ => True) := by
  intro q hq wt hw0 hact P hPint hdeg hlc _ B₀ hB₀
  rcases dil_cases P hdeg with hc | hc | hc
  · exact h1 q hq wt hw0 hact P hPint hdeg hlc hc B₀ hB₀
  · exact h2 q hq wt hw0 hact P hPint hdeg hlc hc B₀ hB₀
  · exact h3 q hq wt hw0 hact P hPint hdeg hlc hc B₀ hB₀

/-! ## `FixedDilationCorrelationStatement` from the block statements -/

/-- Paper: Proposition `b:fixed-dilation-correlation`, product part, from the bound on
positive blocks: cut at the real roots of the `2t` input arguments and use the trivial bound
for bounded `X`. -/
theorem fixedDilationProduct_of_block (h : DilProductBlockStatement (fun _ => True)) :
    (∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
      ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
        (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (sel : Fin t),
      ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∀ B₀ : ℝ, 0 < B₀ →
      ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
        ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
          ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
          ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
          (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
          ∀ structured : Fin t → Bool, ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, fdProduct hq F sel structured o P b (p * n) *
                conj (fdProduct hq F sel structured o P b (p' * n)) * eR (θ * n)‖ ≤
              C * X ^ (1 - η)) := by
  intro t q hq hind S _ _ M F sel P hPint hdeg hlc B₀ hB₀
  obtain ⟨p₀, hp₀⟩ := h t q hq hind S M F sel P hPint hdeg hlc trivial B₀ hB₀
  refine ⟨p₀, fun p p' hp hp' h1 h2 => ?_⟩
  obtain ⟨η, C, X₀, hη, hblock⟩ := hp₀ p p' hp hp' h1 h2
  refine ⟨η, (((2 * Fintype.card (Fin t × Bool) * P.natDegree : ℕ) : ℝ) + 1) * max C 0 +
    4 * (max X₀ 1) ^ η, hη, ?_⟩
  intro X hX b hb o ho hzero structured θ m₁ m₂ hm₁ hm₂
  let f : Fin t × Bool → Polynomial ℝ := fun i =>
    dilShiftPoly P (if i.2 then p else p') (b i.1)
  have hpos : ∀ n : ℕ, (∀ i, 0 ≤ (f i).eval (n : ℝ)) ↔ DilPositive P b p p' n := by
    intro n
    constructor
    · intro hall a
      have h1 := (dil_nonneg_iff hPint p (b a) n).mp (by simpa [f] using hall (a, true))
      have h2 := (dil_nonneg_iff hPint p' (b a) n).mp (by simpa [f] using hall (a, false))
      exact ⟨h1, h2⟩
    · intro hall i
      obtain ⟨a, c⟩ := i
      cases c
      · simpa [f] using (dil_nonneg_iff hPint p' (b a) n).mpr (hall a).2
      · simpa [f] using (dil_nonneg_iff hPint p (b a) n).mpr (hall a).1
  have := dil_assemble (ι := Fin t × Bool) P.natDegree (B := 4) (by norm_num) C X₀ η hη hX f
    (fun i => dilShiftPoly_natDegree_le P _ _)
    (g := dilTerm hq F sel structured o P b p p' θ)
    (fun n => norm_dilTerm_le hq F sel structured o ho P b p p' θ n)
    (fun n hn => dilTerm_eq_zero hq F sel structured o P b p p' θ n
      (fun hD => hn ((hpos n).mpr hD)))
    hm₁ hm₂ (fun hX₀ a b' ha hb' hposab => hblock X hX₀ hX b hb o ho hzero structured θ a b'
      (hm₁.trans ha) ((Nat.cast_le.mpr hb').trans hm₂)
      (fun n hn => (hpos n).mp (hposab n hn)))
  simpa [dilTerm] using this

/-- The scalar summand is bounded by one. -/
theorem norm_dilScalarTerm_le (q : ℕ) (wt : ℕ → ℝ) (P : Polynomial ℚ) (b : ℤ) (p p' : ℕ)
    (θ : ℝ) (n : ℕ) : ‖dilScalarTerm q wt P b p p' θ n‖ ≤ 1 := by
  unfold dilScalarTerm digitCharZ
  rw [norm_mul, norm_mul, cmp_eR_eq_e, norm_e, mul_one, Complex.norm_conj]
  split_ifs <;> simp

/-- Paper: Proposition `b:fixed-dilation-correlation`, scalar part, from the bound on positive
blocks. -/
theorem fixedDilationScalar_of_block (h : DilScalarBlockStatement (fun _ => True)) :
    (∀ q : ℕ, 2 ≤ q → ∀ wt : ℕ → ℝ, wt 0 = 0 → 0 < carryDefect q wt →
      ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∀ B₀ : ℝ, 0 < B₀ →
      ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
        ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ →
          ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, digitCharZ q wt (intEval P (p * n) + b) *
                conj (digitCharZ q wt (intEval P (p' * n) + b)) * eR (θ * n)‖ ≤
              C * X ^ (1 - η)) := by
  intro q hq wt hw0 hact P hPint hdeg hlc B₀ hB₀
  obtain ⟨p₀, hp₀⟩ := h q hq wt hw0 hact P hPint hdeg hlc trivial B₀ hB₀
  refine ⟨p₀, fun p p' hp hp' h1 h2 => ?_⟩
  obtain ⟨η, C, X₀, hη, hblock⟩ := hp₀ p p' hp hp' h1 h2
  refine ⟨η, (((2 * Fintype.card Bool * P.natDegree : ℕ) : ℝ) + 1) * max C 0 +
    1 * (max X₀ 1) ^ η, hη, ?_⟩
  intro X hX b hb θ m₁ m₂ hm₁ hm₂
  let f : Bool → Polynomial ℝ := fun c => dilShiftPoly P (if c then p else p') b
  have hpos : ∀ n : ℕ, (∀ i, 0 ≤ (f i).eval (n : ℝ)) ↔
      (0 ≤ intEval P (p * n) + b ∧ 0 ≤ intEval P (p' * n) + b) := by
    intro n
    constructor
    · intro hall
      exact ⟨(dil_nonneg_iff hPint p b n).mp (by simpa [f] using hall true),
        (dil_nonneg_iff hPint p' b n).mp (by simpa [f] using hall false)⟩
    · intro hall i
      cases i
      · simpa [f] using (dil_nonneg_iff hPint p' b n).mpr hall.2
      · simpa [f] using (dil_nonneg_iff hPint p b n).mpr hall.1
  have hzero : ∀ n : ℕ, ¬ (∀ i, 0 ≤ (f i).eval (n : ℝ)) → dilScalarTerm q wt P b p p' θ n = 0 := by
    intro n hn
    rw [hpos n] at hn
    unfold dilScalarTerm digitCharZ
    by_cases h1 : 0 ≤ intEval P (p * n) + b
    · have h2 : ¬ 0 ≤ intEval P (p' * n) + b := fun h2 => hn ⟨h1, h2⟩
      simp [h2]
    · simp [h1]
  have := dil_assemble (ι := Bool) P.natDegree (B := 1) (by norm_num) C X₀ η hη hX f
    (fun i => dilShiftPoly_natDegree_le P _ _)
    (g := dilScalarTerm q wt P b p p' θ)
    (fun n => norm_dilScalarTerm_le q wt P b p p' θ n) hzero
    hm₁ hm₂ (fun hX₀ a b' ha hb' hposab => hblock X hX₀ hX b hb θ a b'
      (hm₁.trans ha) ((Nat.cast_le.mpr hb').trans hm₂)
      (fun n hn => (hpos n).mp (hposab n hn)))
  simpa [dilScalarTerm] using this

/-- Paper: Proposition `b:fixed-dilation-correlation` from the six block statements (three
cases of the proof, product and scalar part). -/
theorem fixedDilationCorrelation_of_cases
    (h1 : DilProductBlockStatement DilSeparated) (h2 : DilProductBlockStatement DilPurePower)
    (h3 : DilProductBlockStatement DilAffine)
    (k1 : DilScalarBlockStatement DilSeparated) (k2 : DilScalarBlockStatement DilPurePower)
    (k3 : DilScalarBlockStatement DilAffine) :
    FixedDilationCorrelationStatement :=
  ⟨fixedDilationProduct_of_block (dilProductBlock_of_cases h1 h2 h3),
    fixedDilationScalar_of_block (dilScalarBlock_of_cases k1 k2 k3)⟩

end GelfondSarnak.AutomaticOrbits
