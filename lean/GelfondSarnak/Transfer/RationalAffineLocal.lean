import GelfondSarnak.Transfer.RationalAffineCounts
import GelfondSarnak.Local.AffineSmallerEpsilon
import GelfondSarnak.Transfer.FloorWindowProduct
import GelfondSarnak.Transfer.PolynomialDigitWeightPhase
import GelfondSarnak.Transfer.RationalAffinePreparation

/-!
# Local grid, exact affine model, and test verification for Corollary `b:rational-affine`

Implements the exact parameters of `appendices/integer-affine.tex`:
- `rationalAffineLocalFixed` with `heightScale = 10`, `retained = {reference}`,
  and `windowLength > 11`;
- `rationalAffineGrid` with `H_a = ⌈10 log_{Q_a} N⌉`, `h_* = ⌈5 log_Q N⌉`,
  `T_* = Q^{h_*} ∈ [N^5, Q N^5)`, and `M_0 = ∏_a Q_a^{H_a}`;
- exact zero-residual `LocalAffineForm` and vacuous `LocalOffsetTests`;
- exact `localWindowProduct` phase identity and elementary translation bound;
- union bound showing the proportion of `v ∈ [M, M + W)` failing any upper,
  near-marginal, or mixed lower test is `O(Q^{-1})`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.Transfer

open Classical Filter Polynomial Targets Local Parameters Probability
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Minimum positive `primeL1Separation` over all distinct pairs of bases
(or `1` when there is only one base). -/
def baseSeparationGap (bases : DistinctBases) : ℝ :=
  if h : ∃ p : Fin bases.count × Fin bases.count, p.1 ≠ p.2 then
    let pairs := (Finset.univ : Finset (Fin bases.count × Fin bases.count)).filter (fun p => p.1 ≠ p.2)
    pairs.inf' (by
      obtain ⟨p, hp⟩ := h
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
      (fun p => PowerTransfer.primeL1Separation (bases.base p.1) (bases.base p.2))
  else 1

theorem baseSeparationGap_pos {bases : DistinctBases}
    (hindep : ∀ a b, a ≠ b → ¬ MultiplicativelyDependent (bases.base a) (bases.base b)) :
    0 < baseSeparationGap bases := by
  unfold baseSeparationGap
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro p hp
    exact PowerTransfer.primeL1Separation_pos (bases.base_ge_two p.1) (bases.base_ge_two p.2)
      (hindep p.1 p.2 (Finset.mem_filter.mp hp).2)
  · exact one_pos

theorem baseSeparationGap_le {bases : DistinctBases} {a b : Fin bases.count} (hab : a ≠ b) :
    baseSeparationGap bases ≤ PowerTransfer.primeL1Separation (bases.base a) (bases.base b) := by
  unfold baseSeparationGap
  split_ifs with h
  · rw [Finset.inf'_le_iff]
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, le_rfl⟩
  · exact absurd ⟨(a, b), hab⟩ h

/-- Fixed affine local parameters with a single retained reference label. -/
def rationalAffineLocalFixed (shape : LocalShape) (star : Fin shape.baseCount)
    (windowLen : ℝ) (hwin : 11 < windowLen) : LocalFixed shape where
  heightScale := fun _ => 10
  heightScale_pos := fun _ => by norm_num
  windowLength := windowLen
  windowLength_large := fun _ => by linarith
  testPower := 1 / 10
  testPower_pos := by norm_num
  testPower_le := le_rfl
  reference := (⟨shape.groups - 1, by have := shape.groups_one_or_two; omega⟩,
    ⟨star, ⟨0, shape.positionCount_pos star⟩⟩)
  reference_last_group := by have := shape.groups_one_or_two; dsimp only; omega
  retained := {(⟨shape.groups - 1, by have := shape.groups_one_or_two; omega⟩,
    ⟨star, ⟨0, shape.positionCount_pos star⟩⟩)}
  reference_mem := Finset.mem_singleton_self _
  retained_group_base := by
    intro label hlabel
    rw [Finset.mem_singleton.mp hlabel]
    exact ⟨rfl, rfl⟩
  massBound := 6
  massBound_pos := by norm_num
  badBound := 1
  badBound_pos := by norm_num
  offsetBound := 6
  offsetBound_pos := by norm_num

/-- Because `retained = {reference}`, `LocalOffsetTests` holds vacuously. -/
theorem rationalAffine_localOffsetTests {shape : LocalShape} (star : Fin shape.baseCount)
    (windowLen : ℝ) (hwin : 11 < windowLen) {epsilon N : ℝ}
    (grid : LocalGrid (rationalAffineLocalFixed shape star windowLen hwin) epsilon N)
    {count : ℕ} (data : LocalData shape count) :
    LocalOffsetTests grid data := by
  intro label hmem hne
  exact absurd (Finset.mem_singleton.mp hmem) hne

/-- The exact single-position affine `LocalDatum` with `step = 1`, `returnModulus = 1`,
and `P(z) = (A / B) * m * (n + L * z) + β` (`appendices/integer-affine.tex`). -/
def rationalAffineDatum (shape : LocalShape) (hs : shape.degree = 1) (htw : shape.twistDegree = 1)
    {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 0 < B) (beta : ℝ)
    (mult : Fin shape.groups → ℕ) (hmult : ∀ g, 1 ≤ mult g)
    (n L : ℕ) (hL : 1 ≤ L)
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ 1) : LocalDatum shape where
  polynomial := fun label =>
    C ((A : ℝ) / (B : ℝ) * (mult label.1 : ℝ) * (L : ℝ)) * X +
      C ((A : ℝ) / (B : ℝ) * (mult label.1 : ℝ) * (n : ℝ) + beta)
  exactDegree := fun label => by
    have hcoeff : (A : ℝ) / (B : ℝ) * (mult label.1 : ℝ) * (L : ℝ) ≠ 0 := by
      have hAR : (0 : ℝ) < A := by exact_mod_cast hA
      have hBR : (0 : ℝ) < B := by exact_mod_cast hB
      have hmg : (0 : ℝ) < mult label.1 := by exact_mod_cast hmult label.1
      have hst : (0 : ℝ) < L := by exact_mod_cast hL
      positivity
    rw [hs, natDegree_add_C, natDegree_C_mul_X _ hcoeff]
  leading := fun g => (A : ℝ) / (B : ℝ) * (mult g : ℝ) * (L : ℝ)
  leading_eq := fun label => by
    have hcoeff : (A : ℝ) / (B : ℝ) * (mult label.1 : ℝ) * (L : ℝ) ≠ 0 := by
      have hAR : (0 : ℝ) < A := by exact_mod_cast hA
      have hBR : (0 : ℝ) < B := by exact_mod_cast hB
      have hmg : (0 : ℝ) < mult label.1 := by exact_mod_cast hmult label.1
      have hst : (0 : ℝ) < L := by exact_mod_cast hL
      positivity
    rw [leadingCoeff, natDegree_add_C, natDegree_C_mul_X _ hcoeff, coeff_add,
      coeff_C_of_ne_zero one_ne_zero, add_zero, coeff_C_mul, coeff_X_one, mul_one]
  step := 1
  step_pos := le_rfl
  returnModulus := 1
  returnModulus_pos := le_rfl
  twist := ∑ g : Fin shape.groups,
    C ((-1 : ℝ) ^ g.val) * twist.comp (C ((mult g * L : ℕ) : ℝ) * X + C ((mult g * n : ℕ) : ℝ))
  twistDegree_le := by
    rw [htw]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun g _ => ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    have hlin : (C ((mult g * L : ℕ) : ℝ) * X + C ((mult g * n : ℕ) : ℝ)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans natDegree_X_le)
        (by rw [natDegree_C]; omega))
    exact (Nat.mul_le_mul htwist hlin).trans_eq (one_mul 1)

theorem rationalAffineDatum_eval (shape : LocalShape) (hs : shape.degree = 1)
    (htw : shape.twistDegree = 1) {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 0 < B) (beta : ℝ)
    (mult : Fin shape.groups → ℕ) (hmult : ∀ g, 1 ≤ mult g)
    (n L : ℕ) (hL : 1 ≤ L)
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ 1)
    (label : LocalLabel shape) (z : ℝ) :
    ((rationalAffineDatum shape hs htw hA hB beta mult hmult n L hL twist htwist).polynomial label).eval z =
      (rationalAffinePolynomial A B beta).eval ((mult label.1 : ℝ) * ((n : ℝ) + (L : ℝ) * z)) := by
  dsimp [rationalAffineDatum]
  rw [eval_add, eval_mul, eval_C, eval_X, eval_C, rationalAffinePolynomial_eval]
  ring

theorem rationalAffineDatum_twist_eval (shape : LocalShape) (hs : shape.degree = 1)
    (htw : shape.twistDegree = 1) {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 0 < B) (beta : ℝ)
    (mult : Fin shape.groups → ℕ) (hmult : ∀ g, 1 ≤ mult g)
    (n L : ℕ) (hL : 1 ≤ L)
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ 1) (z : ℝ) :
    (rationalAffineDatum shape hs htw hA hB beta mult hmult n L hL twist htwist).twist.eval z =
      ∑ g : Fin shape.groups,
        (-1 : ℝ) ^ g.val * twist.eval ((mult g : ℝ) * ((n : ℝ) + (L : ℝ) * z)) := by
  dsimp [rationalAffineDatum]
  rw [eval_finset_sum]
  apply Finset.sum_congr rfl; intro g _
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_mul]
  congr 2; ring

/-- Exact zero-residual `LocalAffineForm` for any family of `rationalAffineDatum` (`step = 1`). -/
theorem rationalAffine_localAffineForm {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {count : ℕ} (data : LocalData shape count)
    (hstep_one : ∀ i, (data.datum i).step = 1)
    (haff : ∀ i label z,
      ((data.datum i).polynomial label).eval z =
        ((data.datum i).polynomial label).eval 0 + (data.datum i).leading label.1 * z) :
    LocalAffineForm grid data (fun i _ label => (data.datum i).leading label.1) := by
  intro i _ x
  constructor
  · intro label hlabel
    dsimp only
    rw [(fixed.retained_group_base label hlabel).1]
  · intro z _ _ label
    refine ⟨0, by simp, ?_, ?_⟩
    · intro t _
      refine ⟨0, ?_⟩
      rw [hstep_one i, Nat.cast_one, one_mul, haff i label ((z : ℝ) + (t : ℝ)), haff i label (z : ℝ)]
      simp only [eval_zero, Int.cast_zero, zero_mul, add_zero]
      ring
    · intro u _
      simp only [eval_zero, abs_zero]
      positivity

/-- Exact identity between `e(twist) * localWindowProduct` and the product of
`digitWeightGlobalPhase` factors for rational affine inputs (`shift = L * (x + t)`). -/
theorem rationalAffine_windowProduct_eq_phase (data : GlobalData) (groups : ℕ)
    (hgroups : groups = 1 ∨ groups = 2) (htw : data.twistDegree = 1)
    (star : Fin data.bases.count) (windowLen : ℝ) (hwin : 11 < windowLen)
    {epsilon N : ℝ} (hQ : ∀ a, 2 ≤ localBaseRadix
      (rationalAffineLocalFixed (globalLocalShape data 1 groups le_rfl hgroups) star windowLen hwin)
      epsilon N a)
    {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 0 < B) (beta : ℝ)
    (mult : Fin groups → ℕ) (hmult : ∀ g, 1 ≤ mult g)
    (n L : ℕ) (hL : 1 ≤ L)
    (twist : Polynomial ℝ) (htwist : twist.natDegree ≤ 1)
    (weights : GlobalDigitWeight data) (hw : ∀ a j, weights a j 0 = 0)
    (x t : ℕ)
    (hnn : ∀ g : Fin groups,
      nonnegativeArgument (rationalAffinePolynomial A B beta).eval
        (mult g * (n + L * (x + t))))
    (hup : ∀ (g : Fin groups) (a : Fin data.bases.count),
      Int.floor ((rationalAffinePolynomial A B beta).eval
        ((mult g * (n + L * (x + t)) : ℕ) : ℝ)) <
        (localBaseRadix
          (rationalAffineLocalFixed (globalLocalShape data 1 groups le_rfl hgroups) star windowLen hwin)
          epsilon N a : ℤ) ^
        localUpperHeight
          (rationalAffineLocalFixed (globalLocalShape data 1 groups le_rfl hgroups) star windowLen hwin)
          epsilon N a) :
    let shape := globalLocalShape data 1 groups le_rfl hgroups
    let fixed := rationalAffineLocalFixed shape star windowLen hwin
    let datum := rationalAffineDatum shape rfl htw hA hB beta mult hmult n L hL twist htwist
    e (datum.twist.eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) *
        localWindowProduct fixed epsilon N weights datum x t =
      ∏ g : Fin groups, conjugatePow g.val
        (digitWeightGlobalPhase data (rationalAffinePolynomial A B beta).eval
          (fun _ _ => 0) weights twist (mult g * (n + L * (x + t)))) := by
  intro shape fixed datum
  have heval (label : LocalLabel shape) :
      (datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)) =
        (rationalAffinePolynomial A B beta).eval ((mult label.1 * (n + L * (x + t)) : ℕ) : ℝ) := by
    rw [rationalAffineDatum_eval]; dsimp [datum, rationalAffineDatum]; congr 1; push_cast; ring
  rw [localWindowProduct_eq_floorCharacters fixed epsilon N weights datum x t hQ hw
    (fun label => by rw [heval]; exact hnn label.1)
    (fun label => by rw [heval]; exact hup label.1 label.2.1)]
  simp_rw [heval]
  have htw_eq : datum.twist.eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)) =
      ∑ g : Fin groups, (-1 : ℝ) ^ g.val * twist.eval ((mult g * (n + L * (x + t)) : ℕ) : ℝ) := by
    rw [rationalAffineDatum_twist_eval]
    apply Finset.sum_congr rfl; intro g _
    dsimp [datum, rationalAffineDatum]; congr 2; push_cast; ring
  rw [htw_eq, e_sum, Fintype.prod_prod_type]
  change (∏ g : Fin groups, e ((-1 : ℝ) ^ g.val * twist.eval ((mult g * (n + L * (x + t)) : ℕ) : ℝ))) *
      (∏ g : Fin groups, ∏ y : (Σ a : Fin shape.baseCount, Fin (shape.positionCount a)),
        conjugatePow g.val (digitCharacter (shape.base y.1) (weights y.1 y.2)
          (Int.floor ((rationalAffinePolynomial A B beta).eval
            ((mult g * (n + L * (x + t)) : ℕ) : ℝ))).toNat)) = _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro g _
  have hconj_e : e ((-1 : ℝ) ^ g.val * twist.eval ((mult g * (n + L * (x + t)) : ℕ) : ℝ)) =
      conjugatePow g.val (e (twist.eval ((mult g * (n + L * (x + t)) : ℕ) : ℝ))) := by
    rcases (show g.val = 0 ∨ g.val = 1 by have := g.isLt; rcases hgroups with h | h <;> omega) with hg | hg
    · simp [hg, conjugatePow]
    · simp [hg, conjugatePow, e_neg]
  have hconj_prod :
      (∏ label : (Σ a : Fin shape.baseCount, Fin (shape.positionCount a)),
        conjugatePow g.val (digitCharacter (shape.base label.1) (weights label.1 label.2)
          (Int.floor ((rationalAffinePolynomial A B beta).eval
            ((mult g * (n + L * (x + t)) : ℕ) : ℝ))).toNat)) =
      conjugatePow g.val (∏ label : (Σ a : Fin shape.baseCount, Fin (shape.positionCount a)),
        digitCharacter (shape.base label.1) (weights label.1 label.2)
          (Int.floor ((rationalAffinePolynomial A B beta).eval
            ((mult g * (n + L * (x + t)) : ℕ) : ℝ))).toNat) := by
    rcases (show g.val = 0 ∨ g.val = 1 by have := g.isLt; rcases hgroups with h | h <;> omega) with hg | hg
    · simp [hg, conjugatePow]
    · simp [hg, conjugatePow, map_prod]
  have hmul_conj :
      conjugatePow g.val (e (twist.eval ((mult g * (n + L * (x + t)) : ℕ) : ℝ))) *
      conjugatePow g.val (∏ label : (Σ a : Fin shape.baseCount, Fin (shape.positionCount a)),
        digitCharacter (shape.base label.1) (weights label.1 label.2)
          (Int.floor ((rationalAffinePolynomial A B beta).eval
            ((mult g * (n + L * (x + t)) : ℕ) : ℝ))).toNat) =
      conjugatePow g.val (e (twist.eval ((mult g * (n + L * (x + t)) : ℕ) : ℝ)) *
        ∏ label : (Σ a : Fin shape.baseCount, Fin (shape.positionCount a)),
          digitCharacter (shape.base label.1) (weights label.1 label.2)
            (Int.floor ((rationalAffinePolynomial A B beta).eval
              ((mult g * (n + L * (x + t)) : ℕ) : ℝ))).toNat) := by
    rcases (show g.val = 0 ∨ g.val = 1 by have := g.isLt; rcases hgroups with h | h <;> omega) with hg | hg
    · simp [hg, conjugatePow]
    · simp [hg, conjugatePow, map_mul]
  rw [hconj_e, hconj_prod, hmul_conj]
  congr 1
  unfold digitWeightGlobalPhase
  rw [if_pos (fun _ _ => by simpa using hnn g)]
  rfl

/-- Elementary shift-averaging bound for any unit-bounded sequence `G : ℕ → ℂ`. -/
theorem interval_translation_avg_bound (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (A L : ℕ) {Y : ℝ} (hY : 0 < Y) {ι : Type*} [Fintype ι] [Nonempty ι]
    (law : FiniteLaw ι) (shift : ι → ℕ) (H : ℕ) (hH : ∀ i, shift i ≤ H) :
    ‖(Y : ℂ)⁻¹ * (∑ n ∈ Finset.range L, G (A + n)) -
      (Y : ℂ)⁻¹ * (∑ n ∈ Finset.range L, law.complex (fun i => G (A + n + shift i)))‖ ≤
      (2 * (H : ℝ)) / Y := by
  have hsingle (s : ℕ) (hs : s ≤ H) :
      ‖(∑ n ∈ Finset.range L, G (A + n)) - (∑ n ∈ Finset.range L, G (A + n + s))‖ ≤
        2 * (H : ℝ) := by
    let S₁ := Finset.Ico A (A + L)
    let S₂ := Finset.Ico (A + s) (A + L + s)
    have h1 : (∑ n ∈ Finset.range L, G (A + n)) = ∑ m ∈ S₁, G m := by
      refine Finset.sum_bij (fun n _ => A + n) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
      · intro _ _ _ _ h; omega
      · intro m hm; have := Finset.mem_Ico.mp hm; exact ⟨m - A, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have h2 : (∑ n ∈ Finset.range L, G (A + n + s)) = ∑ m ∈ S₂, G m := by
      refine Finset.sum_bij (fun n _ => A + n + s) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
      · intro _ _ _ _ h; omega
      · intro m hm; have := Finset.mem_Ico.mp hm; exact ⟨m - A - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [h1, h2]
    have hsplit1 : (∑ m ∈ S₁, G m) = (∑ m ∈ S₁ \ S₂, G m) + ∑ m ∈ S₁ ∩ S₂, G m := by
      have hset : S₁ \ (S₁ ∩ S₂) = S₁ \ S₂ := by ext m; simp
      rw [← hset]; exact (Finset.sum_sdiff Finset.inter_subset_left).symm
    have hsplit2 : (∑ m ∈ S₂, G m) = (∑ m ∈ S₂ \ S₁, G m) + ∑ m ∈ S₁ ∩ S₂, G m := by
      have hset : S₂ \ (S₁ ∩ S₂) = S₂ \ S₁ := by ext m; simp
      rw [← hset]; exact (Finset.sum_sdiff Finset.inter_subset_right).symm
    rw [hsplit1, hsplit2, add_sub_add_right_eq_sub]
    have hc1 : (S₁ \ S₂).card ≤ s := by
      have hsub : S₁ \ S₂ ⊆ Finset.Ico A (A + s) := by
        intro m hm
        have h1 := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hm).1
        have h2 := (Finset.mem_sdiff.mp hm).2
        simp only [S₂, Finset.mem_Ico, not_and_or, not_le, not_lt] at h2
        exact Finset.mem_Ico.mpr ⟨h1.1, by omega⟩
      exact (Finset.card_le_card hsub).trans_eq (by simp)
    have hc2 : (S₂ \ S₁).card ≤ s := by
      have hsub : S₂ \ S₁ ⊆ Finset.Ico (A + L) (A + L + s) := by
        intro m hm
        have h1 := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hm).1
        have h2 := (Finset.mem_sdiff.mp hm).2
        simp only [S₁, Finset.mem_Ico, not_and_or, not_le, not_lt] at h2
        exact Finset.mem_Ico.mpr ⟨by omega, h1.2⟩
      exact (Finset.card_le_card hsub).trans_eq (by simp)
    calc ‖(∑ m ∈ S₁ \ S₂, G m) - ∑ m ∈ S₂ \ S₁, G m‖
        ≤ ‖∑ m ∈ S₁ \ S₂, G m‖ + ‖∑ m ∈ S₂ \ S₁, G m‖ := norm_sub_le _ _
      _ ≤ (∑ m ∈ S₁ \ S₂, ‖G m‖) + ∑ m ∈ S₂ \ S₁, ‖G m‖ :=
            add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (S₁ \ S₂).card + (S₂ \ S₁).card :=
            add_le_add
              ((Finset.sum_le_sum fun m _ => hG m).trans_eq (by simp))
              ((Finset.sum_le_sum fun m _ => hG m).trans_eq (by simp))
      _ ≤ (s : ℝ) + (s : ℝ) := by exact_mod_cast Nat.add_le_add hc1 hc2
      _ ≤ 2 * (H : ℝ) := by
            have hsR : (s : ℝ) ≤ H := by exact_mod_cast hs
            linarith
  have hlaw :
      (∑ n ∈ Finset.range L, G (A + n)) -
        (∑ n ∈ Finset.range L, law.complex (fun i => G (A + n + shift i))) =
      law.complex (fun i =>
        (∑ n ∈ Finset.range L, G (A + n)) - (∑ n ∈ Finset.range L, G (A + n + shift i))) := by
    rw [law.complex_sub, law.complex_const]
    congr 1
    simp only [FiniteLaw.complex, Finset.mul_sum]
    exact Finset.sum_comm
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY, hlaw]
  calc Y⁻¹ * ‖law.complex (fun i =>
          (∑ n ∈ Finset.range L, G (A + n)) - (∑ n ∈ Finset.range L, G (A + n + shift i)))‖
      ≤ Y⁻¹ * law.real (fun i =>
          ‖(∑ n ∈ Finset.range L, G (A + n)) - (∑ n ∈ Finset.range L, G (A + n + shift i))‖) :=
        mul_le_mul_of_nonneg_left (law.norm_complex_le _) (inv_nonneg.mpr hY.le)
    _ ≤ Y⁻¹ * law.real (fun _ => 2 * (H : ℝ)) :=
        mul_le_mul_of_nonneg_left (law.real_mono fun i => hsingle (shift i) (hH i))
          (inv_nonneg.mpr hY.le)
    _ = (2 * (H : ℝ)) / Y := by rw [law.real_const]; ring

/-- Eventual existence of the exact rational-affine `LocalGrid` with
`H_a = ⌈10 log_{Q_a} N⌉`, `h_* = ⌈5 log_Q N⌉`, and `T_* ∈ [N^5, Q N^5)`. -/
theorem eventually_rationalAffineGrid {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hepsSmall : epsilon ≤ 1 / 100)
    (hheight : ∀ a, fixed.heightScale a = 10) :
    ∀ᶠ N : ℝ in atTop, ∃ grid : LocalGrid fixed epsilon N,
      (∀ a, N ^ (10 : ℝ) ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ grid.lowerHeight a ∧
        (localBaseRadix fixed epsilon N a : ℝ) ^ grid.lowerHeight a <
          (localRadix fixed epsilon N : ℝ) * N ^ (10 : ℝ)) ∧
      N ^ (5 : ℝ) ≤ (grid.targetModulus : ℝ) ∧
      (grid.targetModulus : ℝ) < (localRadix fixed epsilon N : ℝ) * N ^ (5 : ℝ) ∧
      (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon ∧
      N ^ (epsilon / 2) ≤ (localRadix fixed epsilon N : ℝ) ∧
      (∀ a, 2 ≤ localBaseRadix fixed epsilon N a) ∧
      (∀ a, (localBaseRadix fixed epsilon N a : ℝ) ≤ (localRadix fixed epsilon N : ℝ)) ∧
      (∀ a, (localRadix fixed epsilon N : ℝ) / (shape.base a : ℝ) <
        (localBaseRadix fixed epsilon N a : ℝ)) ∧
      (∀ a, (localUpperHeight fixed epsilon N a : ℝ) ≤
        4 * fixed.windowLength / epsilon + 2) := by
  let qstar := shape.base fixed.reference.2.1
  have hqstar2 : 2 ≤ qstar := shape.base_ge_two _
  have hlog_qstar : 0 < Real.log (qstar : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < qstar by omega))
  let maxBaseNat : ℕ := Finset.univ.sup' ⟨fixed.reference.2.1, Finset.mem_univ _⟩ shape.base
  let maxBase : ℝ := (maxBaseNat : ℝ)
  have hmaxBaseNat2 : 2 ≤ maxBaseNat :=
    hqstar2.trans (Finset.le_sup' shape.base (Finset.mem_univ _))
  have hmaxBase_pos : 0 < maxBase := Nat.cast_pos.mpr (by omega)
  have hbase_le (a : Fin shape.baseCount) : (shape.base a : ℝ) ≤ maxBase :=
    Nat.cast_le.mpr (Finset.le_sup' shape.base (Finset.mem_univ a))
  filter_upwards [eventually_ge_atTop (max ((qstar : ℝ) ^ (2 / epsilon)) (maxBase ^ (4 / epsilon)))]
    with N hN
  have hN_q : (qstar : ℝ) ^ (2 / epsilon) ≤ N := (le_max_left _ _).trans hN
  have hN_b : maxBase ^ (4 / epsilon) ≤ N := (le_max_right _ _).trans hN
  have hmaxBase2 : 2 ≤ maxBase := by
    change (2 : ℝ) ≤ (maxBaseNat : ℝ); exact_mod_cast hmaxBaseNat2
  have hN_gt1 : 1 < N := by
    have : (1 : ℝ) < (qstar : ℝ) ^ (2 / epsilon) :=
      Real.one_lt_rpow (by exact_mod_cast (show 1 < qstar by omega)) (by positivity)
    linarith
  have hN_pos : 0 < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN_gt1
  -- Bounds on Q = localRadix fixed epsilon N
  let expQ : ℝ := epsilon * (Real.log N / Real.log (qstar : ℝ))
  have hexpQ_ge2 : 2 ≤ expQ := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hN_q
    rw [Real.log_rpow (by positivity)] at hlog
    dsimp [expQ]
    rw [← mul_div_assoc, le_div_iff₀ hlog_qstar]
    have := mul_le_mul_of_nonneg_left hlog hepsilon.le
    have heq : epsilon * (2 / epsilon * Real.log (qstar : ℝ)) = 2 * Real.log (qstar : ℝ) := by
      field_simp [hepsilon.ne']
    linarith
  have hfloorQ_eq : ((Int.floor expQ).toNat : ℝ) = (Int.floor expQ : ℝ) := by
    have : 0 ≤ Int.floor expQ := Int.floor_nonneg.mpr (by linarith)
    exact_mod_cast Int.toNat_of_nonneg this
  have hQ_eq : (localRadix fixed epsilon N : ℝ) = (qstar : ℝ) ^ (Int.floor expQ : ℝ) := by
    unfold localRadix; rw [Nat.cast_pow, ← Real.rpow_natCast, hfloorQ_eq]
  have hQ_le : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
    rw [hQ_eq, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hN_pos]
    apply Real.exp_le_exp.mpr
    have hfl := Int.floor_le expQ
    have := mul_le_mul_of_nonneg_left hfl hlog_qstar.le
    dsimp [expQ] at this
    have heq : Real.log (qstar : ℝ) * (epsilon * (Real.log N / Real.log (qstar : ℝ))) =
        epsilon * Real.log N := by field_simp [hlog_qstar.ne']
    linarith
  have hQ_lb : N ^ (epsilon / 2) ≤ (localRadix fixed epsilon N : ℝ) := by
    rw [hQ_eq, Real.rpow_def_of_pos hN_pos, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < qstar)]
    apply Real.exp_le_exp.mpr
    have hfl : expQ - 1 ≤ (Int.floor expQ : ℝ) := by linarith [Int.lt_floor_add_one expQ]
    have hhalf : expQ / 2 ≤ (Int.floor expQ : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left hhalf hlog_qstar.le
    dsimp [expQ] at this
    have heq : Real.log (qstar : ℝ) * (epsilon * (Real.log N / Real.log (qstar : ℝ)) / 2) =
        epsilon / 2 * Real.log N := by field_simp [hlog_qstar.ne']
    linarith
  have hQ_gt_b (a : Fin shape.baseCount) : (shape.base a : ℝ) ^ (2 : ℝ) ≤ (localRadix fixed epsilon N : ℝ) := by
    have h1 : (shape.base a : ℝ) ^ (2 : ℝ) ≤ maxBase ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (hbase_le a) (by norm_num)
    have h2 : maxBase ^ (2 : ℝ) ≤ N ^ (epsilon / 2) := by
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hmaxBase_pos _) hN_b
      rw [Real.log_rpow hmaxBase_pos] at hlog
      rw [Real.rpow_def_of_pos hmaxBase_pos, Real.rpow_def_of_pos hN_pos]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ epsilon / 2)
      have heq : epsilon / 2 * (4 / epsilon * Real.log maxBase) = 2 * Real.log maxBase := by
        field_simp [hepsilon.ne']; ring
      linarith
    exact (h1.trans h2).trans hQ_lb
  -- Bounds on Q_a = localBaseRadix fixed epsilon N a
  have hQa_bounds (a : Fin shape.baseCount) :
      2 ≤ localBaseRadix fixed epsilon N a ∧
      (localBaseRadix fixed epsilon N a : ℝ) ≤ (localRadix fixed epsilon N : ℝ) ∧
      (localRadix fixed epsilon N : ℝ) / (shape.base a : ℝ) < (localBaseRadix fixed epsilon N a : ℝ) := by
    have hqa2 : 2 ≤ shape.base a := shape.base_ge_two a
    have hqaPos : (0 : ℝ) < shape.base a := by positivity
    have hlogqa : 0 < Real.log (shape.base a : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < shape.base a by omega))
    have hQpos : (0 : ℝ) < localRadix fixed epsilon N :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hQ_lb
    let ea : ℝ := Real.log (localRadix fixed epsilon N : ℝ) / Real.log (shape.base a : ℝ)
    have hea_ge2 : 2 ≤ ea := by
      dsimp [ea]; rw [le_div_iff₀ hlogqa]
      have h := Real.log_le_log (by positivity) (hQ_gt_b a)
      rwa [Real.log_rpow hqaPos] at h
    have hfl_eq : ((Int.floor ea).toNat : ℝ) = (Int.floor ea : ℝ) := by
      have : 0 ≤ Int.floor ea := Int.floor_nonneg.mpr (by linarith)
      exact_mod_cast Int.toNat_of_nonneg this
    have hQa_eq : (localBaseRadix fixed epsilon N a : ℝ) = (shape.base a : ℝ) ^ (Int.floor ea : ℝ) := by
      unfold localBaseRadix; rw [Nat.cast_pow, ← Real.rpow_natCast, hfl_eq]
    refine ⟨?_, ?_, ?_⟩
    · have hge2 : (shape.base a : ℝ) ≤ (localBaseRadix fixed epsilon N a : ℝ) := by
        rw [hQa_eq]
        have hbase1 : (1 : ℝ) ≤ (shape.base a : ℝ) := by exact_mod_cast (show 1 ≤ shape.base a by omega)
        have h1ea : (1 : ℝ) ≤ (Int.floor ea : ℝ) := by linarith [Int.lt_floor_add_one ea]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase1 h1ea
      exact_mod_cast (show (2 : ℝ) ≤ shape.base a by exact_mod_cast hqa2).trans hge2
    · rw [hQa_eq, Real.rpow_def_of_pos hqaPos, ← Real.exp_log hQpos]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (Int.floor_le ea) hlogqa.le
      dsimp [ea] at this
      have heq : Real.log (shape.base a : ℝ) *
          (Real.log (localRadix fixed epsilon N : ℝ) / Real.log (shape.base a : ℝ)) =
          Real.log (localRadix fixed epsilon N : ℝ) := by field_simp [hlogqa.ne']
      linarith
    · rw [hQa_eq, Real.rpow_def_of_pos hqaPos,
        show (localRadix fixed epsilon N : ℝ) / (shape.base a : ℝ) =
          Real.exp (Real.log (localRadix fixed epsilon N : ℝ) - Real.log (shape.base a : ℝ)) by
          rw [Real.exp_sub, Real.exp_log hQpos, Real.exp_log hqaPos]]
      apply Real.exp_lt_exp.mpr
      have := mul_lt_mul_of_pos_left (by linarith [Int.lt_floor_add_one ea] : ea - 1 < Int.floor ea) hlogqa
      dsimp [ea] at this
      have heq : Real.log (shape.base a : ℝ) *
          (Real.log (localRadix fixed epsilon N : ℝ) / Real.log (shape.base a : ℝ) - 1) =
          Real.log (localRadix fixed epsilon N : ℝ) - Real.log (shape.base a : ℝ) := by
        field_simp [hlogqa.ne']
      linarith
  have hQ_pos : (0 : ℝ) < localRadix fixed epsilon N :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hQ_lb
  have hlogQ_pos : 0 < Real.log (localRadix fixed epsilon N : ℝ) := by
    have : (2 : ℝ) ≤ (localRadix fixed epsilon N : ℝ) := by
      have h := hQa_bounds fixed.reference.2.1
      have h2 : (2 : ℝ) ≤ localBaseRadix fixed epsilon N fixed.reference.2.1 := by exact_mod_cast h.1
      linarith [h.2.1]
    exact Real.log_pos (by linarith)
  have hlogN_div_logQ : 1 / epsilon ≤ Real.log N / Real.log (localRadix fixed epsilon N : ℝ) ∧
      Real.log N / Real.log (localRadix fixed epsilon N : ℝ) ≤ 2 / epsilon := by
    have h1 := Real.log_le_log hQ_pos hQ_le
    rw [Real.log_rpow hN_pos] at h1
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hQ_lb
    rw [Real.log_rpow hN_pos] at h2
    constructor
    · rw [le_div_iff₀ hlogQ_pos]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / epsilon)
      field_simp [hepsilon.ne'] at this ⊢; linarith
    · rw [div_le_iff₀ hlogQ_pos]
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / epsilon)
      field_simp [hepsilon.ne'] at this ⊢; linarith
  have hlogQa_lb (a : Fin shape.baseCount) :
      Real.log (localRadix fixed epsilon N : ℝ) / 2 ≤ Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
    have h1 : (localRadix fixed epsilon N : ℝ) ^ (1 / 2 : ℝ) ≤ (localBaseRadix fixed epsilon N a : ℝ) := by
      have hdiv := (hQa_bounds a).2.2.le
      have hsq := hQ_gt_b a
      have hbase_le_sqrt : (shape.base a : ℝ) ≤ (localRadix fixed epsilon N : ℝ) ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul (by positivity)] at h
        norm_num at h; exact h
      have hquot : (localRadix fixed epsilon N : ℝ) ^ (1 / 2 : ℝ) ≤
          (localRadix fixed epsilon N : ℝ) / (shape.base a : ℝ) := by
        have hbase_pos : (0 : ℝ) < shape.base a := by
          exact_mod_cast (show 0 < shape.base a by have := shape.base_ge_two a; omega)
        rw [le_div_iff₀ hbase_pos]
        calc (localRadix fixed epsilon N : ℝ) ^ (1 / 2 : ℝ) * (shape.base a : ℝ)
            ≤ (localRadix fixed epsilon N : ℝ) ^ (1 / 2 : ℝ) *
                (localRadix fixed epsilon N : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hbase_le_sqrt (by positivity)
          _ = (localRadix fixed epsilon N : ℝ) := by
              rw [← Real.rpow_add hQ_pos]; norm_num
      exact hquot.trans hdiv
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hQ_pos _) h1
    rw [Real.log_rpow hQ_pos] at hlog
    linarith
  -- Construct exact heights H_a = ⌈10 log N / log Q_a⌉ and h_* = ⌈5 log N / log Q⌉
  let H (a : Fin shape.baseCount) : ℕ :=
    Nat.ceil (10 * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)))
  let hstar : ℕ := Nat.ceil (5 * (Real.log N / Real.log (localRadix fixed epsilon N : ℝ)))
  have hH_pos (a : Fin shape.baseCount) : 1 ≤ H a := by
    apply Nat.one_le_iff_ne_zero.mpr; intro hz
    have h0 := Nat.ceil_eq_zero.mp hz
    have hlogqa : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < localBaseRadix fixed epsilon N a by have := (hQa_bounds a).1; omega))
    have : 0 < 10 * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) := by positivity
    linarith
  have hhstar_pos : 1 ≤ hstar := by
    apply Nat.one_le_iff_ne_zero.mpr; intro hz
    have h0 := Nat.ceil_eq_zero.mp hz
    have : 0 < 5 * (Real.log N / Real.log (localRadix fixed epsilon N : ℝ)) := by positivity
    linarith
  have hQref : localBaseRadix fixed epsilon N fixed.reference.2.1 = localRadix fixed epsilon N := by
    exact Drawing.localBaseRadix_reference fixed epsilon N
  have hhstar_le : hstar ≤ H fixed.reference.2.1 := by
    apply Nat.ceil_mono
    rw [hQref]
    have : 0 ≤ Real.log N / Real.log (localRadix fixed epsilon N : ℝ) := by positivity
    linarith
  let M0 : ℕ := ∏ a : Fin shape.baseCount, localBaseRadix fixed epsilon N a ^ H a
  have hM0_pos : 1 ≤ M0 := Finset.prod_pos fun a _ =>
    pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (hQa_bounds a).1) _
  let grid : LocalGrid fixed epsilon N :=
    { lowerHeight := H
      lowerHeight_pos := hH_pos
      lowerHeight_near := fun a => by
        rw [hheight a, abs_le]
        have h1 := Nat.le_ceil (10 * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)))
        have h2 := Nat.ceil_lt_add_one (show 0 ≤ 10 * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) by
          have : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < localBaseRadix fixed epsilon N a by have := (hQa_bounds a).1; omega))
          positivity)
        have hd : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
        constructor <;> linarith
      retainedHeight := hstar
      retainedHeight_pos := hhstar_pos
      retainedHeight_le := hhstar_le
      commonModulus := M0
      commonModulus_pos := hM0_pos
      lowerModulus_dvd := fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a) }
  refine ⟨grid, ?_, ?_, ?_, hQ_le, hQ_lb, fun a => (hQa_bounds a).1,
    fun a => (hQa_bounds a).2.1, fun a => (hQa_bounds a).2.2, ?_⟩
  · intro a
    have hQaPos : (0 : ℝ) < localBaseRadix fixed epsilon N a := by
      have := (hQa_bounds a).1; positivity
    have hlogQa : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < localBaseRadix fixed epsilon N a by have := (hQa_bounds a).1; omega))
    have hratio : 0 ≤ 10 * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) := by positivity
    constructor
    · rw [Real.rpow_def_of_pos hN_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hQaPos]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (Nat.le_ceil _ : _ ≤ (H a : ℝ)) hlogQa.le
      have heq : Real.log (localBaseRadix fixed epsilon N a : ℝ) *
          (10 * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))) =
          Real.log N * 10 := by field_simp [hlogQa.ne']
      linarith
    · rw [← Real.rpow_natCast, Real.rpow_def_of_pos hQaPos,
        show (localRadix fixed epsilon N : ℝ) * N ^ (10 : ℝ) =
          Real.exp (Real.log (localRadix fixed epsilon N : ℝ) + Real.log N * 10) by
          rw [Real.exp_add, Real.exp_log hQ_pos, Real.rpow_def_of_pos hN_pos]]
      apply Real.exp_lt_exp.mpr
      have hlt := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hratio) hlogQa
      have heq : Real.log (localBaseRadix fixed epsilon N a : ℝ) *
          (10 * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) + 1) =
          Real.log N * 10 + Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
        field_simp [hlogQa.ne']
      have hlog_le : Real.log (localBaseRadix fixed epsilon N a : ℝ) ≤
          Real.log (localRadix fixed epsilon N : ℝ) := Real.log_le_log hQaPos (hQa_bounds a).2.1
      linarith
  · rw [LocalGrid.targetModulus, Nat.cast_pow, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hN_pos, Real.rpow_def_of_pos hQ_pos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil _ : _ ≤ (hstar : ℝ)) hlogQ_pos.le
    have heq : Real.log (localRadix fixed epsilon N : ℝ) *
        (5 * (Real.log N / Real.log (localRadix fixed epsilon N : ℝ))) = Real.log N * 5 := by
      field_simp [hlogQ_pos.ne']
    linarith
  · rw [LocalGrid.targetModulus, Nat.cast_pow, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hQ_pos,
      show (localRadix fixed epsilon N : ℝ) * N ^ (5 : ℝ) =
        Real.exp (Real.log (localRadix fixed epsilon N : ℝ) + Real.log N * 5) by
        rw [Real.exp_add, Real.exp_log hQ_pos, Real.rpow_def_of_pos hN_pos]]
    apply Real.exp_lt_exp.mpr
    have hlt := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 5 * (Real.log N / Real.log (localRadix fixed epsilon N : ℝ)))) hlogQ_pos
    have heq : Real.log (localRadix fixed epsilon N : ℝ) *
        (5 * (Real.log N / Real.log (localRadix fixed epsilon N : ℝ)) + 1) =
        Real.log N * 5 + Real.log (localRadix fixed epsilon N : ℝ) := by
      field_simp [hlogQ_pos.ne']
    linarith
  · intro a
    have hlogQa : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < localBaseRadix fixed epsilon N a by have := (hQa_bounds a).1; omega))
    have hwin_pos : 0 < fixed.windowLength :=
      lt_trans (by linarith [fixed.heightScale_pos a] : 0 < fixed.heightScale a + 1) (fixed.windowLength_large a)
    have hratio : 0 ≤ fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) := by
      positivity
    have hup_cast : (localUpperHeight fixed epsilon N a : ℝ) =
        (Int.ceil (fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))) : ℝ) := by
      unfold localUpperHeight
      have : 0 ≤ Int.ceil (fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))) :=
        Int.ceil_nonneg hratio
      exact_mod_cast Int.toNat_of_nonneg this
    rw [hup_cast]
    have hceil_lt := Int.ceil_lt_add_one
      (fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)))
    have hdiv_le : Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ) ≤
        2 * (Real.log N / Real.log (localRadix fixed epsilon N : ℝ)) := by
      have := div_le_div_of_nonneg_left hlogN.le (by positivity : 0 < Real.log (localRadix fixed epsilon N : ℝ) / 2)
        (hlogQa_lb a)
      linarith [show Real.log N / (Real.log (localRadix fixed epsilon N : ℝ) / 2) =
        2 * (Real.log N / Real.log (localRadix fixed epsilon N : ℝ)) by field_simp [hlogQ_pos.ne']]
    have hprod_le : fixed.windowLength * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) ≤
        4 * fixed.windowLength / epsilon := by
      calc _ ≤ fixed.windowLength * (2 * (Real.log N / Real.log (localRadix fixed epsilon N : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_le hwin_pos.le
        _ ≤ fixed.windowLength * (2 * (2 / epsilon)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogN_div_logQ.2 (by norm_num)) hwin_pos.le
        _ = 4 * fixed.windowLength / epsilon := by ring
    linarith

end

end GelfondSarnak.Transfer
