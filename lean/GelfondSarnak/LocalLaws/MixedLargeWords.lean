import GelfondSarnak.LocalLaws.MixedLargeChain
import GelfondSarnak.LocalLaws.MixedLargeZMain
import GelfondSarnak.LocalLaws.MixedBasic
import GelfondSarnak.Foundation.Characters
import GelfondSarnak.Power.PowerGlobalConclusion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Corollary `cllt:jointwords`

Paper, Appendix `pisot-laws.tex`, Corollary `cllt:jointwords` (Joint words): finite Fourier
inversion of the residue conditions on `z(P(n+j)) mod m_z` (`j ∈ S_z`) and on
`s_{q_a}(P(n+j)) mod m_a` (`j ∈ S_a`). The trivial character gives the main term
`B(X) m_z^{-|S_z|} ∏_a m_a^{-|S_a|}`; a character with a nonzero Zeckendorf frequency is bounded by
Theorem `cllt:jointlarge` (eq. `cllt:jointbound`); a character with only ordinary frequencies is
bounded, for `s ≥ 2`, by Theorem B of the paper (`b:digital-estimate`, through
`PowerTransfer.allInputs_globalDigitalEstimate`, the input of `MainTheorems.digitalEstimateTheorem`), and for
`s = 1`, `r = 1`, `S_z = S_1 = {0}` by the last sentence of `cllt:jointlarge`. The condition
`gcd(m_a, q_a − 1) = 1` makes the ordinary frequencies active.

* `mw_fourier_bound`: the Fourier inversion, error `max_{h ≠ 0} |∑_{n ≤ X} h(n) f_h(n)|`;
* `MixedJointWordsTwoStatement`: the corollary for `s ≥ 2` (its first sentence);
* `mixedJointWordsTwo_of`, `mixedJointWords_of`;
* `mixedJointWordsTwo_holds : MixedJointWordsTwoStatement` (with `mixedJointLarge_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets Finset Filter

/-! ## The residue characters -/

/-- The index set of the residue conditions: `S_z ⊔ ⨆_a S_a`. -/
abbrev mwIdx (Sz : Finset ℕ) {r : ℕ} (S : Fin r → Finset ℕ) : Type :=
  {j // j ∈ Sz} ⊕ (Σ a : Fin r, {j // j ∈ S a})

/-- The modulus of a residue condition. -/
def mwMod (Sz : Finset ℕ) {r : ℕ} (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) :
    mwIdx Sz S → ℕ :=
  Sum.elim (fun _ => mz) (fun p => m p.1)

/-- The digit value of a residue condition at `n`. -/
def mwVal (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
    (n : ℕ) : mwIdx Sz S → ℕ :=
  Sum.elim (fun j => zeckZ (intEval P (n + j.1))) (fun p => ordZ (q p.1) (intEval P (n + p.2.1)))

/-- The prescribed residue of a condition. -/
def mwRho (Sz : Finset ℕ) {r : ℕ} (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ)
    (ρz : ℕ → ZMod mz) (ρ : (a : Fin r) → ℕ → ZMod (m a)) :
    (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)
  | Sum.inl j => ρz j.1
  | Sum.inr p => ρ p.1 p.2.1

/-- The Zeckendorf frequencies `θ_j = h_j / m_z` of a residue character. -/
def mwTheta (Sz : Finset ℕ) {r : ℕ} (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ)
    (h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)) (j : ℕ) : ℝ :=
  if hj : j ∈ Sz then ((h (Sum.inl ⟨j, hj⟩)).val : ℝ) / mz else 0

/-- The ordinary frequencies `α_{aj} = h_{aj} / m_a` of a residue character. -/
def mwAlpha (Sz : Finset ℕ) {r : ℕ} (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ)
    (h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)) (a : Fin r) (j : ℕ) : ℝ :=
  if hj : j ∈ S a then ((h (Sum.inr ⟨a, ⟨j, hj⟩⟩)).val : ℝ) / m a else 0

/-- The cut `[1, X]` with modulus one. -/
def mwCut (X : ℝ) : ProgressionCut := ⟨1, X, 0, 1, le_rfl⟩

/-- The phase factor `∏_i e(-h_i ρ_i / m_i)` of a residue character. -/
def mwChar (Sz : Finset ℕ) {r : ℕ} (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ)
    [∀ i, NeZero (mwMod Sz S mz m i)] (ρz : ℕ → ZMod mz) (ρ : (a : Fin r) → ℕ → ZMod (m a))
    (h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)) : ℂ :=
  ∏ i, ZMod.stdAddChar (-(h i * mwRho Sz S mz m ρz ρ i))

/-- The character sum `∑_{n ≤ X} h(n) f_h(n)` of a residue character. -/
def mwSum (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
    (mz : ℕ) (m : Fin r → ℕ) (ps : Bool) (X : ℝ)
    (h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)) : ℂ :=
  mixedCharSum P q Sz S (mwTheta Sz S mz m h) (mwAlpha Sz S mz m h) 0 (sampleWeight ps)
    (mwCut X) X

/-- The character `eR` is `e` (copy of `PisotNumeration.eR_eq_e`, file `CAperPhase`). -/
theorem mw_eR_eq_e (t : ℝ) : eR t = e t := by
  rw [eR, e_eq_exp]
  congr 1
  push_cast
  ring

theorem mwCut_indices {X : ℝ} (hX : 0 ≤ X) : (mwCut X).indices ⌊X⌋₊ = Finset.Icc 1 ⌊X⌋₊ := by
  unfold ProgressionCut.indices
  apply Finset.filter_true_of_mem
  intro n hn
  rw [Finset.mem_Icc] at hn
  refine ⟨?_, ?_, ?_⟩
  · show (1 : ℝ) ≤ n
    exact_mod_cast hn.1
  · show (n : ℝ) ≤ X
    exact (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hX)
  · show Int.ModEq ((1 : ℕ) : ℤ) (n : ℤ) 0
    rw [Nat.cast_one]
    exact Int.modEq_one

theorem mw_sampleSum (ps : Bool) (X : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (sampleWeight ps).value n = sampleSize ps X := by
  cases ps with
  | false =>
    simp only [sampleWeight, sampleSize, Bool.false_eq_true, if_false, ArithmeticWeight.value]
    rw [Finset.sum_congr rfl (fun n hn => if_neg (by rw [Finset.mem_Icc] at hn; omega)),
      Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    simp
  | true =>
    simp only [sampleWeight, sampleSize, if_true, ArithmeticWeight.value, primeCount]
    rw [Finset.sum_boole]

theorem mw_weight_le (ps : Bool) (n : ℕ) : ‖((sampleWeight ps).value n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  cases ps <;> simp only [sampleWeight, Bool.false_eq_true, if_false, if_true,
    ArithmeticWeight.value] <;> split_ifs <;> norm_num

theorem mw_phase_norm (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ) (n : ℕ) :
    ‖mixedPhase P q Sz S θ α D n‖ = 1 := by
  rw [mixedPhase, mw_eR_eq_e, norm_e]

/-- The trivial bound `|∑_{n ≤ X} h(n) f(n)| ≤ X`. -/
theorem mw_trivial (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ) (ps : Bool)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖mixedCharSum P q Sz S θ α D (sampleWeight ps) (mwCut X) X‖ ≤ X := by
  unfold mixedCharSum
  rw [mwCut_indices hX]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ))
    (fun n _ => ?_)).trans ?_)
  · rw [norm_mul, mw_phase_norm, mul_one]
    exact mw_weight_le ps n
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le hX

/-- `mixedCharSum` depends only on the frequencies at the positions. -/
theorem mw_charSum_congr (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) {θ θ' : ℕ → ℝ} {α α' : Fin r → ℕ → ℝ} (D : Polynomial ℝ)
    (w : ArithmeticWeight) (cut : ProgressionCut) (X : ℝ) (hθ : ∀ j ∈ Sz, θ j = θ' j)
    (hα : ∀ a, ∀ j ∈ S a, α a j = α' a j) :
    mixedCharSum P q Sz S θ α D w cut X = mixedCharSum P q Sz S θ' α' D w cut X := by
  unfold mixedCharSum
  refine Finset.sum_congr rfl (fun n _ => ?_)
  unfold mixedPhase
  have h1 : ∑ j ∈ Sz, θ j * (zeckZ (intEval P (n + j)) : ℝ) =
      ∑ j ∈ Sz, θ' j * (zeckZ (intEval P (n + j)) : ℝ) :=
    Finset.sum_congr rfl (fun j hj => by rw [hθ j hj])
  have h2 : ∑ a : Fin r, ∑ j ∈ S a, α a j * (ordZ (q a) (intEval P (n + j)) : ℝ) =
      ∑ a : Fin r, ∑ j ∈ S a, α' a j * (ordZ (q a) (intEval P (n + j)) : ℝ) :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j hj => by rw [hα a j hj]))
  rw [h1, h2]

/-! ## Fourier inversion -/

theorem mw_phase (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) [∀ i, NeZero (mwMod Sz S mz m i)]
    (h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)) (n : ℕ) :
    ∏ i, ZMod.stdAddChar (h i * ((mwVal P q Sz S n i : ℕ) : ZMod (mwMod Sz S mz m i))) =
      mixedPhase P q Sz S (mwTheta Sz S mz m h) (mwAlpha Sz S mz m h) 0 n := by
  rw [Finset.prod_congr rfl (fun i _ => stdAddChar_mul_natCast_eq_e (mwMod Sz S mz m i) (h i)
    (mwVal P q Sz S n i)), ← e_sum, mixedPhase, mw_eR_eq_e, Polynomial.eval_zero, zero_add,
    Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 2
  · rw [← Finset.sum_coe_sort Sz]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mwTheta, dif_pos j.2]
    rfl
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_coe_sort (S a)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mwAlpha, dif_pos j.2]
    rfl

theorem mw_term (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) [∀ i, NeZero (mwMod Sz S mz m i)]
    (ρz : ℕ → ZMod mz) (ρ : (a : Fin r) → ℕ → ZMod (m a)) (n : ℕ) (C : Prop)
    {hdec : Decidable C}
    (hC : C ↔ ∀ i, ((mwVal P q Sz S n i : ℕ) : ZMod (mwMod Sz S mz m i)) =
      mwRho Sz S mz m ρz ρ i) :
    (if C then (1 : ℂ) else 0) = (∏ i, (mwMod Sz S mz m i : ℂ))⁻¹ *
      ∑ h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i),
        mwChar Sz S mz m ρz ρ h *
          mixedPhase P q Sz S (mwTheta Sz S mz m h) (mwAlpha Sz S mz m h) 0 n := by
  have h1 : (if C then (1 : ℂ) else 0) = ∏ i, (if ((mwVal P q Sz S n i : ℕ) :
      ZMod (mwMod Sz S mz m i)) = mwRho Sz S mz m ρz ρ i then (1 : ℂ) else 0) := by
    by_cases hc : C
    · rw [if_pos hc]
      exact (Finset.prod_eq_one fun i _ => if_pos ((hC.mp hc) i)).symm
    · rw [if_neg hc]
      obtain ⟨i, hi⟩ := not_forall.mp (fun h => hc (hC.mpr h))
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  rw [h1, Finset.prod_congr rfl (fun i _ => residue_indicator_eq_fourier (mwMod Sz S mz m i)
    ((mwVal P q Sz S n i : ℕ) : ZMod (mwMod Sz S mz m i)) (mwRho Sz S mz m ρz ρ i)),
    Finset.prod_mul_distrib, Fintype.prod_sum, Finset.prod_inv_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [mwChar, ← mw_phase P q Sz S mz m h n, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  exact mul_comm _ _

theorem mw_prod_mod (Sz : Finset ℕ) {r : ℕ} (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) :
    ∏ i, (mwMod Sz S mz m i : ℝ) = (mz : ℝ) ^ Sz.card * ∏ a, (m a : ℝ) ^ (S a).card := by
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  simp only [mwMod, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe]

theorem mw_count_eq (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) [∀ i, NeZero (mwMod Sz S mz m i)]
    (ρz : ℕ → ZMod mz) (ρ : (a : Fin r) → ℕ → ZMod (m a)) (ps : Bool) {X : ℝ} (hX : 0 ≤ X) :
    ((mixedWordCount P q Sz S mz m ρz ρ ps X : ℝ) : ℂ) = (∏ i, (mwMod Sz S mz m i : ℂ))⁻¹ *
      ∑ h, mwChar Sz S mz m ρz ρ h * mwSum P q Sz S mz m ps X h := by
  unfold mixedWordCount
  rw [Complex.ofReal_sum]
  have hcond : ∀ n, ((∀ j ∈ Sz, ((zeckZ (intEval P (n + j)) : ℕ) : ZMod mz) = ρz j) ∧
      (∀ a : Fin r, ∀ j ∈ S a, ((ordZ (q a) (intEval P (n + j)) : ℕ) : ZMod (m a)) = ρ a j)) ↔
      ∀ i, ((mwVal P q Sz S n i : ℕ) : ZMod (mwMod Sz S mz m i)) = mwRho Sz S mz m ρz ρ i := by
    intro n
    constructor
    · rintro ⟨h1, h2⟩ (j | ⟨a, j⟩)
      · exact h1 j.1 j.2
      · exact h2 a j.1 j.2
    · intro h
      exact ⟨fun j hj => h (Sum.inl ⟨j, hj⟩), fun a j hj => h (Sum.inr ⟨a, ⟨j, hj⟩⟩)⟩
  calc _ = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i),
        ((sampleWeight ps).value n : ℂ) * ((∏ i, (mwMod Sz S mz m i : ℂ))⁻¹ *
          (mwChar Sz S mz m ρz ρ h *
            mixedPhase P q Sz S (mwTheta Sz S mz m h) (mwAlpha Sz S mz m h) 0 n)) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
          mw_term P q Sz S mz m ρz ρ n _ (hcond n), Finset.mul_sum, Finset.mul_sum]
    _ = ∑ h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i), ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ((sampleWeight ps).value n : ℂ) * ((∏ i, (mwMod Sz S mz m i : ℂ))⁻¹ *
          (mwChar Sz S mz m ρz ρ h *
            mixedPhase P q Sz S (mwTheta Sz S mz m h) (mwAlpha Sz S mz m h) 0 n)) :=
        Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [mwSum, mixedCharSum, mwCut_indices hX, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        ring

/-- The finite Fourier inversion: the error of the joint word count is at most the largest
nontrivial character sum. -/
theorem mw_fourier_bound (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) (hmz : 2 ≤ mz) (hm : ∀ a, 2 ≤ m a)
    (ρz : ℕ → ZMod mz) (ρ : (a : Fin r) → ℕ → ZMod (m a)) (ps : Bool) {X : ℝ} (hX : 0 ≤ X)
    {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i), h ≠ 0 →
      ‖mwSum P q Sz S mz m ps X h‖ ≤ E) :
    |mixedWordCount P q Sz S mz m ρz ρ ps X -
        sampleSize ps X * ((mz : ℝ) ^ Sz.card)⁻¹ * ∏ a : Fin r, ((m a : ℝ) ^ (S a).card)⁻¹| ≤
      E := by
  have hM2 : ∀ i, 2 ≤ mwMod Sz S mz m i := by
    intro i
    rcases i with j | p
    · exact hmz
    · exact hm p.1
  have : ∀ i, NeZero (mwMod Sz S mz m i) := fun i => ⟨by have := hM2 i; omega⟩
  have hMpos : (0 : ℝ) < ∏ i, (mwMod Sz S mz m i : ℝ) :=
    Finset.prod_pos (fun i _ => by have := hM2 i; positivity)
  have hMC : (∏ i, (mwMod Sz S mz m i : ℂ)) = ((∏ i, (mwMod Sz S mz m i : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  have hc0 : mwChar Sz S mz m ρz ρ 0 = 1 := by
    simp only [mwChar, Pi.zero_apply, zero_mul, neg_zero, AddChar.map_zero_eq_one,
      Finset.prod_const_one]
  have hS0 : mwSum P q Sz S mz m ps X 0 = (sampleSize ps X : ℂ) := by
    rw [mwSum, mixedCharSum, mwCut_indices hX, ← mw_sampleSum ps X, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← mw_phase P q Sz S mz m 0 n]
    simp only [Pi.zero_apply, zero_mul, AddChar.map_zero_eq_one, Finset.prod_const_one, mul_one]
  have hmain : sampleSize ps X * ((mz : ℝ) ^ Sz.card)⁻¹ *
      ∏ a : Fin r, ((m a : ℝ) ^ (S a).card)⁻¹ =
      (∏ i, (mwMod Sz S mz m i : ℝ))⁻¹ * sampleSize ps X := by
    rw [mw_prod_mod, mul_inv, Finset.prod_inv_distrib]
    ring
  have hdiff : ((mixedWordCount P q Sz S mz m ρz ρ ps X -
      sampleSize ps X * ((mz : ℝ) ^ Sz.card)⁻¹ *
        ∏ a : Fin r, ((m a : ℝ) ^ (S a).card)⁻¹ : ℝ) : ℂ) =
      (∏ i, (mwMod Sz S mz m i : ℂ))⁻¹ *
        ∑ h ∈ Finset.univ.erase 0, mwChar Sz S mz m ρz ρ h * mwSum P q Sz S mz m ps X h := by
    rw [Complex.ofReal_sub, mw_count_eq P q Sz S mz m ρz ρ ps hX, hmain,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), hc0, hS0, hMC]
    push_cast
    ring
  have hcn : ∀ h, ‖mwChar Sz S mz m ρz ρ h‖ = 1 := by
    intro h
    rw [mwChar, norm_prod]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [stdAddChar_eq_e, norm_e]
  have hcard : ((Finset.univ.erase
      (0 : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i))).card : ℝ) ≤
      ∏ i, (mwMod Sz S mz m i : ℝ) := by
    have h1 := Finset.card_erase_le (s := (Finset.univ :
      Finset ((i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)))) (a := 0)
    rw [Finset.card_univ, Fintype.card_pi] at h1
    simp only [ZMod.card] at h1
    exact_mod_cast h1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, hMC, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hMpos]
  calc (∏ i, (mwMod Sz S mz m i : ℝ))⁻¹ *
        ‖∑ h ∈ Finset.univ.erase 0, mwChar Sz S mz m ρz ρ h * mwSum P q Sz S mz m ps X h‖
      ≤ (∏ i, (mwMod Sz S mz m i : ℝ))⁻¹ * ∑ _h ∈ Finset.univ.erase
          (0 : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)), E := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum (fun h hh => ?_))) (inv_nonneg.mpr hMpos.le)
        rw [norm_mul, hcn, one_mul]
        exact hE h (Finset.ne_of_mem_erase hh)
    _ = (∏ i, (mwMod Sz S mz m i : ℝ))⁻¹ *
          ((Finset.univ.erase
            (0 : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i))).card : ℝ) * E := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (∏ i, (mwMod Sz S mz m i : ℝ))⁻¹ * (∏ i, (mwMod Sz S mz m i : ℝ)) * E := by
        gcongr
    _ = E := by rw [inv_mul_cancel₀ hMpos.ne', one_mul]

/-! ## Uniform constants and the logarithmic factors -/

/-- Uniform constants over a finite set of characters. -/
theorem mw_uniform {ι : Type} (s : Finset ι) (Prp : ℝ → ℝ → ι → Prop)
    (hmono : ∀ c c' C C' i, 0 < c' → c' ≤ c → C ≤ C' → 0 ≤ C → Prp c C i → Prp c' C' i)
    (h : ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ Prp c C i) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ s, Prp c C i := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact ⟨1, one_pos, 0, le_rfl, fun i hi => by simp at hi⟩
  · intro a s _ ih h
    obtain ⟨c₁, hc₁, C₁, hC₁, h₁⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨c₂, hc₂, C₂, hC₂, h₂⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max C₁ C₂, le_max_of_le_left hC₁, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hmono _ _ _ _ _ (lt_min hc₁ hc₂) (min_le_right _ _) (le_max_right _ _) hC₂ h₂
    · exact hmono _ _ _ _ _ (lt_min hc₁ hc₂) (min_le_left _ _) (le_max_left _ _) hC₁ (h₁ i hi)

/-- `X log^a(2X) X^{-κ} ≪ X^{1-κ/2}`. -/
theorem mw_log_absorb {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X →
      X * Real.log (2 * X) ^ a * X ^ (-κ) ≤ C * X ^ (1 - κ / 2) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = κ / (2 * (a + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact div_pos hκ (by linarith)
  have hC0 : 0 ≤ (2 : ℝ) ^ (ε * a) / ε ^ a :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hε0.le _)
  refine ⟨(2 : ℝ) ^ (ε * a) / ε ^ a, hC0, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have h2X : 0 < 2 * X := by linarith
  have hlog0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 * X) ≤ (2 * X) ^ ε / ε := Real.log_le_rpow_div h2X.le hε0
  have h1 : Real.log (2 * X) ^ a ≤ ((2 * X) ^ ε / ε) ^ a := Real.rpow_le_rpow hlog0 hlog ha
  have h2 : ((2 * X) ^ ε / ε) ^ a = (2 : ℝ) ^ (ε * a) / ε ^ a * X ^ (ε * a) := by
    rw [Real.div_rpow (Real.rpow_nonneg h2X.le _) hε0.le, ← Real.rpow_mul h2X.le,
      Real.mul_rpow (by norm_num) hX0.le]
    ring
  have hεa : ε * a ≤ κ / 2 := by
    have h3 : ε * (a + 1) = κ / 2 := by
      rw [hε]
      field_simp
    nlinarith
  have h3 : X ^ (ε * a) ≤ X ^ (κ / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) hεa
  have h4 : Real.log (2 * X) ^ a ≤ (2 : ℝ) ^ (ε * a) / ε ^ a * X ^ (κ / 2) := by
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hC0)
  calc X * Real.log (2 * X) ^ a * X ^ (-κ)
      ≤ X * ((2 : ℝ) ^ (ε * a) / ε ^ a * X ^ (κ / 2)) * X ^ (-κ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0.le _)
        exact mul_le_mul_of_nonneg_left h4 hX0.le
    _ = (2 : ℝ) ^ (ε * a) / ε ^ a * X ^ (1 - κ / 2) := by
        rw [show (1 : ℝ) - κ / 2 = 1 + κ / 2 + -κ by ring, Real.rpow_add hX0,
          Real.rpow_add hX0, Real.rpow_one]
        ring

/-- A bound for large `X` and the trivial bound give a bound for all `X ≥ 2`. -/
theorem mw_small {f : ℝ → ℝ} {c C X₀ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 ≤ C)
    (hX₀ : 1 ≤ X₀) (hbig : ∀ X : ℝ, X₀ ≤ X → f X ≤ C * X ^ (1 - c))
    (htriv : ∀ X : ℝ, 2 ≤ X → f X ≤ X) :
    ∀ X : ℝ, 2 ≤ X → f X ≤ (C + X₀) * X ^ (1 - c) := by
  intro X hX
  have hX0 : 0 < X := by linarith
  have hXp : 0 ≤ X ^ (1 - c) := Real.rpow_nonneg hX0.le _
  by_cases hXX : X₀ ≤ X
  · exact (hbig X hXX).trans (mul_le_mul_of_nonneg_right (by linarith) hXp)
  · push Not at hXX
    have h1 : X = X ^ c * X ^ (1 - c) := by
      rw [← Real.rpow_add hX0, show c + (1 - c) = 1 by ring, Real.rpow_one]
    have h2 : X ^ c ≤ X₀ ^ c := Real.rpow_le_rpow hX0.le hXX.le hc.le
    have h3 : X₀ ^ c ≤ X₀ := by
      calc X₀ ^ c ≤ X₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX₀ hc1
        _ = X₀ := Real.rpow_one X₀
    refine (htriv X hX).trans ?_
    calc X = X ^ c * X ^ (1 - c) := h1
      _ ≤ X₀ * X ^ (1 - c) := mul_le_mul_of_nonneg_right (h2.trans h3) hXp
      _ ≤ (C + X₀) * X ^ (1 - c) := mul_le_mul_of_nonneg_right (by linarith) hXp

/-- `exp(-c log X) = X^{-c}`. -/
theorem mw_exp_log {X c : ℝ} (hX : 0 < X) : Real.exp (-(c * Real.log X)) = X ^ (-c) := by
  rw [Real.rpow_def_of_pos hX]
  ring_nf

/-! ## The bound for one nontrivial character -/

/-- The bound for one character sum, uniformly in `X ≥ 2`. -/
def mwBd (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
    (mz : ℕ) (m : Fin r → ℕ) (ps : Bool) (h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i))
    (c C : ℝ) : Prop :=
  ∀ X : ℝ, 2 ≤ X → ‖mwSum P q Sz S mz m ps X h‖ ≤ C * X ^ (1 - c)

theorem mwBd_mono (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) (ps : Bool) :
    ∀ c c' C C' h, 0 < c' → c' ≤ c → C ≤ C' → 0 ≤ C → mwBd P q Sz S mz m ps h c C →
      mwBd P q Sz S mz m ps h c' C' := by
  intro c c' C C' h _ hcc hCC hC hb X hX
  refine (hb X hX).trans ?_
  exact mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    (Real.rpow_nonneg (by linarith) _) (hC.trans hCC)

/-- A bound `C X log⁶(2X) exp(-c δ² log X)` with `δ > 0` gives a power saving. -/
theorem mw_bd_of_large (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) (ps : Bool)
    (h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)) {c C δ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hδ : 0 < δ)
    (hb : ∀ X : ℝ, 2 ≤ X → ‖mwSum P q Sz S mz m ps X h‖ ≤
      C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * δ ^ 2 * Real.log X))) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C' : ℝ, 0 ≤ C' ∧ mwBd P q Sz S mz m ps h c' C' := by
  have hκ : 0 < c * δ ^ 2 := by positivity
  obtain ⟨C₂, hC₂, hlog⟩ := mw_log_absorb (a := ((6 : ℕ) : ℝ)) (Nat.cast_nonneg 6) hκ
  refine ⟨c * δ ^ 2 / 2, by positivity, C * C₂, mul_nonneg hC hC₂, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  refine (hb X hX).trans ?_
  rw [mw_exp_log hX0]
  have h6 : Real.log (2 * X) ^ 6 = Real.log (2 * X) ^ ((6 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
  have := hlog X hX
  rw [h6]
  calc C * X * Real.log (2 * X) ^ ((6 : ℕ) : ℝ) * X ^ (-(c * δ ^ 2))
      = C * (X * Real.log (2 * X) ^ ((6 : ℕ) : ℝ) * X ^ (-(c * δ ^ 2))) := by ring
    _ ≤ C * (C₂ * X ^ (1 - c * δ ^ 2 / 2)) := mul_le_mul_of_nonneg_left this hC
    _ = C * C₂ * X ^ (1 - c * δ ^ 2 / 2) := by ring

/-- A nonzero residue `k` mod `m` gives `‖k/m‖ > 0`. -/
theorem mw_distZ_pos {mz : ℕ} [NeZero mz] (k : ZMod mz) (hk : k ≠ 0) :
    0 < distZ ((k.val : ℝ) / mz) := by
  rw [mixed_distZ_eq_circleNorm]
  have h := circleNorm_coprime_frequency_pos (q := 2) le_rfl (Nat.coprime_one_right mz) k hk
  have h2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rwa [h2, one_mul] at h

/-- The coprimality `gcd(m, q − 1) = 1` gives `‖(q − 1) k/m‖ > 0` for `k ≠ 0`. -/
theorem mw_distZ_ord_pos {q mz : ℕ} (hq : 2 ≤ q) [NeZero mz] (hcop : mz.Coprime (q - 1))
    (k : ZMod mz) (hk : k ≠ 0) : 0 < distZ (((q : ℝ) - 1) * ((k.val : ℝ) / mz)) := by
  rw [mixed_distZ_eq_circleNorm]
  exact circleNorm_coprime_frequency_pos hq hcop k hk

/-- Characters with a nonzero Zeckendorf frequency: Theorem `cllt:jointlarge`. -/
theorem mw_bd_zeck (hL : MixedJointLargeStatement) (P : Polynomial ℚ) (hPI : IntValuedPos P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) {r : ℕ} (q : Fin r → ℕ)
    (hq : ∀ a, 2 ≤ q a) (hqi : Function.Injective q) (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
    (hSz : Sz.Nonempty) (hSa : ∀ a, (S a).Nonempty) (hcase : 2 ≤ P.natDegree ∨ Sz.card = 1)
    (mz : ℕ) (m : Fin r → ℕ) (hmz : 2 ≤ mz) (ps : Bool)
    (h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)) (j₀ : {j // j ∈ Sz})
    (hj₀ : h (Sum.inl j₀) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ mwBd P q Sz S mz m ps h c C := by
  have : NeZero mz := ⟨by omega⟩
  obtain ⟨c, hc, C, hC, hb⟩ := hL P hPI hP1 hlead r q hq hqi Sz S hSz hSa hcase 0
  have hθ : mwTheta Sz S mz m h j₀.1 = (((h (Sum.inl j₀)) : ZMod mz).val : ℝ) / mz :=
    dif_pos j₀.2
  refine mw_bd_of_large P q Sz S mz m ps h hc hC (mw_distZ_pos (mz := mz) _ hj₀)
    (fun X hX => ?_)
  have := hb X hX (sampleWeight ps) (mwCut X) le_rfl le_rfl (mwTheta Sz S mz m h)
    (mwAlpha Sz S mz m h) 0 (Polynomial.natDegree_zero).le j₀.1 j₀.2
  rw [hθ] at this
  exact this

/-! ## Characters with only ordinary frequencies -/

/-- The digit sums of the paper at the input `P` are the completed digit sums. -/
theorem mw_floorDigitSum (P : Polynomial ℚ) (h2 : 2 ≤ (P.map (algebraMap ℚ ℝ)).natDegree)
    (h3 : 0 < (P.map (algebraMap ℚ ℝ)).leadingCoeff) (b k : ℕ) :
    floorDigitSum b (AdmissibleInput.polynomial (P.map (algebraMap ℚ ℝ)) h2 h3).eval k =
      ordZ b (intEval P k) := by
  unfold floorDigitSum ordZ intEval
  simp only [AdmissibleInput.eval, Polynomial.eval_natCast_map, eq_ratCast, Rat.floor_cast]

theorem mw_sum_enum (T : Finset ℕ) (F : ℕ → ℝ) :
    ∑ j : Fin T.card, F (ccharEnum T j) = ∑ j ∈ T, F j := by
  rw [← Finset.sum_coe_sort T]
  exact Fintype.sum_equiv T.equivFin.symm _ _ (fun j => rfl)

theorem mw_enum_surj (T : Finset ℕ) (j : ℕ) (hj : j ∈ T) : ∃ i, ccharEnum T i = j :=
  ⟨T.equivFin ⟨j, hj⟩, by simp [ccharEnum]⟩

/-- The structural data of Theorem B for the bases `q_a` and the positions `S_a`. -/
def mwData {r : ℕ} (hr : 1 ≤ r) (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a)
    (hqi : Function.Injective q) (S : Fin r → Finset ℕ) (hSa : ∀ a, (S a).Nonempty) :
    GlobalData where
  bases := ⟨r, hr, q, hq, hqi⟩
  positionCount a := (S a).card
  positionCount_pos a := Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (hSa a))
  twistDegree := 1
  twistDegree_pos := le_rfl

set_option maxHeartbeats 1600000 in
/-- Characters with only ordinary frequencies for `s ≥ 2`: Theorem B of the paper. -/
theorem mw_bd_ord (P : Polynomial ℚ) (hP2 : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {r : ℕ} (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a) (hqi : Function.Injective q) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (hSa : ∀ a, (S a).Nonempty) (mz : ℕ) (m : Fin r → ℕ)
    (hm : ∀ a, 2 ≤ m a ∧ Nat.Coprime (m a) (q a - 1)) (ps : Bool)
    (h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i)) (hz : ∀ j, h (Sum.inl j) = 0)
    (p : Σ a : Fin r, {j // j ∈ S a}) (hp : h (Sum.inr p) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ mwBd P q Sz S mz m ps h c C := by
  classical
  have hr : 1 ≤ r := p.1.pos
  have hdeg : 2 ≤ (P.map (algebraMap ℚ ℝ)).natDegree := by
    rw [Polynomial.natDegree_map]; exact hP2
  have hlc : 0 < (P.map (algebraMap ℚ ℝ)).leadingCoeff := by
    rw [Polynomial.leadingCoeff_map, eq_ratCast]; exact_mod_cast hlead
  set data := mwData hr q hq hqi S hSa with hdata
  obtain ⟨ε, c, C₀, C₁, N₀, hε, hc, hC₀, hC₁, hN₀, hG⟩ :=
    PowerTransfer.allInputs_globalDigitalEstimate data
      (AdmissibleInput.polynomial (P.map (algebraMap ℚ ℝ)) hdeg hlc)
  -- eventually nonnegative arguments
  have hdegpos : 0 < (P.map (algebraMap ℚ ℝ)).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp
    ((Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := P.map (algebraMap ℚ ℝ)) hdegpos
      hlc.le).eventually_ge_atTop 0)
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, x₁ ≤ n₁ := ⟨⌈x₁⌉₊, Nat.le_ceil _⟩
  -- the positions
  obtain ⟨B, hposB⟩ : ∃ B : ℕ, ∀ a (j : Fin (S a).card), ccharEnum (S a) j ≤ B :=
    ⟨Finset.univ.sup (fun a => (S a).sup id), fun a j =>
      (Finset.le_sup (f := id) (csmp4_ccharEnum_mem (S a) j)).trans
        (Finset.le_sup (f := fun a => (S a).sup id) (Finset.mem_univ a))⟩
  obtain ⟨Nt, hNt⟩ : ∃ Nt : ℕ, ((B : ℝ) + 1) ^ (1 / ε) ≤ Nt := ⟨_, Nat.le_ceil _⟩
  -- the frequency and its defect
  obtain ⟨a₀, j₀⟩ := p
  obtain ⟨i₀, hi₀⟩ := mw_enum_surj (S a₀) j₀.1 j₀.2
  have : NeZero (m a₀) := ⟨by have := (hm a₀).1; omega⟩
  set δ := distZ (((q a₀ : ℝ) - 1) *
    ((((h (Sum.inr ⟨a₀, j₀⟩)) : ZMod (m a₀)).val : ℝ) / m a₀)) with hδ
  have hδ0 : 0 < δ := mw_distZ_ord_pos (hq a₀) (hm a₀).2 _ hp
  set freq : GlobalFrequency data := fun a j => mwAlpha Sz S mz m h a (ccharEnum (S a) j)
    with hfreq
  have hdef : δ ≤ globalDefect data freq := by
    have hval : freq a₀ i₀ = (((h (Sum.inr ⟨a₀, j₀⟩)) : ZMod (m a₀)).val : ℝ) / m a₀ := by
      show mwAlpha Sz S mz m h a₀ (ccharEnum (S a₀) i₀) = _
      rw [hi₀]
      exact dif_pos j₀.2
    unfold globalDefect
    refine le_csSup (Set.finite_range _).bddAbove ⟨⟨a₀, i₀⟩, ?_⟩
    show circleNorm ((((q a₀ : ℕ) : ℝ) - 1) * freq a₀ i₀) = δ
    rw [hval, hδ, mixed_distZ_eq_circleNorm]
  have hκ0 : 0 < c * δ ^ 2 := by positivity
  obtain ⟨C₂, hC₂, hlog⟩ := mw_log_absorb hC₁ hκ0
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = ((max (max N₀ Nt) n₁ : ℕ) : ℝ) + 2 := ⟨_, rfl⟩
  have hX₀1 : 1 ≤ X₀ := by
    have := Nat.cast_nonneg (α := ℝ) (max (max N₀ Nt) n₁); linarith
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min (c * δ ^ 2 / 2) (1 / 2) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; exact lt_min (by positivity) (by norm_num)
  have hc'1 : c' ≤ 1 := by rw [hc']; exact (min_le_right _ _).trans (by norm_num)
  have hc'κ : c' ≤ c * δ ^ 2 / 2 := by rw [hc']; exact min_le_left _ _
  have hc'h : c' ≤ 1 / 2 := by rw [hc']; exact min_le_right _ _
  have hA0 : 0 ≤ C₀ * 2 ^ (c * δ ^ 2) := mul_nonneg hC₀.le (Real.rpow_nonneg (by norm_num) _)
  have hbig : ∀ X : ℝ, X₀ ≤ X →
      ‖mwSum P q Sz S mz m ps X h‖ ≤ (C₀ * 2 ^ (c * δ ^ 2) * C₂ + 2 * n₁) * X ^ (1 - c') := by
    intro X hX
    have hX2 : 2 ≤ X := by
      have := Nat.cast_nonneg (α := ℝ) (max (max N₀ Nt) n₁); linarith
    have hX0 : 0 < X := by linarith
    have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0.le
    have hNbig : max (max N₀ Nt) n₁ ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
    have hNN₀ : N₀ ≤ ⌊X⌋₊ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNbig
    have hNNt : Nt ≤ ⌊X⌋₊ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNbig
    have hN2 : 2 ≤ ⌊X⌋₊ := le_trans hN₀ hNN₀
    have hN2r : (2 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hN2
    have hN0 : (0 : ℝ) < ⌊X⌋₊ := by linarith
    have hNX2 : X / 2 ≤ ⌊X⌋₊ := by
      have := Nat.lt_floor_add_one X
      linarith
    -- admissible positions
    have hadm : GlobalPosition.admissible data (fun a j => ccharEnum (S a) j) ⌊X⌋₊ ε := by
      refine ⟨fun a => csmp4_ccharEnum_injective (S a), fun a j => ?_⟩
      show (ccharEnum (S a) j : ℝ) ≤ Real.rpow (⌊X⌋₊ : ℝ) ε
      have h1 : (ccharEnum (S a) j : ℝ) ≤ B := by exact_mod_cast hposB a j
      have h2 : ((B : ℝ) + 1) ^ (1 / ε) ≤ (⌊X⌋₊ : ℝ) :=
        hNt.trans (by exact_mod_cast hNNt)
      have h3 : (((B : ℝ) + 1) ^ (1 / ε)) ^ ε ≤ Real.rpow (⌊X⌋₊ : ℝ) ε :=
        Real.rpow_le_rpow (by positivity) h2 hε.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h3
      linarith
    have hGN := hG ⌊X⌋₊ hNN₀ (fun a j => ccharEnum (S a) j) hadm freq 0
      (by rw [Polynomial.natDegree_zero]; exact Nat.zero_le _) (mwCut X) (sampleWeight ps)
    -- comparison of the phases
    have hcmp : ‖mwSum P q Sz S mz m ps X h -
        globalWeightedSum data
          (AdmissibleInput.polynomial (P.map (algebraMap ℚ ℝ)) hdeg hlc).eval
          (fun a j => ccharEnum (S a) j) freq 0 (mwCut X) (sampleWeight ps) ⌊X⌋₊‖ ≤
        2 * n₁ := by
      rw [mwSum, mixedCharSum, globalWeightedSum, ← Finset.sum_sub_distrib,
        mwCut_indices hX0.le]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun n => if n < n₁ then (2 : ℝ) else 0) (fun n _ => ?_)).trans ?_)
      · show _ ≤ (if n < n₁ then (2 : ℝ) else 0)
        by_cases hn : n < n₁
        · rw [if_pos hn, ← mul_sub, norm_mul]
          have hw := mw_weight_le ps n
          have hgp : ‖globalPhase data
              (AdmissibleInput.polynomial (P.map (algebraMap ℚ ℝ)) hdeg hlc).eval
              (fun a j => ccharEnum (S a) j) freq 0 n‖ ≤ 1 := by
            unfold globalPhase
            split_ifs
            · exact (norm_e _).le
            · simp
          have hd : ‖mixedPhase P q Sz S (mwTheta Sz S mz m h) (mwAlpha Sz S mz m h) 0 n -
              globalPhase data
                (AdmissibleInput.polynomial (P.map (algebraMap ℚ ℝ)) hdeg hlc).eval
                (fun a j => ccharEnum (S a) j) freq 0 n‖ ≤ 2 := by
            refine (norm_sub_le _ _).trans ?_
            rw [mw_phase_norm]; linarith
          exact (mul_le_mul hw hd (norm_nonneg _) zero_le_one).trans (by norm_num)
        · rw [if_neg hn]
          push Not at hn
          have hgood : ∀ (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
              nonnegativeArgument
                (AdmissibleInput.polynomial (P.map (algebraMap ℚ ℝ)) hdeg hlc).eval
                (n + ccharEnum (S a) j) := by
            intro a j
            show 0 ≤ Int.floor ((P.map (algebraMap ℚ ℝ)).eval
              (((n + ccharEnum (S a) j : ℕ)) : ℝ))
            apply Int.floor_nonneg.mpr
            apply hx₁
            have h2 : (n₁ : ℝ) ≤ n := by exact_mod_cast hn
            push_cast
            have := Nat.cast_nonneg (α := ℝ) (ccharEnum (S a) j)
            linarith
          have hzero : ∑ j ∈ Sz, mwTheta Sz S mz m h j * (zeckZ (intEval P (n + j)) : ℝ) =
              0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            rw [mwTheta, dif_pos hj, hz ⟨j, hj⟩, ZMod.val_zero, Nat.cast_zero, zero_div,
              zero_mul]
          have heq : globalPhase data
              (AdmissibleInput.polynomial (P.map (algebraMap ℚ ℝ)) hdeg hlc).eval
              (fun a j => ccharEnum (S a) j) freq 0 n =
              mixedPhase P q Sz S (mwTheta Sz S mz m h) (mwAlpha Sz S mz m h) 0 n := by
            unfold globalPhase
            rw [if_pos hgood, mixedPhase, mw_eR_eq_e]
            simp only [Polynomial.eval_zero, zero_add]
            rw [hzero, zero_add]
            congr 1
            refine Finset.sum_congr rfl (fun a _ => ?_)
            have hen : ∑ j : Fin (S a).card, mwAlpha Sz S mz m h a (ccharEnum (S a) j) *
                (ordZ (q a) (intEval P (n + ccharEnum (S a) j)) : ℝ) =
                ∑ j ∈ S a, mwAlpha Sz S mz m h a j * (ordZ (q a) (intEval P (n + j)) : ℝ) :=
              mw_sum_enum (S a) (fun j => mwAlpha Sz S mz m h a j *
                (ordZ (q a) (intEval P (n + j)) : ℝ))
            rw [← hen]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            congr 1
            exact congrArg (fun x : ℕ => (x : ℝ))
              (mw_floorDigitSum P hdeg hlc (q a) (n + ccharEnum (S a) j))
          rw [heq, sub_self, norm_zero]
      · show ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (if n < n₁ then (2 : ℝ) else 0) ≤ 2 * n₁
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc 1 ⌊X⌋₊).filter (fun n => n < n₁)).card ≤ n₁ :=
          (Finset.card_le_card (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)).trans
            (Finset.card_range n₁).le
        have : (((Finset.Icc 1 ⌊X⌋₊).filter (fun n => n < n₁)).card : ℝ) ≤ n₁ := by
          exact_mod_cast hcard
        linarith
    -- the bound of Theorem B
    have hlog1 : 1 ≤ Real.log (2 * X) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_three
      linarith
    have hlog0 : 0 ≤ Real.log (2 * X) := by linarith
    have hLL : globalLogLoss (sampleWeight ps) C₁ ⌊X⌋₊ ≤ Real.log (2 * X) ^ C₁ := by
      unfold globalLogLoss
      split_ifs
      · exact Real.one_le_rpow hlog1 hC₁
      · exact Real.rpow_le_rpow (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith)) hC₁
    have hLL0 : 0 ≤ globalLogLoss (sampleWeight ps) C₁ ⌊X⌋₊ := by
      unfold globalLogLoss
      split_ifs
      · exact zero_le_one
      · exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    have hEx : Real.exp (-c * globalDefect data freq ^ 2 * Real.log (⌊X⌋₊ : ℝ)) ≤
        2 ^ (c * δ ^ 2) * X ^ (-(c * δ ^ 2)) := by
      have hlogN : 0 ≤ Real.log (⌊X⌋₊ : ℝ) := Real.log_nonneg (by linarith)
      have hsq : δ ^ 2 ≤ globalDefect data freq ^ 2 := pow_le_pow_left₀ hδ0.le hdef 2
      have h1 : Real.exp (-c * globalDefect data freq ^ 2 * Real.log (⌊X⌋₊ : ℝ)) ≤
          (⌊X⌋₊ : ℝ) ^ (-(c * δ ^ 2)) := by
        rw [← mw_exp_log hN0]
        apply Real.exp_le_exp.mpr
        have := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hsq)) hlogN
        nlinarith
      have h2 : (⌊X⌋₊ : ℝ) ^ (-(c * δ ^ 2)) ≤ (X / 2) ^ (-(c * δ ^ 2)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hNX2 (by linarith)
      have h3 : (X / 2) ^ (-(c * δ ^ 2)) = 2 ^ (c * δ ^ 2) * X ^ (-(c * δ ^ 2)) := by
        rw [Real.div_rpow hX0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
      linarith
    have hGb : ‖globalWeightedSum data
        (AdmissibleInput.polynomial (P.map (algebraMap ℚ ℝ)) hdeg hlc).eval
        (fun a j => ccharEnum (S a) j) freq 0 (mwCut X) (sampleWeight ps) ⌊X⌋₊‖ ≤
        C₀ * 2 ^ (c * δ ^ 2) * C₂ * X ^ (1 - c') := by
      refine hGN.trans ?_
      have hXl : 0 ≤ C₀ * X * Real.log (2 * X) ^ C₁ :=
        mul_nonneg (mul_nonneg hC₀.le hX0.le) (Real.rpow_nonneg hlog0 _)
      calc C₀ * (⌊X⌋₊ : ℝ) * globalLogLoss (sampleWeight ps) C₁ ⌊X⌋₊ *
            Real.exp (-c * globalDefect data freq ^ 2 * Real.log (⌊X⌋₊ : ℝ))
          ≤ C₀ * X * Real.log (2 * X) ^ C₁ * (2 ^ (c * δ ^ 2) * X ^ (-(c * δ ^ 2))) := by
            apply mul_le_mul _ hEx (Real.exp_pos _).le hXl
            exact mul_le_mul (mul_le_mul_of_nonneg_left hNX hC₀.le) hLL hLL0
              (mul_nonneg hC₀.le hX0.le)
        _ = C₀ * 2 ^ (c * δ ^ 2) * (X * Real.log (2 * X) ^ C₁ * X ^ (-(c * δ ^ 2))) := by ring
        _ ≤ C₀ * 2 ^ (c * δ ^ 2) * (C₂ * X ^ (1 - c * δ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (hlog X hX2) hA0
        _ ≤ C₀ * 2 ^ (c * δ ^ 2) * C₂ * X ^ (1 - c') := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
              (mul_nonneg hA0 hC₂)
    have h1 : 1 ≤ X ^ (1 - c') := Real.one_le_rpow (by linarith) (by linarith)
    have h2 : (2 * n₁ : ℝ) * 1 ≤ 2 * n₁ * X ^ (1 - c') :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := norm_le_norm_add_norm_sub' (mwSum P q Sz S mz m ps X h)
      (globalWeightedSum data (AdmissibleInput.polynomial (P.map (algebraMap ℚ ℝ)) hdeg hlc).eval
        (fun a j => ccharEnum (S a) j) freq 0 (mwCut X) (sampleWeight ps) ⌊X⌋₊)
    nlinarith
  have hC' : 0 ≤ C₀ * 2 ^ (c * δ ^ 2) * C₂ + 2 * n₁ := by
    have := mul_nonneg hA0 hC₂
    positivity
  refine ⟨c', hc'0, C₀ * 2 ^ (c * δ ^ 2) * C₂ + 2 * n₁ + X₀, by linarith, ?_⟩
  exact mw_small (f := fun X => ‖mwSum P q Sz S mz m ps X h‖) hc'0 hc'1 hC' hX₀1 hbig
    (fun X hX => mw_trivial P q Sz S _ _ 0 ps (by linarith))

/-! ## The corollary -/

/-- From bounds for every nontrivial character to the joint word count. -/
theorem mw_of_bounds (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) (hmz : 2 ≤ mz) (hm : ∀ a, 2 ≤ m a)
    (ps : Bool)
    (hbd : ∀ h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i), h ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ mwBd P q Sz S mz m ps h c C) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
      ∀ (ρz : ℕ → ZMod mz) (ρ : (a : Fin r) → ℕ → ZMod (m a)),
        |mixedWordCount P q Sz S mz m ρz ρ ps X -
          sampleSize ps X * ((mz : ℝ) ^ Sz.card)⁻¹ * ∏ a : Fin r, ((m a : ℝ) ^ (S a).card)⁻¹| ≤
        C * X ^ (1 - c') := by
  classical
  have hM2 : ∀ i, 2 ≤ mwMod Sz S mz m i := by
    intro i
    rcases i with j | p
    · exact hmz
    · exact hm p.1
  have : ∀ i, NeZero (mwMod Sz S mz m i) := fun i => ⟨by have := hM2 i; omega⟩
  obtain ⟨c, hc, C, hC, hall⟩ := mw_uniform
    (Finset.univ.filter (fun h : (i : mwIdx Sz S) → ZMod (mwMod Sz S mz m i) => h ≠ 0))
    (fun c C h => mwBd P q Sz S mz m ps h c C) (mwBd_mono P q Sz S mz m ps)
    (fun h hh => hbd h (Finset.mem_filter.mp hh).2)
  refine ⟨c, hc, C, fun X hX ρz ρ => ?_⟩
  have hX0 : 0 < X := by linarith
  exact mw_fourier_bound P q Sz S mz m hmz hm ρz ρ ps hX0.le
    (mul_nonneg hC (Real.rpow_nonneg hX0.le _))
    (fun h hh => hall h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩) X hX)

/-- Paper: Corollary `cllt:jointwords`, first sentence (`s ≥ 2`). "Let `s ≥ 2` and choose fixed
moduli `m_z, m_a ≥ 2` with `gcd(m_a, q_a − 1) = 1`. At integer or prime starts impose one
arbitrary residue of `z(P(n+j)) mod m_z` for each `j ∈ S_z` and of `s_{q_a}(P(n+j)) mod m_a` for
each `a, j ∈ S_a`. The count is `B(X) m_z^{-|S_z|} ∏_a m_a^{-|S_a|} + O(X^{1-c'})` for some
`c' > 0`." (Same conventions as `MixedJointWordsStatement`.) -/
def MixedJointWordsTwoStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 2 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) → Function.Injective q →
  ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ), Sz.Nonempty → (∀ a, (S a).Nonempty) →
  ∀ (mz : ℕ) (m : Fin r → ℕ), 2 ≤ mz → (∀ a, 2 ≤ m a ∧ Nat.Coprime (m a) (q a - 1)) →
  ∀ primeStarts : Bool, ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    ∀ (ρz : ℕ → ZMod mz) (ρ : (a : Fin r) → ℕ → ZMod (m a)),
      |mixedWordCount P q Sz S mz m ρz ρ primeStarts X -
        sampleSize primeStarts X * ((mz : ℝ) ^ Sz.card)⁻¹ *
          ∏ a : Fin r, ((m a : ℝ) ^ (S a).card)⁻¹| ≤
        C * X ^ (1 - c')

/-- Paper: Corollary `cllt:jointwords` for `s ≥ 2`, from Theorem `cllt:jointlarge` and
Theorem B of the paper. -/
theorem mixedJointWordsTwo_of (hL : MixedJointLargeStatement) : MixedJointWordsTwoStatement := by
  intro P hPI hP2 hlead r q hq hqi Sz S hSz hSa mz m hmz hm ps
  have hP1 : 1 ≤ P.natDegree := by omega
  refine mw_of_bounds P q Sz S mz m hmz (fun a => (hm a).1) ps (fun h hh => ?_)
  by_cases hzk : ∃ j, h (Sum.inl j) ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hzk
    exact mw_bd_zeck hL P hPI hP1 hlead q hq hqi Sz S hSz hSa (Or.inl hP2) mz m hmz ps h j₀ hj₀
  · push Not at hzk
    have hex : ∃ p, h (Sum.inr p) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hh (funext fun i => by
        rcases i with j | p
        · exact hzk j
        · exact hcon p)
    obtain ⟨p, hp⟩ := hex
    exact mw_bd_ord P hP2 hlead q hq hqi Sz S hSa mz m hm ps h hzk p hp

/-- Paper: Corollary `cllt:jointwords` (Joint words), both sentences, from Theorem
`cllt:jointlarge` (both assertions). -/
theorem mixedJointWords_of (hL : MixedJointLargeStatement)
    (hS : MixedJointLargeSingleStatement) : MixedJointWordsStatement := by
  intro P hPI hP1 hlead r q hq hqi Sz S hSz hSa hcase mz m hmz hm ps
  rcases hcase with hP2 | ⟨hr, hSz0, hS0⟩
  · exact mixedJointWordsTwo_of hL P hPI hP2 hlead r q hq hqi Sz S hSz hSa mz m hmz hm ps
  · subst hr
    subst hSz0
    obtain rfl : S = fun _ => {0} := funext hS0
    have : NeZero mz := ⟨by omega⟩
    have : NeZero (m 0) := ⟨by have := (hm 0).1; omega⟩
    refine mw_of_bounds P q {0} (fun _ => {0}) mz m hmz (fun a => (hm a).1) ps (fun h hh => ?_)
    obtain ⟨c, hc, C, hC, hb⟩ := hS P hPI hP1 hlead (q 0) (hq 0) 0
    have hq0 : q = fun _ => q 0 := funext fun a => by rw [Subsingleton.elim a 0]
    have h0 : (0 : ℕ) ∈ ({0} : Finset ℕ) := Finset.mem_singleton_self 0
    have hconv : ∀ X, mwSum P q {0} (fun _ => {0}) mz m ps X h =
        mixedCharSum P (fun _ : Fin 1 => q 0) {0} (fun _ => {0})
          (fun _ => mwTheta {0} (fun _ => {0}) mz m h 0)
          (fun _ _ => mwAlpha {0} (fun _ => {0}) mz m h 0 0) 0 (sampleWeight ps) (mwCut X) X := by
      intro X
      rw [mwSum]
      conv_lhs => rw [hq0]
      apply mw_charSum_congr
      · intro j hj
        rw [Finset.mem_singleton.mp hj]
      · intro a j hj
        rw [Finset.mem_singleton.mp hj, Subsingleton.elim a 0]
    by_cases hzk : h (Sum.inl ⟨0, h0⟩) ≠ 0
    · refine mw_bd_of_large P q {0} (fun _ => {0}) mz m ps h hc hC
        (mw_distZ_pos (mz := mz) _ hzk) (fun X hX => ?_)
      rw [hconv X]
      have := (hb X hX (sampleWeight ps) (mwCut X) le_rfl le_rfl
        (mwTheta {0} (fun _ => {0}) mz m h 0) (mwAlpha {0} (fun _ => {0}) mz m h 0 0) 0
        (Polynomial.natDegree_zero).le).1
      have hθ : mwTheta {0} (fun _ => {0}) mz m h 0 =
          (((h (Sum.inl ⟨0, h0⟩)) : ZMod mz).val : ℝ) / mz := dif_pos h0
      rw [hθ] at this
      exact this
    · push Not at hzk
      have hp : h (Sum.inr ⟨0, ⟨0, h0⟩⟩) ≠ 0 := by
        intro hcon
        apply hh
        funext i
        rcases i with ⟨j, hj⟩ | ⟨a, ⟨j, hj⟩⟩
        · obtain rfl := Finset.mem_singleton.mp hj
          exact hzk
        · obtain rfl := Finset.mem_singleton.mp hj
          obtain rfl := Subsingleton.elim a 0
          exact hcon
      refine mw_bd_of_large P q {0} (fun _ => {0}) mz m ps h hc hC
        (mw_distZ_ord_pos (hq 0) (hm 0).2 _ hp) (fun X hX => ?_)
      rw [hconv X]
      have := (hb X hX (sampleWeight ps) (mwCut X) le_rfl le_rfl
        (mwTheta {0} (fun _ => {0}) mz m h 0) (mwAlpha {0} (fun _ => {0}) mz m h 0 0) 0
        (Polynomial.natDegree_zero).le).2
      have hα : mwAlpha {0} (fun _ => {0}) mz m h 0 0 =
          (((h (Sum.inr ⟨0, ⟨0, h0⟩⟩)) : ZMod (m 0)).val : ℝ) / m 0 := dif_pos h0
      rw [hα] at this
      exact this

/-- Paper: Corollary `cllt:jointwords` for `s ≥ 2` (unconditional). -/
theorem mixedJointWordsTwo_holds : MixedJointWordsTwoStatement :=
  mixedJointWordsTwo_of mixedJointLarge_holds

end GelfondSarnak.LocalLaws
