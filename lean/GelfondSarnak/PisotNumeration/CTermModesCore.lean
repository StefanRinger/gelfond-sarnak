import GelfondSarnak.PisotNumeration.CTermModeSum
import GelfondSarnak.PisotNumeration.CTermGridExpand
import GelfondSarnak.Arithmetic.ProgressionTransfer
import Mathlib.NumberTheory.Chebyshev

/-!
# The modes on residue classes, and nonnegative majorant weights

Paper, Lemma `c:table-modes` (proof): the nonconstant modes are estimated on each class
`n ≡ u (mod T)` by expanding the class indicator into additive characters; the visits to the
bad set are counted with the nonnegative weight `1`, `1_P` or `Λ` dominating the given weight.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

/-- The nonnegative standard weight dominating a standard weight. -/
def cTermMaj : Targets.ArithmeticWeight → Targets.ArithmeticWeight
  | .unit => .unit
  | .prime => .prime
  | .vonMangoldt => .vonMangoldt
  | .moebius => .unit
  | .liouville => .unit

theorem cterm_maj_abs (w : Targets.ArithmeticWeight) (n : ℕ) :
    |w.value n| ≤ (cTermMaj w).value n := by
  cases w with
  | unit => simp only [cTermMaj, Targets.ArithmeticWeight.value]; split_ifs <;> simp
  | prime => simp only [cTermMaj, Targets.ArithmeticWeight.value]; split_ifs <;> simp
  | vonMangoldt =>
    simp only [cTermMaj, Targets.ArithmeticWeight.value]
    exact (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
  | moebius =>
    simp only [cTermMaj, Targets.ArithmeticWeight.value]
    split_ifs with h
    · subst h; simp
    · have := ArithmeticFunction.abs_moebius_le_one (n := n)
      exact_mod_cast this
  | liouville =>
    simp only [cTermMaj, Targets.ArithmeticWeight.value]
    split_ifs with h
    · subst h; simp
    · rw [ArithmeticFunction.liouville_apply h]; simp

theorem cterm_maj_nonneg (w : Targets.ArithmeticWeight) (n : ℕ) : 0 ≤ (cTermMaj w).value n :=
  (abs_nonneg _).trans (cterm_maj_abs w n)

theorem cterm_Icc_card_le {X : ℝ} (lower upper : ℕ) (hl : 1 ≤ lower) (hup : (upper : ℝ) ≤ X) :
    ((Icc lower upper).card : ℝ) ≤ X := by
  rw [Nat.card_Icc]
  have : upper + 1 - lower ≤ upper := by omega
  exact (by exact_mod_cast this : ((upper + 1 - lower : ℕ) : ℝ) ≤ upper).trans hup

/-- The total majorant weight on an initial interval, with the logarithmic loss. -/
theorem cterm_maj_sum_log {X : ℝ} (hX : 1 ≤ X) (w : Targets.ArithmeticWeight) (lower upper : ℕ)
    (hl : 1 ≤ lower) (hup : (upper : ℝ) ≤ X) :
    ∑ n ∈ Icc lower upper, (cTermMaj w).value n ≤ X * (1 + Real.log (2 * X)) := by
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  calc _ ≤ ∑ _n ∈ Icc lower upper, (1 + Real.log (2 * X)) := by
        refine sum_le_sum fun n hn => ?_
        have hn' : (n : ℝ) ≤ 2 * X := by
          have : (n : ℝ) ≤ upper := by exact_mod_cast (mem_Icc.1 hn).2
          linarith
        have := cterm_weight_norm_le hX (cTermMaj w) n hn'
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        exact (le_abs_self _).trans this
    _ = (Icc lower upper).card * (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (cterm_Icc_card_le lower upper hl hup) (by linarith)

/-- The total majorant weight on an initial interval, without logarithm (Chebyshev). -/
theorem cterm_maj_sum_cheb {X : ℝ} (hX : 1 ≤ X) (w : Targets.ArithmeticWeight) (lower upper : ℕ)
    (hl : 1 ≤ lower) (hup : (upper : ℝ) ≤ X) :
    ∑ n ∈ Icc lower upper, (cTermMaj w).value n ≤ (Real.log 4 + 4) * X := by
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcount : ∀ g : ℕ → ℝ, (∀ n, g n ≤ 1) → ∑ n ∈ Icc lower upper, g n ≤ (Real.log 4 + 4) * X := by
    intro g hg
    calc _ ≤ ∑ _n ∈ Icc lower upper, (1 : ℝ) := sum_le_sum fun n _ => hg n
      _ = (Icc lower upper).card := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ X := cterm_Icc_card_le lower upper hl hup
      _ ≤ _ := by nlinarith
  cases w with
  | unit =>
    refine hcount _ fun n => ?_
    simp only [cTermMaj, Targets.ArithmeticWeight.value]; split_ifs <;> norm_num
  | prime =>
    refine hcount _ fun n => ?_
    simp only [cTermMaj, Targets.ArithmeticWeight.value]; split_ifs <;> norm_num
  | moebius =>
    refine hcount _ fun n => ?_
    simp only [cTermMaj, Targets.ArithmeticWeight.value]; split_ifs <;> norm_num
  | liouville =>
    refine hcount _ fun n => ?_
    simp only [cTermMaj, Targets.ArithmeticWeight.value]; split_ifs <;> norm_num
  | vonMangoldt =>
    simp only [cTermMaj, Targets.ArithmeticWeight.value]
    have hsub : Icc lower upper ⊆ Icc 0 ⌊X⌋₊ := by
      intro n hn
      have h1 := (mem_Icc.1 hn).2
      have h2 : upper ≤ ⌊X⌋₊ := Nat.le_floor hup
      exact mem_Icc.2 ⟨Nat.zero_le _, h1.trans h2⟩
    calc _ ≤ ∑ n ∈ Icc 0 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n :=
          sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = Chebyshev.psi X := (Chebyshev.psi_eq_sum_Icc X).symm
      _ ≤ _ := Chebyshev.psi_le_const_mul_self (by linarith)

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:table-modes (proof). A nonconstant mode on a residue class modulo `T`. -/
theorem cterm_class_mode (s : ℕ) :
    ∃ (Km c0 : ℝ) (A : ℕ), 0 < Km ∧ 0 < c0 ∧ c0 ≤ 1 / 8 ∧ ∀ (X : ℝ) (T L : ℕ), 2 ≤ X → 0 < T →
      1 ≤ L → (T : ℝ) * (L : ℝ) ^ (dimP β - 1) ≤ X ^ (1 / 8 : ℝ) →
      ∀ k : Fin s × Fin (dimP β - 1) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ L) →
      ∀ (v : Targets.ArithmeticWeight) (lower upper u : ℕ), (upper : ℝ) ≤ X → u < T →
        ‖∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), (v.value n : ℂ) *
            ePhase (dotR k (cTermParam β s T n))‖ ≤
          Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
  obtain ⟨Km, c0, A, hKm, hc0, hc08, hmode⟩ := cterm_mode_sum (β := β) s
  refine ⟨Km, c0, A, hKm, hc0, hc08, ?_⟩
  intro X T L hX hT hL hTL k hk hkL v lower upper u hup hu
  have : NeZero T := ⟨hT.ne'⟩
  have hfil : (Icc lower upper).filter (fun n => n % T = u) =
      (Icc lower upper).filter (fun n : ℕ => (n : ZMod T) = (u : ZMod T)) := by
    ext n
    simp only [mem_filter, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu]
  rw [hfil, progression_sum_eq_fourier, norm_mul, norm_inv, Complex.norm_natCast]
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hB0 : 0 ≤ Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
    have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    positivity
  calc (T : ℝ)⁻¹ * ‖∑ a : ZMod T, ZMod.stdAddChar (-(a * (u : ZMod T))) *
        ∑ n ∈ Icc lower upper, (v.value n : ℂ) * ePhase (dotR k (cTermParam β s T n)) *
          e (((a.val : ℝ) / (T : ℝ)) * (n : ℝ))‖
      ≤ (T : ℝ)⁻¹ * ∑ _a : ZMod T, Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_))
          (by positivity)
        rw [norm_mul]
        have h1 : ‖(ZMod.stdAddChar (-(a * (u : ZMod T))) : ℂ)‖ = 1 := by
          simp [ZMod.stdAddChar_apply]
        rw [h1, one_mul]
        have h2 : ∑ n ∈ Icc lower upper, (v.value n : ℂ) * ePhase (dotR k (cTermParam β s T n)) *
            e (((a.val : ℝ) / (T : ℝ)) * (n : ℝ)) =
            ∑ n ∈ Icc lower upper, (v.value n : ℂ) *
              e (∑ i, (k i : ℝ) * cTermParam β s T n i + ((a.val : ℕ) : ℝ) / T * n) := by
          refine sum_congr rfl fun n _ => ?_
          rw [cterm_ePhase_eq_e, e_add, dotR]
          ring
        rw [h2]
        exact hmode X T L hX hT hL hTL k hk hkL a.val v lower upper hup
    _ = _ := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hTR.ne',
          one_mul]

end GelfondSarnak.PisotNumeration
