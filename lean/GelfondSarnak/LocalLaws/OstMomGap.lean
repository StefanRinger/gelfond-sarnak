import GelfondSarnak.LocalLaws.OstIntro
import GelfondSarnak.LocalLaws.OstCut
import GelfondSarnak.PisotNumeration.CTermPoly
import Mathlib.Algebra.Polynomial.Roots

/-!
# The frequency `λ` and the gap (cllt:o-gap)

Paper, Appendix `pisot-laws.tex`, proof of Theorem `cllt:o-llt`, Paragraph
"Selected positions": "Put `λ = ∑_l k_l·b_{i_l+1} = mα − u`, `m = ∑_l k_l·l_{i_l+1} ∈ ℤ`,
`u ∈ ℤ`. Here `|m| ≪ DKq_L 2^{−w/2}` by growth of the denominators, and `|λ| ≪ DK2^{−w/2}`
by decay of `t_i`. If `λ ≠ 0` then `m ≠ 0`, and (cllt:o-bad) yields
`|λ| ≫ 2^{w/2}/(DKq_L)` (cllt:o-gap)."

* `ostLam_eq`: `λ = mα − u`;
* `ostLam_abs_le`, `ostLamM_abs_le`: the two size bounds;
* `ost_gap`: (cllt:o-gap);
* `ost_lead_poly`: an integral `G` with `G(n) = s!P(n)` and `G_s ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Polynomial
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Denominators and errors -/

theorem ost_q_shift (hb : Bounded a A) (j : ℕ) : ∀ m : ℕ, q a j * 2 ^ m ≤ q a (j + 2 * m)
  | 0 => by simp
  | m + 1 => by
    have ih := ost_q_shift hb j m
    have h2 := cost_two_mul_q_le hb (j + 2 * m)
    rw [show j + 2 * (m + 1) = j + 2 * m + 2 by ring, pow_succ]
    nlinarith

theorem ost_abs_e_lt (hb : Bounded a A) (j : ℕ) : |COst.e a j| < 1 / q a (j + 1) := by
  have h := cost_t_lt hb j
  have ht := cost_t_pos hb j
  have : |COst.e a j| = t a j := by
    rw [cost_e_eq_sign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos ht]
  rw [this]; exact h

/-! ### `λ = mα − u` -/

/-- `m = ∑_l k_l · l_{i_l+1}`. -/
def ostLamM {r : ℕ} (a : ℕ → ℕ) (i : Fin r → ℕ) (kk : Fin r → Fin 2 → ℤ) : ℤ :=
  ∑ l, (kk l 0 * (q a (i l) : ℤ) + kk l 1 * (q a (i l + 1) : ℤ))

/-- `u = ∑_l k_l · (p_{i_l}, p_{i_l+1})`. -/
def ostLamU {r : ℕ} (a : ℕ → ℕ) (i : Fin r → ℕ) (kk : Fin r → Fin 2 → ℤ) : ℤ :=
  ∑ l, (kk l 0 * (p a (i l) : ℤ) + kk l 1 * (p a (i l + 1) : ℤ))

theorem ostLam_eq {r : ℕ} (a : ℕ → ℕ) (i : Fin r → ℕ) (kk : Fin r → Fin 2 → ℤ) :
    ostLam a i kk = (ostLamM a i kk : ℝ) * alpha a - ostLamU a i kk := by
  unfold ostLam ostLamM ostLamU
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ost_dot_bvec]
  show (kk l 0 : ℝ) * COst.e a (i l) + (kk l 1 : ℝ) * COst.e a (i l + 1) = _
  unfold COst.e
  ring

theorem ost_kk_le {kk : Fin 2 → ℤ} {K : ℝ} (h : ‖kk‖ ≤ K) (j : Fin 2) : |(kk j : ℝ)| ≤ K := by
  have := norm_le_pi_norm kk j
  rw [Int.norm_eq_abs] at this
  exact_mod_cast this.trans h

/-- `|λ| ≤ 2rK/2^{⌊w/2⌋}` for positions `≥ w`. -/
theorem ostLam_abs_le (hb : Bounded a A) {r w : ℕ} {K : ℝ} (i : Fin r → ℕ)
    (kk : Fin r → Fin 2 → ℤ) (hi : ∀ l, w ≤ i l) (hk : ∀ l, ‖kk l‖ ≤ K) :
    |ostLam a i kk| ≤ 2 * r * K / 2 ^ (w / 2) := by
  unfold ostLam
  have hW : (0 : ℝ) < 2 ^ (w / 2) := by positivity
  have hterm : ∀ l, |castZ2 (kk l) ⬝ᵥ bvec a (i l + 1)| ≤ 2 * K / 2 ^ (w / 2) := by
    intro l
    rw [ost_dot_bvec]
    show |(kk l 0 : ℝ) * COst.e a (i l) + (kk l 1 : ℝ) * COst.e a (i l + 1)| ≤ _
    have hq1 : (2 : ℝ) ^ (w / 2) ≤ q a (i l + 1) := by
      have := ost_pow_le_q hb (i l + 1)
      have h2 : 2 ^ (w / 2) ≤ 2 ^ ((i l + 1) / 2) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (by have := hi l; omega))
      exact_mod_cast h2.trans this
    have hq2 : (q a (i l + 1) : ℝ) ≤ q a (i l + 2) := by
      exact_mod_cast cost_q_mono_succ hb (i l + 1)
    have he1 : |COst.e a (i l)| ≤ 1 / 2 ^ (w / 2) :=
      (ost_abs_e_lt hb (i l)).le.trans (one_div_le_one_div_of_le hW hq1)
    have he2 : |COst.e a (i l + 1)| ≤ 1 / 2 ^ (w / 2) :=
      (ost_abs_e_lt hb (i l + 1)).le.trans (one_div_le_one_div_of_le hW (hq1.trans hq2))
    have hk0 := ost_kk_le (hk l) 0
    have hk1 := ost_kk_le (hk l) 1
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hk l)
    calc |(kk l 0 : ℝ) * COst.e a (i l) + (kk l 1 : ℝ) * COst.e a (i l + 1)|
        ≤ |(kk l 0 : ℝ)| * |COst.e a (i l)| + |(kk l 1 : ℝ)| * |COst.e a (i l + 1)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ K * (1 / 2 ^ (w / 2)) + K * (1 / 2 ^ (w / 2)) := by
          gcongr
      _ = 2 * K / 2 ^ (w / 2) := by ring
  calc |∑ l, castZ2 (kk l) ⬝ᵥ bvec a (i l + 1)| ≤ ∑ l, |castZ2 (kk l) ⬝ᵥ bvec a (i l + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin r, 2 * K / 2 ^ (w / 2) := Finset.sum_le_sum fun l _ => hterm l
    _ = 2 * r * K / 2 ^ (w / 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `|m| ≤ 2rK q_L/2^{⌊w/2⌋}` for positions `< L − w`. -/
theorem ostLamM_abs_le (hb : Bounded a A) {r w L : ℕ} {K : ℝ} (i : Fin r → ℕ)
    (kk : Fin r → Fin 2 → ℤ) (hi : ∀ l, i l < L - w) (hwL : 2 * w ≤ L) (hk : ∀ l, ‖kk l‖ ≤ K) :
    |(ostLamM a i kk : ℝ)| ≤ 2 * r * K * q a L / 2 ^ (w / 2) := by
  have hW : (0 : ℝ) < 2 ^ (w / 2) := by positivity
  have hqL : (q a (L - w) : ℝ) * 2 ^ (w / 2) ≤ q a L := by
    have h1 := ost_q_shift hb (L - w) (w / 2)
    have h2 := cost_q_mono hb (show L - w + 2 * (w / 2) ≤ L by omega)
    exact_mod_cast h1.trans h2
  have hterm : ∀ l, |((kk l 0 * (q a (i l) : ℤ) + kk l 1 * (q a (i l + 1) : ℤ) : ℤ) : ℝ)| ≤
      2 * K * q a (L - w) := by
    intro l
    have hk0 := ost_kk_le (hk l) 0
    have hk1 := ost_kk_le (hk l) 1
    have hq0 : (q a (i l) : ℝ) ≤ q a (L - w) := by
      exact_mod_cast cost_q_mono hb (show i l ≤ L - w by have := hi l; omega)
    have hq1 : (q a (i l + 1) : ℝ) ≤ q a (L - w) := by
      exact_mod_cast cost_q_mono hb (show i l + 1 ≤ L - w by have := hi l; omega)
    push_cast
    calc |(kk l 0 : ℝ) * q a (i l) + (kk l 1 : ℝ) * q a (i l + 1)|
        ≤ |(kk l 0 : ℝ)| * q a (i l) + |(kk l 1 : ℝ)| * q a (i l + 1) := by
          have := abs_add_le ((kk l 0 : ℝ) * q a (i l)) ((kk l 1 : ℝ) * q a (i l + 1))
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at this; exact this
      _ ≤ K * q a (L - w) + K * q a (L - w) := by
          gcongr
          · exact (abs_nonneg _).trans hk0
          · exact (abs_nonneg _).trans hk0
      _ = 2 * K * q a (L - w) := by ring
  unfold ostLamM
  push_cast
  have hsum : |∑ l, ((kk l 0 : ℝ) * q a (i l) + (kk l 1 : ℝ) * q a (i l + 1))| ≤
      r * (2 * K * q a (L - w)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l, |(kk l 0 : ℝ) * q a (i l) + (kk l 1 : ℝ) * q a (i l + 1)|
        ≤ ∑ _l : Fin r, 2 * K * q a (L - w) := Finset.sum_le_sum fun l _ => by
          have := hterm l; push_cast at this; exact this
      _ = r * (2 * K * q a (L - w)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine hsum.trans ?_
  rw [le_div_iff₀ hW]
  have hK0 : 0 ≤ 2 * K * r := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · have := (norm_nonneg _).trans (hk ⟨0, hr⟩); positivity
  nlinarith [mul_le_mul_of_nonneg_left hqL hK0]

/-- Paper: (cllt:o-gap). If `λ ≠ 0` and `|λ| < 1`, then `m ≠ 0` and
`|λ| ≥ 1/(4(A+1)|m|)`. -/
theorem ost_gap (hb : Bounded a A) {r : ℕ} (i : Fin r → ℕ) (kk : Fin r → Fin 2 → ℤ)
    (hne : ostLam a i kk ≠ 0) (hsmall : |ostLam a i kk| < 1) :
    ostLamM a i kk ≠ 0 ∧
      1 / (4 * ((A : ℝ) + 1) * |(ostLamM a i kk : ℝ)|) ≤ |ostLam a i kk| := by
  have hm : ostLamM a i kk ≠ 0 := by
    intro hm0
    rw [ostLam_eq, hm0, Int.cast_zero, zero_mul, zero_sub] at hne hsmall
    rw [abs_neg] at hsmall
    have : ostLamU a i kk = 0 := by
      have h := hsmall
      rw [← Int.cast_abs] at h
      have : |ostLamU a i kk| < 1 := by exact_mod_cast h
      exact Int.abs_lt_one_iff.mp this
    rw [this, Int.cast_zero, neg_zero] at hne
    exact hne rfl
  refine ⟨hm, ?_⟩
  rw [ostLam_eq]
  exact cost_dioph hb _ hm _

/-! ### The leading coefficient -/

/-- An integral `G` of degree `≤ s` with `G(n) = s! P(n)` on `ℕ` and `G_s ≠ 0`. -/
theorem ost_lead_poly (P : Polynomial ℚ) (hP : IntegerValued P) :
    ∃ G : Polynomial ℤ, G.natDegree ≤ P.natDegree ∧
      (∀ n : ℕ, (G.eval (n : ℤ) : ℤ) = (P.natDegree.factorial : ℤ) * intEval P n) ∧
      ((G.coeff P.natDegree : ℤ) : ℚ) = (P.natDegree.factorial : ℚ) * P.leadingCoeff := by
  obtain ⟨G, hdeg, hG⟩ := cterm_factorial_poly P hP
  refine ⟨G, hdeg, fun n => ?_, ?_⟩
  · have h := hG n
    rw [← cterm_intEval_cast hP n] at h
    exact_mod_cast h
  · -- `G` (over `ℚ`) equals `s! P`
    have heq : G.map (Int.castRingHom ℚ) = C (P.natDegree.factorial : ℚ) * P := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective
      intro n
      simp only [Set.mem_ofPred_eq, eval_map, eval_mul, eval_C]
      rw [← hG n, eval₂_at_natCast]
      simp
    have := congrArg (fun F => F.coeff P.natDegree) heq
    simp only [coeff_map, coeff_C_mul] at this
    rw [Polynomial.leadingCoeff]
    exact_mod_cast this

end GelfondSarnak.LocalLaws
