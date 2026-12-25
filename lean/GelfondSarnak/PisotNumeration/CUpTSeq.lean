import GelfondSarnak.PisotNumeration.CUpStatement
import GelfondSarnak.Probability.DrawProducts
import GelfondSarnak.Probability.Moments

/-!
# The adaptive sequential mean of the history

Paper: c:upper-tree. The iterated mean `cupSeqMean` of the adaptive draws splits into
consecutive blocks, and a block whose laws do not depend on its own earlier pairs is the
independent product of its laws. Power and error estimates for the iteration.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators
open Classical

/-- The sequential mean splits into two consecutive blocks. -/
theorem cupSeqMean_add {B : ℕ} (b : ℕ) :
    ∀ (a : ℕ) (κ : List (Fin B × Fin B) → FiniteLaw (Fin B)) (F : List (Fin B × Fin B) → ℝ),
      cupSeqMean (a + b) κ F = cupSeqMean a κ (fun l =>
        cupSeqMean b (fun l' => κ (l ++ l')) (fun l' => F (l ++ l')))
  | 0, κ, F => by simp [cupSeqMean]
  | a + 1, κ, F => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [cupSeqMean]
    congr 1; funext p; congr 1; funext p'
    rw [cupSeqMean_add b a]
    simp only [List.cons_append]

/-- A block whose laws depend only on its position is an independent product. -/
theorem cupSeqMean_block {B : ℕ} :
    ∀ (a : ℕ) (lam : ℕ → FiniteLaw (Fin B)) (κ : List (Fin B × Fin B) → FiniteLaw (Fin B))
      (F : List (Fin B × Fin B) → ℝ), (∀ l, l.length < a → κ l = lam l.length) →
      cupSeqMean a κ F = (FiniteLaw.independent (fun j : Fin a => (lam j).prod (lam j))).real
        (fun v => F (List.ofFn v))
  | 0, lam, κ, F, _ => by
    simp only [cupSeqMean, List.ofFn_zero, FiniteLaw.real_const]
  | a + 1, lam, κ, F, hκ => by
    rw [FiniteLaw.independent_cons_real]
    simp only [cupSeqMean]
    rw [hκ [] (by simp), FiniteLaw.prod_real]
    congr 1; funext p; congr 1; funext p'
    rw [cupSeqMean_block a (fun n => lam (n + 1)) _ _ (fun l hl => by
      rw [hκ _ (by simp; omega)]; rfl)]
    congr 1
    funext v
    rw [List.ofFn_succ]
    simp

/-- The sequential mean is monotone. -/
theorem cupSeqMean_mono {B : ℕ} :
    ∀ (a : ℕ) (κ : List (Fin B × Fin B) → FiniteLaw (Fin B)) (F G : List (Fin B × Fin B) → ℝ),
      (∀ l, F l ≤ G l) → cupSeqMean a κ F ≤ cupSeqMean a κ G
  | 0, κ, F, G, h => h []
  | a + 1, κ, F, G, h => by
    simp only [cupSeqMean]
    exact (κ []).real_mono (fun p => (κ []).real_mono (fun p' =>
      cupSeqMean_mono a _ _ _ (fun l => h _)))

/-- The sequential mean of a constant. -/
theorem cupSeqMean_const {B : ℕ} :
    ∀ (a : ℕ) (κ : List (Fin B × Fin B) → FiniteLaw (Fin B)) (c : ℝ),
      cupSeqMean a κ (fun _ => c) = c
  | 0, κ, c => rfl
  | a + 1, κ, c => by
    simp only [cupSeqMean]
    simp only [cupSeqMean_const a, FiniteLaw.real_const]

/-- The sequential mean is additive. -/
theorem cupSeqMean_add_fun {B : ℕ} :
    ∀ (a : ℕ) (κ : List (Fin B × Fin B) → FiniteLaw (Fin B)) (F G : List (Fin B × Fin B) → ℝ),
      cupSeqMean a κ (fun l => F l + G l) = cupSeqMean a κ F + cupSeqMean a κ G
  | 0, κ, F, G => rfl
  | a + 1, κ, F, G => by
    simp only [cupSeqMean]
    simp only [cupSeqMean_add_fun a, FiniteLaw.real_add]

/-- A power of a sum with a small error. -/
theorem cupT_pow_add_le (n : ℕ) {u δ : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) : (u + δ) ^ n ≤ u ^ n + n * 2 ^ n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hun : u ^ n ≤ 1 := pow_le_one₀ hu hu1
    have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
    calc (u + δ) ^ (n + 1) = (u + δ) ^ n * (u + δ) := pow_succ _ _
      _ ≤ (u ^ n + n * 2 ^ n * δ) * (u + δ) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = u ^ (n + 1) + u ^ n * δ + n * 2 ^ n * δ * (u + δ) := by ring
      _ ≤ u ^ (n + 1) + 1 * δ + n * 2 ^ n * δ * 2 := by
          gcongr
          · linarith
      _ ≤ u ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) * δ := by
          have e : ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) * δ = 2 * n * 2 ^ n * δ + 2 * 2 ^ n * δ := by
            push_cast; ring
          have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          have : δ ≤ 2 ^ n * δ := le_mul_of_one_le_left hδ this
          rw [e]; linarith

/-- Raising a bound `x ≤ u + δ`, `x ≤ 1`, to a power. -/
theorem cupT_pow_le_of_le (n : ℕ) {x u δ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hδ : 0 ≤ δ) (h : x ≤ u + δ) : x ^ n ≤ u ^ n + n * 2 ^ n * δ := by
  by_cases hδ1 : δ ≤ 1
  · exact (pow_le_pow_left₀ hx h n).trans (cupT_pow_add_le n hu hu1 hδ hδ1)
  · push Not at hδ1
    have hxn : x ^ n ≤ 1 := pow_le_one₀ hx hx1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have : (1 : ℝ) ≤ n * 2 ^ n * δ := by
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have h3 : (1 : ℝ) ≤ n * 2 ^ n := one_le_mul_of_one_le_of_one_le h1 h2
        exact one_le_mul_of_one_le_of_one_le h3 hδ1.le
      have : 0 ≤ u ^ n := pow_nonneg hu n
      linarith

end GelfondSarnak.PisotNumeration
