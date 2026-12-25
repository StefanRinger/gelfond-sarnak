import GelfondSarnak.Morphic.OAIWeights

/-!
# Sums of periodic weights over long ranges: OAI Section 17.2

"All parameters are now fixed. Periodic averages over the integers equal the corresponding
residue averages as `X → ∞`." We only need upper bounds: for a nonnegative function of period
`P`, `∑_{0≤x<N} f(x) ≤ (N + P)/P · ∑_{0≤x<P} f(x)` (`sum_range_le_periodic`). The averages over
the period `D₀ Q_B` used in Section 17.2 are computed here:

* `sum_range_mul_periodic`: a full multiple of a period;
* `sum_range_mul_blocks`: the decomposition `x = kD₀ + r`;
* `sum_W_mul_bd`: "Position modulo `D₀` and residue modulo `Q_B` are independent over a full
  period `D₀Q_B`";
* `blockTrace_periodic`: `Tr_{k+Q_B} = Tr_k`, so the exceptional blocks have period `Q_B`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

theorem sum_range_mul_periodic {P : ℕ} {f : ℤ → ℝ} (hf : ∀ n, f (n + P) = f n) (q : ℕ) :
    ∑ x ∈ Finset.range (q * P), f x = q * ∑ x ∈ Finset.range P, f x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih]
    have : ∀ x ∈ Finset.range P, f ((q * P + x : ℕ) : ℤ) = f x := fun x _ => by
      push_cast
      rw [show (q : ℤ) * P + x = x + P * q by ring, oai_periodic_add_mul hf]
    rw [Finset.sum_congr rfl this]
    push_cast; ring

theorem sum_range_le_periodic {P : ℕ} (hP : 0 < P) {f : ℤ → ℝ} (hf : ∀ n, f (n + P) = f n)
    (h0 : ∀ n, 0 ≤ f n) (N : ℕ) :
    ∑ x ∈ Finset.range N, f x ≤ ((N : ℝ) + P) / P * ∑ x ∈ Finset.range P, f x := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hsub : Finset.range N ⊆ Finset.range ((N / P + 1) * P) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    have := Nat.lt_div_mul_add hP (a := N)
    nlinarith
  calc ∑ x ∈ Finset.range N, f x ≤ ∑ x ∈ Finset.range ((N / P + 1) * P), f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => h0 x
    _ = ((N / P + 1 : ℕ) : ℝ) * ∑ x ∈ Finset.range P, f x := sum_range_mul_periodic hf _
    _ ≤ ((N : ℝ) + P) / P * ∑ x ∈ Finset.range P, f x := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => h0 x)
        rw [le_div_iff₀ hPr]
        push_cast
        have : ((N / P : ℕ) : ℝ) * P ≤ N := by exact_mod_cast Nat.div_mul_le_self N P
        linarith

theorem sum_range_mul_blocks (D₀ Q : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ x ∈ Finset.range (Q * D₀), f x =
      ∑ k ∈ Finset.range Q, ∑ r ∈ Finset.range D₀, f (k * D₀ + r) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The boundary positions: `∑_{x < Q D₀} W(x) b(x mod D₀) = (∑_{r<D₀} b(r)) ∑_{n<Q} W(n)`. -/
theorem sum_W_mul_bd {Q D₀ : ℕ} (hQ : 0 < Q) (hcop : Nat.Coprime D₀ Q) {W : ℤ → ℝ}
    (hW : ∀ n, W (n + Q) = W n) (b : ℕ → ℝ) :
    ∑ x ∈ Finset.range (Q * D₀), W x * b (x % D₀) =
      (∑ r ∈ Finset.range D₀, b r) * ∑ n ∈ Finset.range Q, W n := by
  rw [sum_range_mul_blocks, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : (r : ℕ) < D₀ := Finset.mem_range.1 hr
  have e : ∀ k ∈ Finset.range Q, W ((k * D₀ + r : ℕ) : ℤ) * b ((k * D₀ + r) % D₀) =
      b r * W ((k : ℤ) * D₀ + r) := fun k _ => by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']; push_cast; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, sum_mul_add_periodic hQ hcop hW]

/-- `∑_{x < Q D₀} φ(⌊x/D₀⌋) g(x) ≤ ...` support: block indicator sums. -/
theorem sum_range_blockfun (D₀ Q : ℕ) (hD₀ : 0 < D₀) (φ : ℕ → ℝ) :
    ∑ x ∈ Finset.range (Q * D₀), φ (x / D₀) = D₀ * ∑ k ∈ Finset.range Q, φ k := by
  rw [sum_range_mul_blocks, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∀ r ∈ Finset.range D₀, φ ((k * D₀ + r) / D₀) = φ k := fun r hr => by
    rw [Nat.mul_comm, Nat.mul_add_div hD₀, Nat.div_eq_of_lt (Finset.mem_range.1 hr), add_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Cauchy–Schwarz for a weighted indicator over a range. -/
theorem sum_mul_ind_le (s : Finset ℕ) (W E : ℕ → ℝ) (hE : ∀ x, E x * E x = E x) :
    ∑ x ∈ s, W x * E x ≤ Real.sqrt (∑ x ∈ s, W x ^ 2) * Real.sqrt (∑ x ∈ s, E x) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt s W E
  have e : ∑ x ∈ s, E x ^ 2 = ∑ x ∈ s, E x :=
    Finset.sum_congr rfl fun x _ => by rw [sq, hE]
  rwa [e] at this

/-- `Tr_{k + Q_B} = Tr_k`. -/
theorem blockTrace_periodic (B : ℝ) {D : Finset ℕ} {h : ℕ} {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, ∀ x, w d (x + oaiQ B) = w d x) (a : ℕ → ℂ) {Y : Set ℤ}
    (hY : ∀ x : ℤ, x + (oaiQ B : ℤ) ∈ Y ↔ x ∈ Y) (D₀ k m : ℕ) (hm : 1 ≤ m) :
    blockTrace B D h w a Y D₀ (k + oaiQ B) m = blockTrace B D h w a Y D₀ k m := by
  unfold blockTrace
  rw [blockTrace_sum B w a Y D₀ _ m hm, blockTrace_sum B w a Y D₀ _ m hm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · congr 3
    have hp : ∀ n : ℤ, linePsi B h w Y (altLine (2 * m)) e (n + oaiQ B) =
        linePsi B h w Y (altLine (2 * m)) e n := linePsi_periodic B h hw hY _ e
    push_cast
    rw [show ((k : ℤ) + oaiQ B) * D₀ + r = (k * D₀ + r) + oaiQ B * D₀ by ring]
    exact oai_periodic_add_mul hp _ _
  · rfl

end

end GelfondSarnak.Morphic
