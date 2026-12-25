import GelfondSarnak.Automata.Markov
import GelfondSarnak.Automata.ResetCounting
import Mathlib.Tactic.FieldSimp

/-!
# Uniform convergence for a finite primitive transition kernel

The proof constructs a moving scalar centre and sums its geometric increments.
It therefore proves the common limit directly, without invoking a stationary
distribution as an additional input.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped BigOperators Topology
open Filter

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Paper: b:aut-primitive-means. A positive common mass in every
transition entry gives a genuine contraction factor. -/
theorem markov_contraction_factor (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (ε : ℝ) (hε : 0 < ε)
    (hminor : ∀ i j, ε ≤ K i j) :
    0 ≤ 1 - Fintype.card S * ε ∧ 1 - Fintype.card S * ε < 1 := by
  have hcard : (0 : ℝ) < Fintype.card S := by
    exact_mod_cast Fintype.card_pos
  have hsum : (Fintype.card S : ℝ) * ε ≤ 1 := by
    let i : S := Classical.choice inferInstance
    calc
      (Fintype.card S : ℝ) * ε = ∑ _j : S, ε := by simp
      _ ≤ ∑ j : S, K i j := Finset.sum_le_sum fun j _ => hminor i j
      _ = 1 := Matrix.sum_row_of_mem_rowStochastic hK i
  constructor
  · linarith
  · have := mul_pos hcard hε
    linarith

/-- Paper: b:aut-primitive-means. Every iterate is geometrically close
to the explicitly constructed common centre. -/
theorem markov_center_error (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (ε : ℝ) (hε : 0 < ε)
    (hminor : ∀ i j, ε ≤ K i j) (f : S → ℂ) (B : ℝ)
    (hf : ∀ j, ‖f j‖ ≤ B) (n : ℕ) (i : S) :
    ‖markovApply (K ^ n) f i - markovCenter K ε f n‖ ≤
      (1 - Fintype.card S * ε) ^ n * B := by
  have hr := (markov_contraction_factor K hK ε hε hminor).1
  induction n generalizing i with
  | zero => simpa [markovCenter] using hf i
  | succ n ih =>
    rw [markov_center_step K hK]
    calc
      ‖markovApply (markovRemainder K ε)
          (fun j => markovApply (K ^ n) f j - markovCenter K ε f n) i‖
          ≤ (1 - Fintype.card S * ε) *
            ((1 - Fintype.card S * ε) ^ n * B) :=
        markovApply_norm_le _ (fun i j => sub_nonneg.mpr (hminor i j)) _
          (markovRemainder_mass K hK ε) _ _ ih i
      _ = (1 - Fintype.card S * ε) ^ (n + 1) * B := by ring

/-- Paper: b:aut-primitive-means. The increment of the common centre
is the common mass times the sum of the preceding errors. -/
theorem markov_center_increment (K : Matrix S S ℝ) (ε : ℝ)
    (f : S → ℂ) (n : ℕ) :
    markovCenter K ε f (n + 1) - markovCenter K ε f n =
      (ε : ℂ) * ∑ j, (markovApply (K ^ n) f j - markovCenter K ε f n) := by
  simp only [markovCenter, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- Paper: b:aut-primitive-means. The common centre has summable
geometric increments with an explicit constant. -/
theorem markov_center_increment_bound (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (ε : ℝ) (hε : 0 < ε)
    (hminor : ∀ i j, ε ≤ K i j) (f : S → ℂ) (B : ℝ)
    (hf : ∀ j, ‖f j‖ ≤ B) (n : ℕ) :
    dist (markovCenter K ε f n) (markovCenter K ε f (n + 1)) ≤
      ((Fintype.card S : ℝ) * ε * B) * (1 - Fintype.card S * ε) ^ n := by
  rw [dist_comm, dist_eq_norm, markov_center_increment, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  calc
    ε * ‖∑ j, (markovApply (K ^ n) f j - markovCenter K ε f n)‖
      ≤ ε * ∑ j, ‖markovApply (K ^ n) f j - markovCenter K ε f n‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hε.le
    _ ≤ ε * ∑ _j : S, (1 - Fintype.card S * ε) ^ n * B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        markov_center_error K hK ε hε hminor f B hf n j) hε.le
    _ = ((Fintype.card S : ℝ) * ε * B) *
        (1 - Fintype.card S * ε) ^ n := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- Paper: b:aut-primitive-means. A strictly positive finite Markov
kernel has one limit for every initial state, with a uniform geometric rate. -/
theorem markov_positive_uniform_limit (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (ε : ℝ) (hε : 0 < ε)
    (hminor : ∀ i j, ε ≤ K i j) (f : S → ℂ) (B : ℝ)
    (hf : ∀ j, ‖f j‖ ≤ B) :
    ∃ c : ℂ, ∀ n i, ‖markovApply (K ^ n) f i - c‖ ≤
      2 * B * (1 - Fintype.card S * ε) ^ n := by
  let r : ℝ := 1 - Fintype.card S * ε
  have hr : r < 1 := (markov_contraction_factor K hK ε hε hminor).2
  have hu := markov_center_increment_bound K hK ε hε hminor f B hf
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r (Fintype.card S * ε * B) hr hu)
  refine ⟨c, fun n i => ?_⟩
  have htail := dist_le_of_le_geometric_of_tendsto r
    (Fintype.card S * ε * B) hr hu hc n
  have htail' : ‖markovCenter K ε f n - c‖ ≤ B * r ^ n := by
    rw [dist_eq_norm] at htail
    have hden : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr)
    have heq : Fintype.card S * ε * B * r ^ n / (1 - r) = B * r ^ n := by
      apply (div_eq_iff hden).2
      dsimp [r]
      ring
    rwa [heq] at htail
  calc
    ‖markovApply (K ^ n) f i - c‖ ≤
        ‖markovApply (K ^ n) f i - markovCenter K ε f n‖ +
          ‖markovCenter K ε f n - c‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (markovApply (K ^ n) f i) (markovCenter K ε f n) c
    _ ≤ r ^ n * B + B * r ^ n :=
      add_le_add (markov_center_error K hK ε hε hminor f B hf n i) htail'
    _ = 2 * B * r ^ n := by ring

/-- Paper: b:aut-primitive-means. Positivity of one common matrix
power suffices; intermediate digit lengths retain the same common limit. -/
theorem markov_primitive_uniform_limit (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (b : ℕ) (hb : 0 < b)
    (ε : ℝ) (hε : 0 < ε) (hminor : ∀ i j, ε ≤ (K ^ b) i j)
    (f : S → ℂ) (B : ℝ) (hf : ∀ j, ‖f j‖ ≤ B) :
    ∃ c : ℂ, ∀ n i, ‖markovApply (K ^ n) f i - c‖ ≤
      2 * B * (1 - Fintype.card S * ε) ^ (n / b) := by
  have hpow : K ^ b ∈ Matrix.rowStochastic ℝ S :=
    (Matrix.rowStochastic ℝ S).pow_mem hK b
  obtain ⟨c, hc⟩ := markov_positive_uniform_limit (K ^ b) hpow ε hε hminor f B hf
  refine ⟨c, fun n i => ?_⟩
  have hn : n % b + b * (n / b) = n := Nat.mod_add_div n b
  have heq : K ^ n = K ^ (n % b) * (K ^ b) ^ (n / b) := by
    rw [← pow_mul, ← pow_add, hn]
  rw [heq, markovApply_mul]
  exact markovApply_distance_le (K ^ (n % b))
    ((Matrix.rowStochastic ℝ S).pow_mem hK _) _ c _ (hc (n / b)) i

/-- Paper: b:aut-primitive-means. The convergence is uniform in the
starting state, in the epsilon formulation needed for arbitrary prefix blocks. -/
theorem markov_primitive_uniform_convergence (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (b : ℕ) (hb : 0 < b)
    (ε : ℝ) (hε : 0 < ε) (hminor : ∀ i j, ε ≤ (K ^ b) i j)
    (f : S → ℂ) (B : ℝ) (hf : ∀ j, ‖f j‖ ≤ B) :
    ∃ c : ℂ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ i : S, ‖markovApply (K ^ n) f i - c‖ < δ := by
  obtain ⟨c, hc⟩ := markov_primitive_uniform_limit K hK b hb ε hε hminor f B hf
  refine ⟨c, fun δ hδ => ?_⟩
  have hr := markov_contraction_factor (K ^ b)
    ((Matrix.rowStochastic ℝ S).pow_mem hK b) ε hε hminor
  have hrate : Tendsto
      (fun n : ℕ => 2 * B * (1 - Fintype.card S * ε) ^ (n / b))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).comp
        (tendsto_number_of_reset_trials hb))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hrate).2 δ hδ)
  exact ⟨N, fun n hn i => (hc n i).trans_lt (hN n hn)⟩

end GelfondSarnak.Automata
