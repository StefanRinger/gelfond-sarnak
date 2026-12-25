import GelfondSarnak.LocalLaws.ToolsMarkovMgf3

/-!
# Lemma `a:markov-moments`, end theorem

Paper, `sections/local-limit-tools.tex`, Lemma `a:markov-moments`.

The statement is `MarkovMomentsNonemptyStatement`. The graph has at least one vertex
(`[Nonempty V]`), since otherwise there is no stationary probability row.

The even moments (a:markov-even) are derived from (a:markov-mgf) on the real axis (the paper
uses a martingale argument): `E e^{tZ_n} ≤ C₂e^{C₃nt²}` for `|t| ≤ δ`, Markov's inequality in the
form `|x|^{2r} ≤ (2r)!t^{−2r}(e^{tx} + e^{−tx})` at `t² = r/(C₃n)` when this is at most `δ²`,
and the trivial bound `|Z_n| ≤ Dn` otherwise.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Matrix Filter Topology
open scoped BigOperators Nat

/-- Paper: Lemma `a:markov-moments`, for a graph with at least one vertex. -/
def MarkovMomentsNonemptyStatement : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [Nonempty V] (G : MarkovGraph V E),
    G.Primitive → ∀ g : E → ℝ,
    (∃ (π h : V → ℝ) (μ v : ℝ), G.IsPoissonData g π h μ v) ∧
    ∀ (π h : V → ℝ) (μ v : ℝ), G.IsPoissonData g π h μ v →
      (∃ C ρ δ K : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < δ ∧ 0 ≤ K ∧ ∃ F : ℂ → ℂ,
        (∀ z : ℂ, ‖z‖ ≤ δ → ‖F z - (v : ℂ) * z ^ 2 / 2‖ ≤ K * ‖z‖ ^ 3) ∧
        ∀ ν : V → ℝ, (∀ i, 0 ≤ ν i) → ∑ i, ν i = 1 →
          (∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
            G.pathExpect ν n (fun w => |markovCentredSum g μ w| ^ (2 * r)) ≤
              4 * (C * n) ^ r * (r.factorial : ℝ)) ∧
          ∃ cν : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ δ → ‖cν z - 1‖ ≤ K * ‖z‖) ∧
            ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ δ →
              ‖G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ))) -
                  cν z * Complex.exp ((n : ℂ) * F z)‖ ≤ K * ‖z‖ * ρ ^ n) ∧
      (v = 0 ↔ ∀ e, g e - μ = h (G.src e) - h (G.tgt e))

namespace MarkovGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MarkovGraph V E)

/-! ### The path expectation -/

theorem pathExpect_mono {ν : V → ℝ} (hν0 : ∀ i, 0 ≤ ν i) (n : ℕ) {f f' : List E → ℝ}
    (h : ∀ w, f w ≤ f' w) : G.pathExpect ν n f ≤ G.pathExpect ν n f' := by
  unfold pathExpect
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h _) (G.chainWeight_nonneg _ _))
    (hν0 i)

theorem pathExpect_add (ν : V → ℝ) (n : ℕ) (f f' : List E → ℝ) :
    G.pathExpect ν n (fun w => f w + f' w) = G.pathExpect ν n f + G.pathExpect ν n f' := by
  unfold pathExpect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun w _ => by ring

theorem pathExpect_const_mul (ν : V → ℝ) (n : ℕ) (c : ℝ) (f : List E → ℝ) :
    G.pathExpect ν n (fun w => c * f w) = c * G.pathExpect ν n f := by
  unfold pathExpect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring

theorem pathExpect_const {ν : V → ℝ} (hν1 : ∑ i, ν i = 1) (n : ℕ) (c : ℝ) :
    G.pathExpect ν n (fun _ => c) = c := by
  unfold pathExpect
  simp_rw [← Finset.sum_mul, G.sum_chainWeight n, one_mul, ← Finset.sum_mul, hν1, one_mul]

theorem ofReal_pathExpect (ν : V → ℝ) (n : ℕ) (f : List E → ℝ) :
    ((G.pathExpect ν n f : ℝ) : ℂ) = G.pathExpectC ν n (fun w => (f w : ℂ)) := by
  unfold pathExpect pathExpectC
  push_cast; rfl

theorem abs_markovCentredSum_le (g : E → ℝ) (μ : ℝ) (n : ℕ) (w : Fin n → E) :
    |markovCentredSum g μ (List.ofFn w)| ≤ n * rewardBound g μ := by
  unfold markovCentredSum
  rw [List.map_ofFn, List.sum_ofFn]
  calc |∑ i, ((fun e => g e - μ) ∘ w) i| ≤ ∑ i, |((fun e => g e - μ) ∘ w) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, rewardBound g μ :=
        Finset.sum_le_sum fun i _ => abs_le_rewardBound g μ (w i)
    _ = n * rewardBound g μ := by simp

/-! ### Even moments from the moment generating function -/

theorem abs_pow_le_exp_add (x t : ℝ) (ht : 0 < t) (m : ℕ) :
    |x| ^ m ≤ (m ! : ℝ) / t ^ m * (Real.exp (t * x) + Real.exp (-(t * x))) := by
  have h1 := Real.pow_div_factorial_le_exp (x := t * |x|) (by positivity) m
  have h2 : Real.exp (t * |x|) ≤ Real.exp (t * x) + Real.exp (-(t * x)) := by
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
    · rw [hx]; linarith [Real.exp_pos (-(t * x))]
    · rw [hx, mul_neg]; linarith [Real.exp_pos (t * x)]
  have hm : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have htm : 0 < t ^ m := pow_pos ht m
  rw [mul_pow, div_le_iff₀ hm] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ htm]
  nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) m]

theorem two_mul_factorial_le (r : ℕ) : ((2 * r) ! : ℝ) ≤ (2 * r : ℝ) ^ r * (r ! : ℝ) := by
  have h := Nat.factorial_mul_descFactorial (show r ≤ 2 * r by omega)
  have h2 := Nat.descFactorial_le_pow (2 * r) r
  rw [show 2 * r - r = r by omega] at h
  have : (2 * r) ! ≤ (2 * r) ^ r * r ! := by
    rw [← h, mul_comm]; exact Nat.mul_le_mul_right _ h2
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
/-- (a:markov-even) from (a:markov-mgf). -/
theorem markov_even_of_mgf (g : E → ℝ) (μ : ℝ) {ν : V → ℝ} (hν0 : ∀ i, 0 ≤ ν i)
    (hν1 : ∑ i, ν i = 1) {ρ δ K v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 0 ≤ K) (F cν : ℂ → ℂ)
    (hF : ∀ z : ℂ, ‖z‖ ≤ δ → ‖F z - (v : ℂ) * z ^ 2 / 2‖ ≤ K * ‖z‖ ^ 3)
    (hc : ∀ z : ℂ, ‖z‖ ≤ δ → ‖cν z - 1‖ ≤ K * ‖z‖)
    (hmgf : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ δ →
      ‖G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ))) -
        cν z * Complex.exp ((n : ℂ) * F z)‖ ≤ K * ‖z‖ * ρ ^ n) :
    ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      G.pathExpect ν n (fun w => |markovCentredSum g μ w| ^ (2 * r)) ≤
        4 * ((max 1 (max (2 * Real.exp 1 * (|v| / 2 + K * δ + 1) * (1 + 2 * K * δ))
          (Real.exp 1 * rewardBound g μ ^ 2 / ((|v| / 2 + K * δ + 1) * δ ^ 2)))) * n) ^ r *
          (r ! : ℝ) := by
  set C₂ : ℝ := 1 + 2 * K * δ with hC₂
  set C₃ : ℝ := |v| / 2 + K * δ + 1 with hC₃
  set D : ℝ := rewardBound g μ with hD
  have hC₂1 : 1 ≤ C₂ := by rw [hC₂]; nlinarith
  have hC₃1 : 1 ≤ C₃ := by rw [hC₃]; nlinarith [abs_nonneg v]
  have hD1 : 1 ≤ D := one_le_rewardBound g μ
  set C : ℝ := max 1 (max (2 * Real.exp 1 * C₃ * C₂) (Real.exp 1 * D ^ 2 / (C₃ * δ ^ 2)))
    with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  -- the real exponential moment
  have hreal : ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      G.pathExpect ν n (fun w => Real.exp (t * markovCentredSum g μ w)) ≤
        C₂ * Real.exp (C₃ * n * t ^ 2) := by
    intro n t ht
    set z : ℂ := (t : ℂ) with hz
    have hzn : ‖z‖ = |t| := by rw [hz, Complex.norm_real, Real.norm_eq_abs]
    have hzδ : ‖z‖ ≤ δ := by rw [hzn]; exact ht
    have hcast : ((G.pathExpect ν n (fun w => Real.exp (t * markovCentredSum g μ w)) : ℝ) : ℂ) =
        G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ))) := by
      rw [ofReal_pathExpect]
      congr 1; funext w; rw [hz]; push_cast; rfl
    have hFn : ‖F z‖ ≤ (|v| / 2 + K * δ) * t ^ 2 := by
      have h1 := hF z hzδ
      have h2 : ‖(v : ℂ) * z ^ 2 / 2‖ = |v| / 2 * t ^ 2 := by
        rw [norm_div, norm_mul, norm_pow, hzn, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_two, sq_abs]; ring
      have h3 : K * ‖z‖ ^ 3 ≤ K * δ * t ^ 2 := by
        rw [hzn, pow_succ, ← sq_abs t]
        have : |t| ^ 2 * |t| ≤ |t| ^ 2 * δ := mul_le_mul_of_nonneg_left ht (by positivity)
        nlinarith
      calc ‖F z‖ = ‖(F z - (v : ℂ) * z ^ 2 / 2) + (v : ℂ) * z ^ 2 / 2‖ := by rw [sub_add_cancel]
        _ ≤ K * ‖z‖ ^ 3 + |v| / 2 * t ^ 2 := by rw [← h2]; exact norm_add_le_of_le h1 le_rfl
        _ ≤ K * δ * t ^ 2 + |v| / 2 * t ^ 2 := by linarith
        _ = (|v| / 2 + K * δ) * t ^ 2 := by ring
    have hexpn : ‖Complex.exp ((n : ℂ) * F z)‖ ≤ Real.exp (C₃ * n * t ^ 2) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have : ((n : ℂ) * F z).re = n * (F z).re := by simp
      rw [this]
      have h1 : (F z).re ≤ ‖F z‖ := Complex.re_le_norm _
      have h2 : (|v| / 2 + K * δ) * t ^ 2 ≤ C₃ * t ^ 2 := by
        rw [hC₃]; nlinarith [sq_nonneg t]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hcν : ‖cν z‖ ≤ 1 + K * δ := by
      have := hc z hzδ
      calc ‖cν z‖ = ‖(cν z - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖cν z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ K * δ + 1 := by
            rw [norm_one]; linarith [mul_le_mul_of_nonneg_left hzδ hK]
        _ = 1 + K * δ := by ring
    have hE1 : 1 ≤ Real.exp (C₃ * n * t ^ 2) := Real.one_le_exp (by positivity)
    have hm := hmgf n z hzδ
    have hrem : K * ‖z‖ * ρ ^ n ≤ K * δ := by
      have : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
      calc K * ‖z‖ * ρ ^ n ≤ K * δ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hzδ hK) this (by positivity) (by positivity)
        _ = K * δ := mul_one _
    set R := G.pathExpect ν n (fun w => Real.exp (t * markovCentredSum g μ w))
    have hR : R ≤ ‖(R : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self R
    rw [hcast] at hR
    calc R ≤ ‖G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ)))‖ := hR
      _ ≤ ‖cν z * Complex.exp ((n : ℂ) * F z)‖ + K * ‖z‖ * ρ ^ n := by
          have := norm_sub_norm_le
            (G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ))))
            (cν z * Complex.exp ((n : ℂ) * F z))
          linarith
      _ ≤ (1 + K * δ) * Real.exp (C₃ * n * t ^ 2) + K * δ := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hcν hexpn (norm_nonneg _) (by positivity)) hrem
      _ ≤ (1 + K * δ) * Real.exp (C₃ * n * t ^ 2) + K * δ * Real.exp (C₃ * n * t ^ 2) := by
          nlinarith [mul_nonneg hK hδ.le]
      _ = C₂ * Real.exp (C₃ * n * t ^ 2) := by rw [hC₂]; ring
  intro n r hn hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrf : (0 : ℝ) < r ! := by exact_mod_cast Nat.factorial_pos r
  have hCr : ∀ X : ℝ, 0 ≤ X → X ≤ C → X ^ r * (n : ℝ) ^ r * r ! ≤ (C * n) ^ r * r ! := by
    intro X hX hXC
    rw [mul_pow]
    have : X ^ r ≤ C ^ r := pow_le_pow_left₀ hX hXC r
    have hp : 0 ≤ (n : ℝ) ^ r * r ! := by positivity
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ C) r]
  have hCn : 0 ≤ (C * n) ^ r * r ! := by positivity
  have hexpr : Real.exp r = Real.exp 1 ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
  by_cases hcase : (r : ℝ) ≤ C₃ * δ ^ 2 * n
  · -- the exponential moment at `t² = r/(C₃n)`
    set t : ℝ := Real.sqrt (r / (C₃ * n)) with htdef
    have ht2 : t ^ 2 = r / (C₃ * n) := Real.sq_sqrt (by positivity)
    have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
    have htδ : t ≤ δ := by
      have : t ^ 2 ≤ δ ^ 2 := by
        rw [ht2, div_le_iff₀ (by positivity)]; nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) hδ.le this
    have hpt : ∀ w : List E, |markovCentredSum g μ w| ^ (2 * r) ≤
        ((2 * r) ! : ℝ) / t ^ (2 * r) * (Real.exp (t * markovCentredSum g μ w) +
          Real.exp ((-t) * markovCentredSum g μ w)) := by
      intro w
      have := abs_pow_le_exp_add (markovCentredSum g μ w) t ht0 (2 * r)
      rwa [neg_mul]
    have h1 := G.pathExpect_mono hν0 n hpt
    rw [G.pathExpect_const_mul, G.pathExpect_add] at h1
    have hA := hreal n t (by rw [abs_of_pos ht0]; exact htδ)
    have hB := hreal n (-t) (by rw [abs_neg, abs_of_pos ht0]; exact htδ)
    rw [neg_sq] at hB
    have hexp : Real.exp (C₃ * n * t ^ 2) = Real.exp r := by
      rw [ht2]; congr 1; field_simp
    rw [hexp] at hA hB
    have htpow : t ^ (2 * r) = (r / (C₃ * n)) ^ r := by rw [pow_mul, ht2]
    have hfac := two_mul_factorial_le r
    calc G.pathExpect ν n (fun w => |markovCentredSum g μ w| ^ (2 * r))
        ≤ ((2 * r) ! : ℝ) / t ^ (2 * r) * (C₂ * Real.exp r + C₂ * Real.exp r) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity))
      _ = 2 * C₂ * ((2 * r) ! : ℝ) * (C₃ * n / r) ^ r * Real.exp 1 ^ r := by
          rw [htpow, hexpr, div_pow, div_pow]
          field_simp
          ring
      _ ≤ 2 * C₂ * ((2 * r : ℝ) ^ r * r !) * (C₃ * n / r) ^ r * Real.exp 1 ^ r := by
          gcongr
      _ = 2 * C₂ * (2 * Real.exp 1 * C₃) ^ r * (n : ℝ) ^ r * r ! := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
          field_simp
      _ ≤ 2 * (2 * Real.exp 1 * C₃ * C₂) ^ r * (n : ℝ) ^ r * r ! := by
          have hC₂r : C₂ ≤ C₂ ^ r := by
            calc C₂ = C₂ ^ 1 := (pow_one _).symm
              _ ≤ C₂ ^ r := pow_le_pow_right₀ hC₂1 hr
          rw [mul_pow (2 * Real.exp 1 * C₃) C₂ r]
          have hp : 0 ≤ (2 * Real.exp 1 * C₃) ^ r * (n : ℝ) ^ r * r ! := by positivity
          nlinarith
      _ ≤ 4 * (C * n) ^ r * r ! := by
          have h := hCr (2 * Real.exp 1 * C₃ * C₂) (by positivity)
            ((le_max_left _ _).trans (le_max_right _ _))
          nlinarith
  · -- the trivial bound
    have hcase' : C₃ * δ ^ 2 * n < r := lt_of_not_ge hcase
    have hpt : ∀ w : Fin n → E, |markovCentredSum g μ (List.ofFn w)| ^ (2 * r) ≤
        (n * D) ^ (2 * r) := fun w =>
      pow_le_pow_left₀ (abs_nonneg _) (abs_markovCentredSum_le g μ n w) _
    have h1 : G.pathExpect ν n (fun w => |markovCentredSum g μ w| ^ (2 * r)) ≤ (n * D) ^ (2 * r) := by
      calc G.pathExpect ν n (fun w => |markovCentredSum g μ w| ^ (2 * r))
          ≤ G.pathExpect ν n (fun _ => (n * D) ^ (2 * r)) := by
            unfold pathExpect
            exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w)
                (G.chainWeight_nonneg _ _)) (hν0 i)
        _ = (n * D) ^ (2 * r) := G.pathExpect_const hν1 n _
    have hnn : (n : ℝ) ^ 2 ≤ n * (r / (C₃ * δ ^ 2)) := by
      rw [sq]
      apply mul_le_mul_of_nonneg_left _ hn0.le
      rw [le_div_iff₀ (by positivity)]; linarith
    have hrr : (r : ℝ) ^ r ≤ Real.exp 1 ^ r * r ! := by
      have := Real.pow_div_factorial_le_exp (x := (r : ℝ)) hr0.le r
      rw [div_le_iff₀ hrf, hexpr] at this
      exact this
    calc G.pathExpect ν n (fun w => |markovCentredSum g μ w| ^ (2 * r))
        ≤ (n * D) ^ (2 * r) := h1
      _ = (D ^ 2 * (n : ℝ) ^ 2) ^ r := by rw [pow_mul]; ring
      _ ≤ (D ^ 2 * (n * (r / (C₃ * δ ^ 2)))) ^ r := by gcongr
      _ = (D ^ 2 / (C₃ * δ ^ 2)) ^ r * (n : ℝ) ^ r * (r : ℝ) ^ r := by
          rw [← mul_pow, ← mul_pow]; congr 1; field_simp
      _ ≤ (D ^ 2 / (C₃ * δ ^ 2)) ^ r * (n : ℝ) ^ r * (Real.exp 1 ^ r * r !) := by gcongr
      _ = (Real.exp 1 * D ^ 2 / (C₃ * δ ^ 2)) ^ r * (n : ℝ) ^ r * r ! := by
          rw [mul_div_assoc, mul_pow]; ring
      _ ≤ 4 * (C * n) ^ r * r ! := by
          have h := hCr _ (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
          linarith

end MarkovGraph

end GelfondSarnak.LocalLaws
