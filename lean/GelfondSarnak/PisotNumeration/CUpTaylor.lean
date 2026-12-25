import GelfondSarnak.PisotNumeration.CUpLeafLinear
import GelfondSarnak.Local.FormalEvaluation
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Taylor propagation along an edge of the tree

Paper: c:upper-tree, "Insertion and linearization". On an edge `u → v` of parent order
`k`, with `z(v) = z(u) + D_u t'_0` and `D_v = D_u l_v`,
`D_v^i Φ_{ι,i}(z(v)) = l_v^i ∑_{j ≥ i} binom(j,i) D_u^j Φ_{ι,j}(z(u)) (t'_0)^{j-i}`
(`cup_taylor_edge_identity`, `Φ_{ι,j} = P_ι^{(j)}/j!` the Hasse derivative). The child
coordinate is `q_{b(v)} = M q_{b(u)}` with an integral band matrix `M`. Then the new `j = k`
term is controlled by the adaptive return at `u` (hypothesis `hnew`, which already contains the
reduction of the pending variables), and the inherited terms `j > k` by the parent's bound
(`hpar`), giving for all `k ≤ i ≤ s`
`‖q_{b(v)}(D_v^i Φ_{ι,i}(z(v)))‖ ≤ δ_new + (s+1) 2^s l^s T_0^s d μ δ_par`
(`cup_taylor_propagation`), where `|t'_0| ≤ T_0` and `|M| ≤ μ`. Iterating down a path gives the
hypotheses of c:leaf-linearization.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Polynomial
open scoped BigOperators

/-- Taylor expansion of a Hasse derivative. -/
theorem cup_hasseDeriv_eval_add {s : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ s) (i : ℕ) (z h : ℝ) :
    (hasseDeriv i P).eval (z + h) = ∑ m ∈ Finset.range (s + 1),
      ((m + i).choose m : ℝ) * (hasseDeriv (m + i) P).eval z * h ^ m := by
  have hdeg : (hasseDeriv i P).natDegree ≤ s :=
    (natDegree_hasseDeriv_le P i).trans (by omega)
  rw [cupLeaf_eval_add_eq_sum _ hdeg]
  apply Finset.sum_congr rfl
  intro m _
  have hc := congrArg (fun F => F P) (hasseDeriv_comp (R := ℝ) m i)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply] at hc
  rw [hc, nsmul_eq_mul, eval_mul, eval_natCast]

/-- Paper: c:upper-tree, the edge identity
`D_v^i Φ_i(z + D_u t) = l^i ∑_m binom(m+i, m) D_u^{m+i} Φ_{m+i}(z) t^m` for `D_v = D_u l`. -/
theorem cup_taylor_edge_identity {s : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ s) (i : ℕ)
    (z Du l t : ℝ) :
    (Du * l) ^ i * (hasseDeriv i P).eval (z + Du * t) = ∑ m ∈ Finset.range (s + 1),
      l ^ i * ((m + i).choose m : ℝ) * t ^ m * (Du ^ (m + i) * (hasseDeriv (m + i) P).eval z) := by
  rw [cup_hasseDeriv_eval_add P hP, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem cup_circleNorm_matrix_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) {μ : ℝ}
    (hM : ∀ a b, |(M a b : ℝ)| ≤ μ) (x : ℝ) (wu : Fin d → ℝ) {δ : ℝ}
    (hδ : ∀ n, circleNorm (x * wu n) ≤ δ) (m : Fin d) :
    circleNorm (x * (M.map (fun z : ℤ => (z : ℝ))).mulVec wu m) ≤ d * μ * δ := by
  have heq : x * (M.map (fun z : ℤ => (z : ℝ))).mulVec wu m =
      ∑ n, ((M m n : ℤ) : ℝ) * (x * wu n) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _; ring
  rw [heq]
  calc circleNorm (∑ n, ((M m n : ℤ) : ℝ) * (x * wu n))
      ≤ ∑ n, circleNorm (((M m n : ℤ) : ℝ) * (x * wu n)) := circleNorm_sum_le _ _
    _ ≤ ∑ _n : Fin d, μ * δ := by
        apply Finset.sum_le_sum; intro n _
        exact (Local.circleNorm_int_mul_le _ _).trans
          (mul_le_mul (hM m n) (hδ n) (circleNorm_nonneg _) ((abs_nonneg _).trans (hM m n)))
    _ = d * μ * δ := by simp [mul_assoc]

/-- Paper: c:upper-tree, Taylor propagation along one edge of parent order `k`. -/
theorem cup_taylor_propagation {d s k : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ s)
    (wu : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℤ) {μ : ℝ} (hM : ∀ a b, |(M a b : ℝ)| ≤ μ)
    (z : ℝ) (Du : ℤ) (l : ℕ) (hl : 1 ≤ l) (t0 : ℤ) {T0 : ℝ} (ht0 : |(t0 : ℝ)| ≤ T0)
    (hT0 : 1 ≤ T0) {δpar δnew : ℝ} (hδpar : 0 ≤ δpar) (hδnew : 0 ≤ δnew)
    (hpar : ∀ j, k < j → j ≤ s → ∀ n,
      circleNorm ((Du : ℝ) ^ j * (hasseDeriv j P).eval z * wu n) ≤ δpar)
    (hnew : ∀ m, circleNorm ((l : ℝ) ^ k * ((Du : ℝ) ^ k * (hasseDeriv k P).eval z) *
      (M.map (fun z : ℤ => (z : ℝ))).mulVec wu m) ≤ δnew) :
    ∀ i, k ≤ i → i ≤ s → ∀ m,
      circleNorm (((Du * l : ℤ) : ℝ) ^ i * (hasseDeriv i P).eval (z + Du * t0) *
        (M.map (fun z : ℤ => (z : ℝ))).mulVec wu m) ≤
        δnew + (s + 1) * 2 ^ s * (l : ℝ) ^ s * T0 ^ s * d * μ * δpar := by
  intro i hki his m
  set wv := (M.map (fun z : ℤ => (z : ℝ))).mulVec wu with hwv
  have hμ : 0 ≤ μ := by
    by_cases hd : d = 0
    · -- no coordinates: the bound is trivial
      exact (Fin.elim0 (hd ▸ m))
    · exact (abs_nonneg _).trans (hM ⟨0, Nat.pos_of_ne_zero hd⟩ ⟨0, Nat.pos_of_ne_zero hd⟩)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  let term (m' : ℕ) : ℝ := (l : ℝ) ^ i * ((m' + i).choose m' : ℝ) * (t0 : ℝ) ^ m' *
    ((Du : ℝ) ^ (m' + i) * (hasseDeriv (m' + i) P).eval z)
  have hid : ((Du * l : ℤ) : ℝ) ^ i * (hasseDeriv i P).eval (z + Du * t0) * wv m =
      ∑ m' ∈ Finset.range (s + 1), term m' * wv m := by
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    exact cup_taylor_edge_identity P hP i z Du l t0
  rw [hid]
  -- the bound for the terms with `m' + i > k`
  set E : ℝ := 2 ^ s * (l : ℝ) ^ s * T0 ^ s * d * μ * δpar with hE
  have hE0 : 0 ≤ E := by positivity
  have hold (m' : ℕ) (hk' : k < m' + i) : circleNorm (term m' * wv m) ≤ E := by
    by_cases hs' : m' + i ≤ s
    · let n : ℤ := (l : ℤ) ^ i * ((m' + i).choose m' : ℤ) * t0 ^ m'
      have hn : term m' * wv m = (n : ℝ) *
          (((Du : ℝ) ^ (m' + i) * (hasseDeriv (m' + i) P).eval z) * wv m) := by
        simp only [term, n]; push_cast; ring
      rw [hn]
      have hmat := cup_circleNorm_matrix_le M hM ((Du : ℝ) ^ (m' + i) *
        (hasseDeriv (m' + i) P).eval z) wu (hpar (m' + i) hk' hs') m
      have hnb : |(n : ℝ)| ≤ 2 ^ s * (l : ℝ) ^ s * T0 ^ s := by
        simp only [n]; push_cast
        rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
        have h1 : (l : ℝ) ^ i ≤ (l : ℝ) ^ s := pow_le_pow_right₀ hl1 his
        have h2 : (((m' + i).choose m' : ℕ) : ℝ) ≤ 2 ^ s := by
          have := (Nat.choose_le_two_pow (m' + i) m').trans (Nat.pow_le_pow_right (by norm_num) hs')
          exact_mod_cast this
        have h3 : |(t0 : ℝ)| ^ m' ≤ T0 ^ s :=
          (pow_le_pow_left₀ (abs_nonneg _) ht0 m').trans (pow_le_pow_right₀ hT0 (by omega))
        calc (l : ℝ) ^ i * (((m' + i).choose m' : ℕ) : ℝ) * |(t0 : ℝ)| ^ m'
            ≤ (l : ℝ) ^ s * 2 ^ s * T0 ^ s := by gcongr
          _ = 2 ^ s * (l : ℝ) ^ s * T0 ^ s := by ring
      calc circleNorm ((n : ℝ) * (((Du : ℝ) ^ (m' + i) * (hasseDeriv (m' + i) P).eval z) * wv m))
          ≤ |(n : ℝ)| * circleNorm (((Du : ℝ) ^ (m' + i) * (hasseDeriv (m' + i) P).eval z) *
              wv m) := Local.circleNorm_int_mul_le _ _
        _ ≤ (2 ^ s * (l : ℝ) ^ s * T0 ^ s) * (d * μ * δpar) :=
            mul_le_mul hnb hmat (circleNorm_nonneg _) (by positivity)
        _ = E := by rw [hE]; ring
    · have hz : hasseDeriv (m' + i) P = 0 :=
        hasseDeriv_eq_zero_of_lt_natDegree P _ (by omega)
      simp only [term, hz, eval_zero, mul_zero, zero_mul, circleNorm_zero]
      exact hE0
  calc circleNorm (∑ m' ∈ Finset.range (s + 1), term m' * wv m)
      ≤ ∑ m' ∈ Finset.range (s + 1), circleNorm (term m' * wv m) := circleNorm_sum_le _ _
    _ ≤ ∑ m' ∈ Finset.range (s + 1), ((if m' = 0 ∧ i = k then δnew else 0) + E) := by
        apply Finset.sum_le_sum
        intro m' _
        by_cases h0 : m' = 0 ∧ i = k
        · obtain ⟨rfl, rfl⟩ := h0
          simp only [and_self, if_true]
          have : term 0 * wv m = (l : ℝ) ^ i * ((Du : ℝ) ^ i * (hasseDeriv i P).eval z) * wv m := by
            simp only [term, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, zero_add]
          rw [this]
          linarith [hnew m]
        · rw [if_neg h0, zero_add]
          apply hold
          by_contra hle
          apply h0
          constructor <;> omega
    _ ≤ δnew + (s + 1) * E := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        have : ∑ m' ∈ Finset.range (s + 1), (if m' = 0 ∧ i = k then δnew else 0) ≤ δnew := by
          calc ∑ m' ∈ Finset.range (s + 1), (if m' = 0 ∧ i = k then δnew else 0)
              ≤ ∑ m' ∈ Finset.range (s + 1), (if m' = 0 then δnew else 0) := by
                apply Finset.sum_le_sum; intro m' _
                split_ifs <;> simp_all
            _ = δnew := by rw [Finset.sum_ite_eq' (Finset.range (s + 1)) 0]; simp
        linarith
    _ = δnew + (s + 1) * 2 ^ s * (l : ℝ) ^ s * T0 ^ s * d * μ * δpar := by rw [hE]; ring

end GelfondSarnak.PisotNumeration
