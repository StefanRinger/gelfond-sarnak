import GelfondSarnak.Morphic.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Finite-prime transfer with an `L²` input (Paper, `a:prime-transfer`)

A Turán–Kubilius type finite inequality: for a finite set `𝓟` of primes,
`V = ∑_{p∈𝓟} 1/p`, `J = |𝓟|`, a multiplicative `b` with `|b| ≤ C`, `C ≥ 1`, and
`w` vanishing outside `[1,N]`,
`V |N⁻¹ ∑_{n≤N} b(n) w(n)| ≤ C A_N √(V + (J²+2JV)/N) + (C+C²) R_N + C² √(D_N + 2E_N)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Finset
open scoped BigOperators ComplexConjugate

/-! ### Counting multiples -/

theorem Icc_one_eq_Ioc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem card_filter_dvd_Icc (N d : ℕ) : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  rw [Icc_one_eq_Ioc]
  exact Nat.Ioc_filter_dvd_card_eq_div N d

theorem natDiv_ge (N p : ℕ) (hp : 0 < p) : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h1 : N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
  have h2 : N % p < p := Nat.mod_lt N hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  have h3 : (N : ℝ) = p * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) := by exact_mod_cast h1
  have h4 : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast h2
  nlinarith

theorem natDiv_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

/-! ### The variance of the prime-divisor count -/

/-- `Ω_𝓟(n) = #{p ∈ 𝓟 : p ∣ n}`. -/
noncomputable def omegaP (Ps : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ Ps, if p ∣ n then (1 : ℝ) else 0

/-- `V = ∑_{p ∈ 𝓟} 1/p`. -/
noncomputable def primeV (Ps : Finset ℕ) : ℝ := ∑ p ∈ Ps, (p : ℝ)⁻¹

theorem primeV_nonneg (Ps : Finset ℕ) : 0 ≤ primeV Ps :=
  Finset.sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)

theorem sum_omegaP (Ps : Finset ℕ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, omegaP Ps n = ∑ p ∈ Ps, ((N / p : ℕ) : ℝ) := by
  unfold omegaP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_boole, card_filter_dvd_Icc]

theorem sum_omegaP_sq (Ps : Finset ℕ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, omegaP Ps n ^ 2 = ∑ p ∈ Ps, ∑ q ∈ Ps,
      (((Finset.Icc 1 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) := by
  unfold omegaP
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]

theorem card_pair_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) {p q : ℕ} (hp : p ∈ Ps)
    (hq : q ∈ Ps) :
    (((Finset.Icc 1 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) ≤
      (if p = q then (N : ℝ) / p else 0) + (N : ℝ) / ((p : ℝ) * q) := by
  have hpp := hPs p hp
  have hqp := hPs q hq
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    have : (Finset.Icc 1 N).filter (fun n => p ∣ n ∧ p ∣ n) =
        (Finset.Icc 1 N).filter (fun n => p ∣ n) := by simp
    rw [this, card_filter_dvd_Icc]
    have : (0 : ℝ) ≤ (N : ℝ) / ((p : ℝ) * p) := by positivity
    linarith [natDiv_le N p]
  · rw [if_neg hpq, zero_add]
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hpq
    have : (Finset.Icc 1 N).filter (fun n => p ∣ n ∧ q ∣ n) =
        (Finset.Icc 1 N).filter (fun n => p * q ∣ n) := by
      refine Finset.filter_congr fun n _ => ?_
      exact ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
    rw [this, card_filter_dvd_Icc]
    have := natDiv_le N (p * q)
    push_cast at this
    exact this

/-- `∑_{n ≤ N} (Ω(n) - V)² ≤ N V + 2 J V`. -/
theorem sum_omegaP_sub_sq_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (omegaP Ps n - primeV Ps) ^ 2 ≤
      N * primeV Ps + 2 * Ps.card * primeV Ps := by
  set V := primeV Ps with hV
  have hV0 : 0 ≤ V := primeV_nonneg Ps
  have hexp : ∑ n ∈ Finset.Icc 1 N, (omegaP Ps n - V) ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, omegaP Ps n ^ 2 - 2 * V * ∑ n ∈ Finset.Icc 1 N, omegaP Ps n +
        N * V ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, Finset.mul_sum]
    simp only [nsmul_eq_mul, Nat.add_sub_cancel]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun n _ => by ring
  have hsq : ∑ n ∈ Finset.Icc 1 N, omegaP Ps n ^ 2 ≤ N * V + N * V ^ 2 := by
    rw [sum_omegaP_sq]
    calc ∑ p ∈ Ps, ∑ q ∈ Ps, (((Finset.Icc 1 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ)
        ≤ ∑ p ∈ Ps, ∑ q ∈ Ps, ((if p = q then (N : ℝ) / p else 0) + (N : ℝ) / ((p : ℝ) * q)) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
            card_pair_le Ps hPs N hp hq
      _ = N * V + N * V ^ 2 := by
          have h1 : ∀ p ∈ Ps, ∑ q ∈ Ps, ((if p = q then (N : ℝ) / p else 0) +
              (N : ℝ) / ((p : ℝ) * q)) = (N : ℝ) / p + ∑ q ∈ Ps, (N : ℝ) / ((p : ℝ) * q) := by
            intro p hp
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hp]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          have e1 : ∑ p ∈ Ps, (N : ℝ) / p = N * V := by
            rw [hV, primeV, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => div_eq_mul_inv _ _
          have e2 : ∑ p ∈ Ps, ∑ q ∈ Ps, (N : ℝ) / ((p : ℝ) * q) = N * V ^ 2 := by
            rw [hV, primeV, sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ => by ring
          rw [e1, e2]
  have hsum : N * V - Ps.card ≤ ∑ n ∈ Finset.Icc 1 N, omegaP Ps n := by
    rw [sum_omegaP]
    calc (N : ℝ) * V - Ps.card = ∑ p ∈ Ps, ((N : ℝ) / p - 1) := by
          rw [Finset.sum_sub_distrib, hV, primeV, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          congr 1
      _ ≤ ∑ p ∈ Ps, ((N / p : ℕ) : ℝ) :=
          Finset.sum_le_sum fun p hp => natDiv_ge N p (hPs p hp).pos
  rw [hexp]
  nlinarith

/-! ### Reindexing multiples -/

/-- For `f` vanishing outside `[1,N]`: `∑_{n ≤ N, p ∣ n} f(n) = ∑_{m ≤ N} f(pm)`. -/
theorem sum_filter_dvd_eq_sum_mul {M : Type*} [AddCommMonoid M] {N p : ℕ} (hp : 0 < p)
    (f : ℕ → M) (hf : ∀ n, n ∉ Finset.Icc 1 N → f n = 0) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), f n = ∑ m ∈ Finset.Icc 1 N, f (p * m) := by
  rw [← Finset.sum_image (f := f) (g := fun m => p * m)
    (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hn
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at h1
      · exact h
    · exact le_trans (Nat.le_mul_of_pos_left k hp) h2
  · intro x hx hnot
    apply hf
    intro hxI
    apply hnot
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨hxI, dvd_mul_right p m⟩

/-- Shortening the range of `m` to `m ≤ N/k` when `f(m) = 0` for `km > N`. -/
theorem sum_Icc_div_eq {M : Type*} [AddCommMonoid M] {N k : ℕ} (hk : 0 < k) (f : ℕ → M)
    (hf : ∀ m, N < k * m → f m = 0) :
    ∑ m ∈ Finset.Icc 1 (N / k), f m = ∑ m ∈ Finset.Icc 1 N, f m := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (Nat.div_le_self N k)) ?_
  intro m hm hnot
  apply hf
  rw [Finset.mem_Icc] at hm hnot
  have : N / k < m := by
    by_contra h
    exact hnot ⟨hm.1, by omega⟩
  rw [Nat.div_lt_iff_lt_mul hk] at this
  linarith [mul_comm m k]

/-- Splitting a sum at a point of the index set. -/
theorem sum_split_lt_gt {M : Type*} [AddCommMonoid M] (Ps : Finset ℕ) {p : ℕ} (hp : p ∈ Ps)
    (f : ℕ → M) :
    ∑ q ∈ Ps, f q = f p + ∑ q ∈ Ps.filter (fun q => p < q), f q +
      ∑ q ∈ Ps.filter (fun q => q < p), f q := by
  rw [← Finset.sum_filter_add_sum_filter_not Ps (fun q => p < q)]
  have : Ps.filter (fun q => ¬ p < q) = insert p (Ps.filter (fun q => q < p)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, not_lt]
    constructor
    · rintro ⟨hq, hqp⟩
      rcases lt_or_eq_of_le hqp with h | h
      · exact Or.inr ⟨hq, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hq, h.le⟩
  rw [this, Finset.sum_insert (by simp)]
  rw [add_comm (f p), add_assoc, add_comm]
  abel

/-- For a symmetric `g`, `∑_{p,q} g(p,q) = ∑_p g(p,p) + 2 ∑_{p<q} g(p,q)`. -/
theorem sum_sum_symm (Ps : Finset ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ p q, g p q = g q p) :
    ∑ p ∈ Ps, ∑ q ∈ Ps, g p q = ∑ p ∈ Ps, g p p +
      2 * ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q), g p q := by
  have h1 : ∑ p ∈ Ps, ∑ q ∈ Ps, g p q = ∑ p ∈ Ps, (g p p +
      ∑ q ∈ Ps.filter (fun q => p < q), g p q + ∑ q ∈ Ps.filter (fun q => q < p), g p q) :=
    Finset.sum_congr rfl fun p hp => sum_split_lt_gt Ps hp (g p)
  have h2 : ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => q < p), g p q =
      ∑ q ∈ Ps, ∑ p ∈ Ps.filter (fun p => q < p), g p q := by
    refine Finset.sum_comm' fun x y => ?_
    simp only [Finset.mem_filter]
    tauto
  have h3 : ∑ q ∈ Ps, ∑ p ∈ Ps.filter (fun p => q < p), g p q =
      ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q), g p q :=
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => hg p q
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h3]
  ring

/-! ### The three pieces -/

theorem norm_sum_variance_le (Ps : Finset ℕ) (N : ℕ) {C : ℝ} (hC0 : 0 ≤ C) (b w : ℕ → ℂ)
    (hbC : ∀ n, ‖b n‖ ≤ C) :
    ‖∑ n ∈ Finset.Icc 1 N, ((primeV Ps - omegaP Ps n : ℝ) : ℂ) * (b n * w n)‖ ≤
      C * (Real.sqrt (∑ n ∈ Finset.Icc 1 N, (omegaP Ps n - primeV Ps) ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖w n‖ ^ 2)) := by
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖((primeV Ps - omegaP Ps n : ℝ) : ℂ) * (b n * w n)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, C * (|omegaP Ps n - primeV Ps| * ‖w n‖) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        calc |omegaP Ps n - primeV Ps| * (‖b n‖ * ‖w n‖)
            = ‖b n‖ * (|omegaP Ps n - primeV Ps| * ‖w n‖) := by ring
          _ ≤ C * (|omegaP Ps n - primeV Ps| * ‖w n‖) :=
              mul_le_mul_of_nonneg_right (hbC n) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = C * ∑ n ∈ Finset.Icc 1 N, |omegaP Ps n - primeV Ps| * ‖w n‖ := by rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        have := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 N)
          (fun n => |omegaP Ps n - primeV Ps|) (fun n => ‖w n‖)
        simp only [sq_abs] at this
        exact this

theorem sum_omega_mul_eq (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) (b w : ℕ → ℂ)
    (hw : ∀ n, n ∉ Finset.Icc 1 N → w n = 0) :
    ∑ n ∈ Finset.Icc 1 N, ((omegaP Ps n : ℝ) : ℂ) * (b n * w n) =
      ∑ p ∈ Ps, ∑ m ∈ Finset.Icc 1 N, b (p * m) * w (p * m) := by
  simp only [omegaP, Complex.ofReal_sum, apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_one,
    Complex.ofReal_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_filter]
  exact sum_filter_dvd_eq_sum_mul (hPs p hp).pos (fun n => b n * w n)
    (fun n hn => by rw [hw n hn, mul_zero])

theorem w_mul_eq_zero {N : ℕ} {w : ℕ → ℂ} (hw : ∀ n, n ∉ Finset.Icc 1 N → w n = 0) {p : ℕ}
    (hp : 0 < p) {m : ℕ} (hm : m ∉ Finset.Icc 1 N) : w (p * m) = 0 := by
  apply hw
  rw [Finset.mem_Icc] at hm ⊢
  intro h
  apply hm
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp at h
  · exact ⟨h0, le_trans (Nat.le_mul_of_pos_left m hp) h.2⟩

theorem norm_sum_mult_error_le {p : ℕ} (hp : p.Prime) {N : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    {b : ℕ → ℂ} (hb : CoprimeMultiplicative b) (hbC : ∀ n, ‖b n‖ ≤ C) {w : ℕ → ℂ}
    (hw : ∀ n, n ∉ Finset.Icc 1 N → w n = 0) :
    ‖∑ m ∈ Finset.Icc 1 N, (b (p * m) - b p * b m) * w (p * m)‖ ≤
      (C + C ^ 2) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n), ‖w n‖ := by
  rw [← Finset.sum_filter_of_ne (p := fun m => p ∣ m) (fun m hm hne => ?_)]
  · calc _ ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m),
            ‖(b (p * m) - b p * b m) * w (p * m)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m), (C + C ^ 2) * ‖w (p * m)‖ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖b (p * m) - b p * b m‖ ≤ ‖b (p * m)‖ + ‖b p * b m‖ := norm_sub_le _ _
            _ ≤ C + C ^ 2 := by
                rw [norm_mul, sq]
                exact add_le_add (hbC _) (mul_le_mul (hbC _) (hbC _) (norm_nonneg _) hC0)
      _ = (C + C ^ 2) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n), ‖w n‖ := by
          rw [← Finset.mul_sum]
          congr 1
          rw [sum_filter_dvd_eq_sum_mul hp.pos (fun m => ‖w (p * m)‖)
              (fun m hm => by rw [w_mul_eq_zero hw hp.pos hm, norm_zero]),
            sum_filter_dvd_eq_sum_mul (pow_pos hp.pos 2) (fun n => ‖w n‖)
              (fun n hn => by rw [hw n hn, norm_zero])]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, ← sq]
  · by_contra hpm
    apply hne
    have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
    rw [hb p m hp.pos hm1 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm), sub_self, zero_mul]

/-- The off-diagonal correlation `X_{pq} = ∑_{m ≤ N} w(pm) conj(w(qm))`. -/
noncomputable def pairCorr (N : ℕ) (w : ℕ → ℂ) (p q : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, w (p * m) * conj (w (q * m))

theorem norm_pairCorr_symm (N : ℕ) (w : ℕ → ℂ) (p q : ℕ) :
    ‖pairCorr N w p q‖ = ‖pairCorr N w q p‖ := by
  rw [← Complex.norm_conj (pairCorr N w p q)]
  congr 1
  simp only [pairCorr, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem norm_pairCorr_self (N : ℕ) (w : ℕ → ℂ) (p : ℕ) :
    ‖pairCorr N w p p‖ = ∑ m ∈ Finset.Icc 1 N, ‖w (p * m)‖ ^ 2 := by
  have : pairCorr N w p p = ((∑ m ∈ Finset.Icc 1 N, ‖w (p * m)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pairCorr, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun m _ => sq_nonneg _)]

theorem sum_norm_sq_le (Ps : Finset ℕ) (N : ℕ) {C : ℝ} (hC0 : 0 ≤ C) (b w : ℕ → ℂ)
    (hbC : ∀ n, ‖b n‖ ≤ C) :
    ∑ m ∈ Finset.Icc 1 N, ‖∑ p ∈ Ps, b p * w (p * m)‖ ^ 2 ≤
      C ^ 2 * (∑ p ∈ Ps, ∑ m ∈ Finset.Icc 1 N, ‖w (p * m)‖ ^ 2 +
        2 * ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q), ‖pairCorr N w p q‖) := by
  have hy : ∀ m, ((‖∑ p ∈ Ps, b p * w (p * m)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Ps, ∑ q ∈ Ps, b p * conj (b q) * (w (p * m) * conj (w (q * m))) := by
    intro m
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul]
    ring
  have hre : ∑ m ∈ Finset.Icc 1 N, ‖∑ p ∈ Ps, b p * w (p * m)‖ ^ 2 =
      (∑ p ∈ Ps, ∑ q ∈ Ps, b p * conj (b q) * pairCorr N w p q).re := by
    have h1 : ((∑ m ∈ Finset.Icc 1 N, ‖∑ p ∈ Ps, b p * w (p * m)‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Ps, ∑ q ∈ Ps, b p * conj (b q) * pairCorr N w p q := by
      rw [Complex.ofReal_sum]
      simp_rw [hy, pairCorr, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    rw [← h1, Complex.ofReal_re]
  rw [hre]
  calc _ ≤ ‖∑ p ∈ Ps, ∑ q ∈ Ps, b p * conj (b q) * pairCorr N w p q‖ := Complex.re_le_norm _
    _ ≤ ∑ p ∈ Ps, ∑ q ∈ Ps, ‖b p * conj (b q) * pairCorr N w p q‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ p ∈ Ps, ∑ q ∈ Ps, C ^ 2 * ‖pairCorr N w p q‖ := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hbC p) (hbC q) (norm_nonneg _) hC0)
          (norm_nonneg _)
    _ = C ^ 2 * (∑ p ∈ Ps, ∑ m ∈ Finset.Icc 1 N, ‖w (p * m)‖ ^ 2 +
        2 * ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q), ‖pairCorr N w p q‖) := by
        simp_rw [← Finset.mul_sum]
        rw [sum_sum_symm Ps (fun p q => ‖pairCorr N w p q‖) (norm_pairCorr_symm N w)]
        simp_rw [norm_pairCorr_self]

/-! ### The finite inequality -/

/-- `A_N = (N⁻¹ ∑_{n ≤ N} |w(n)|²)^{1/2}`. -/
noncomputable def ptA (N : ℕ) (w : ℕ → ℂ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖w n‖ ^ 2)

/-- `R_N = ∑_{p ∈ 𝓟} N⁻¹ ∑_{n ≤ N, p² ∣ n} |w(n)|`. -/
noncomputable def ptR (Ps : Finset ℕ) (N : ℕ) (w : ℕ → ℂ) : ℝ :=
  ∑ p ∈ Ps, (N : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n), ‖w n‖

/-- `D_N = ∑_{p ∈ 𝓟} N⁻¹ ∑_{m ≤ N/p} |w(pm)|²`. -/
noncomputable def ptD (Ps : Finset ℕ) (N : ℕ) (w : ℕ → ℂ) : ℝ :=
  ∑ p ∈ Ps, (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (N / p), ‖w (p * m)‖ ^ 2

/-- `E_N = ∑_{p < q ∈ 𝓟} |N⁻¹ ∑_{m ≤ N/max(p,q)} w(pm) conj(w(qm))|`. -/
noncomputable def ptE (Ps : Finset ℕ) (N : ℕ) (w : ℕ → ℂ) : ℝ :=
  ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q),
    ‖(N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 (N / max p q), w (p * m) * conj (w (q * m))‖

theorem inv_mul_sqrt_mul_sqrt {N a c : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    N⁻¹ * (Real.sqrt a * Real.sqrt c) = Real.sqrt (N⁻¹ * a) * Real.sqrt (N⁻¹ * c) := by
  have hN' : 0 ≤ N⁻¹ := inv_nonneg.mpr hN
  rw [Real.sqrt_mul hN', Real.sqrt_mul hN']
  have := Real.mul_self_sqrt hN'
  calc N⁻¹ * (Real.sqrt a * Real.sqrt c)
      = (Real.sqrt N⁻¹ * Real.sqrt N⁻¹) * (Real.sqrt a * Real.sqrt c) := by rw [this]
    _ = _ := by ring

/-- Paper, `a:prime-transfer` (Finite-prime transfer with an `L²` input). For a finite
set `𝓟` of primes, `V = ∑_{p∈𝓟} 1/p`, `J = |𝓟|`, `N ≥ 1`, a multiplicative `b` with
`|b| ≤ C`, `C ≥ 1`, and `w` vanishing outside `[1,N]`:
`V |N⁻¹ ∑_{n≤N} b(n) w(n)| ≤ C A_N √(V + (J²+2JV)/N) + (C+C²) R_N + C² √(D_N + 2E_N)`. -/
theorem prime_transfer (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) {N : ℕ} (hN : 1 ≤ N) {C : ℝ}
    (hC : 1 ≤ C) {b : ℕ → ℂ} (hb : CoprimeMultiplicative b) (hbC : ∀ n, ‖b n‖ ≤ C)
    {w : ℕ → ℂ} (hw : ∀ n, n ∉ Finset.Icc 1 N → w n = 0) :
    primeV Ps * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b n * w n‖ ≤
      C * ptA N w * Real.sqrt (primeV Ps + ((Ps.card : ℝ) ^ 2 + 2 * Ps.card * primeV Ps) / N) +
      (C + C ^ 2) * ptR Ps N w + C ^ 2 * Real.sqrt (ptD Ps N w + 2 * ptE Ps N w) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set V := primeV Ps with hV
  have hV0 : 0 ≤ V := primeV_nonneg Ps
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set J : ℝ := (Ps.card : ℝ) with hJ
  -- the decomposition `V S = T₁ + T_main + T_err`
  set T1 := ∑ n ∈ Finset.Icc 1 N, ((V - omegaP Ps n : ℝ) : ℂ) * (b n * w n) with hT1
  set Tm := ∑ p ∈ Ps, ∑ m ∈ Finset.Icc 1 N, b p * b m * w (p * m) with hTm
  set Te := ∑ p ∈ Ps, ∑ m ∈ Finset.Icc 1 N, (b (p * m) - b p * b m) * w (p * m) with hTe
  have hdec : (V : ℂ) * ∑ n ∈ Finset.Icc 1 N, b n * w n = T1 + (Tm + Te) := by
    have h1 : (V : ℂ) * ∑ n ∈ Finset.Icc 1 N, b n * w n = T1 +
        ∑ n ∈ Finset.Icc 1 N, ((omegaP Ps n : ℝ) : ℂ) * (b n * w n) := by
      rw [hT1, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      ring
    rw [h1, sum_omega_mul_eq Ps hPs N b w hw, hTm, hTe, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hlhs : V * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b n * w n‖ =
      (N : ℝ)⁻¹ * ‖T1 + (Tm + Te)‖ := by
    rw [← hdec, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hV0, norm_inv, Complex.norm_natCast]
    ring
  rw [hlhs]
  -- variance term
  have hX0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (omegaP Ps n - V) ^ 2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  have hW0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖w n‖ ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hA : (N : ℝ)⁻¹ * ‖T1‖ ≤ C * ptA N w * Real.sqrt (V + (J ^ 2 + 2 * J * V) / N) := by
    have h1 := norm_sum_variance_le Ps N hC0 b w hbC
    have h2 : (N : ℝ)⁻¹ * ‖T1‖ ≤ C * ((N : ℝ)⁻¹ * (Real.sqrt (∑ n ∈ Finset.Icc 1 N,
        (omegaP Ps n - V) ^ 2) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖w n‖ ^ 2))) := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
      linarith
    rw [inv_mul_sqrt_mul_sqrt hNpos.le hX0 hW0] at h2
    refine h2.trans ?_
    rw [ptA, mul_assoc, mul_comm (Real.sqrt _) (Real.sqrt _)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _)) hC0
    have hvar := sum_omegaP_sub_sq_le Ps hPs N
    rw [← hV, ← hJ] at hvar
    have : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (omegaP Ps n - V) ^ 2 ≤
        (N : ℝ)⁻¹ * (N * V + 2 * J * V) := mul_le_mul_of_nonneg_left hvar (by positivity)
    refine this.trans ?_
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, add_div]
    have : (0 : ℝ) ≤ J ^ 2 / N := by positivity
    rw [inv_mul_eq_div]
    linarith
  -- error term
  have hE : (N : ℝ)⁻¹ * ‖Te‖ ≤ (C + C ^ 2) * ptR Ps N w := by
    have h1 : ‖Te‖ ≤ ∑ p ∈ Ps, (C + C ^ 2) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n), ‖w n‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
        norm_sum_mult_error_le (hPs p hp) hC0 hb hbC hw)
    calc (N : ℝ)⁻¹ * ‖Te‖ ≤ (N : ℝ)⁻¹ * ∑ p ∈ Ps, (C + C ^ 2) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n), ‖w n‖ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C + C ^ 2) * ptR Ps N w := by
          rw [ptR, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
  -- main term
  have hM : (N : ℝ)⁻¹ * ‖Tm‖ ≤ C ^ 2 * Real.sqrt (ptD Ps N w + 2 * ptE Ps N w) := by
    set Y := ∑ p ∈ Ps, ∑ m ∈ Finset.Icc 1 N, ‖w (p * m)‖ ^ 2 +
        2 * ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q), ‖pairCorr N w p q‖ with hY
    have hY0 : 0 ≤ Y := by
      refine add_nonneg (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun m _ => sq_nonneg _)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
          norm_nonneg _))
    have hTm' : Tm = ∑ m ∈ Finset.Icc 1 N, b m * ∑ p ∈ Ps, b p * w (p * m) := by
      rw [hTm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have h1 : ‖Tm‖ ≤ C * (Real.sqrt N * Real.sqrt (C ^ 2 * Y)) := by
      rw [hTm']
      calc _ ≤ ∑ m ∈ Finset.Icc 1 N, ‖b m * ∑ p ∈ Ps, b p * w (p * m)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Icc 1 N, C * (1 * ‖∑ p ∈ Ps, b p * w (p * m)‖) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [norm_mul, one_mul]
            exact mul_le_mul_of_nonneg_right (hbC m) (norm_nonneg _)
        _ = C * ∑ m ∈ Finset.Icc 1 N, 1 * ‖∑ p ∈ Ps, b p * w (p * m)‖ := by
            rw [Finset.mul_sum]
        _ ≤ C * (Real.sqrt (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) ^ 2) *
              Real.sqrt (∑ m ∈ Finset.Icc 1 N, ‖∑ p ∈ Ps, b p * w (p * m)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hC0
        _ ≤ C * (Real.sqrt N * Real.sqrt (C ^ 2 * Y)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC0
            have hN1 : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) ^ 2 = N := by simp
            rw [hN1]
            exact mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (sum_norm_sq_le Ps N hC0 b w hbC)) (Real.sqrt_nonneg _)
    have h2 : (N : ℝ)⁻¹ * ‖Tm‖ ≤ C * ((N : ℝ)⁻¹ * (Real.sqrt N * Real.sqrt (C ^ 2 * Y))) := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
      linarith
    rw [inv_mul_sqrt_mul_sqrt hNpos.le hNpos.le (by positivity), inv_mul_cancel₀ hNpos.ne',
      Real.sqrt_one, one_mul, mul_left_comm, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0]
      at h2
    refine h2.trans (le_of_eq ?_)
    rw [← mul_assoc, ← sq]
    congr 2
    -- `N⁻¹ Y = D_N + 2 E_N`
    have hD' : (N : ℝ)⁻¹ * ∑ p ∈ Ps, ∑ m ∈ Finset.Icc 1 N, ‖w (p * m)‖ ^ 2 = ptD Ps N w := by
      rw [ptD, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp0 := (hPs p hp).pos
      rw [sum_Icc_div_eq hp0 (fun m => ‖w (p * m)‖ ^ 2) (fun m hm => by
        rw [hw (p * m) (by rw [Finset.mem_Icc]; omega), norm_zero]; ring)]
    have hE' : (N : ℝ)⁻¹ * ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q), ‖pairCorr N w p q‖ =
        ptE Ps N w := by
      rw [ptE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp0 := (hPs p hp).pos
      rw [sum_Icc_div_eq (lt_max_of_lt_left hp0)
        (fun m => w (p * m) * conj (w (q * m))) (fun m hm => ?_), norm_mul, norm_inv,
        Complex.norm_natCast, pairCorr]
      rcases le_total q p with hqp | hqp
      · rw [max_eq_left hqp] at hm
        rw [hw (p * m) (by rw [Finset.mem_Icc]; omega), zero_mul]
      · rw [max_eq_right hqp] at hm
        rw [hw (q * m) (by rw [Finset.mem_Icc]; omega), map_zero, mul_zero]
    rw [hY, mul_add, hD', mul_left_comm, hE']
  calc (N : ℝ)⁻¹ * ‖T1 + (Tm + Te)‖ ≤ (N : ℝ)⁻¹ * ‖T1‖ + ((N : ℝ)⁻¹ * ‖Tm‖ +
        (N : ℝ)⁻¹ * ‖Te‖) := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add le_rfl (norm_add_le _ _))) (by positivity)
    _ ≤ _ := by linarith

end GelfondSarnak.Morphic
