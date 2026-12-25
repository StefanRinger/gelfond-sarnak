import GelfondSarnak.LocalLaws.Statements

/-!
# Multinacci polynomials: the root, the Pisot property and irreducibility

Paper: Corollary `c:multinacci`, structural part (first paragraph and proof). For `k ≥ 2` the
polynomial `f_k(x) = x^k − x^{k−1} − ⋯ − x − 1`

* has a unique root `β > 1`, and `1 < β < 2` (intermediate value theorem; `f_k(x)/x^k` is
  increasing on `x > 0`);
* every other complex root has modulus `< 1`: if `|z| ≥ 1` then `|z|^k ≤ ∑_{i<k} |z|^i` gives
  `|z| ≤ β`, and `z^k(2 − z) = 1` gives `(|z| − 1) f_k(|z|) ≥ 0`; for `|z| > 1` this forces
  `|z| = β` and equality in the triangle inequality, so `z = β`; for `|z| = 1` it forces `z = 1`,
  which is not a root;
* `f_k` is the minimal polynomial of `β` and is irreducible: a monic cofactor `q` of `minpoly β`
  in `f_k` has nonzero integer constant term, and if `q ≠ 1` its roots are roots of `f_k`
  different from `β` (`β` is a simple root, `β f_k'(β) = ∑_{i<k} (k − i)β^i > 0`), so
  `|q(0)| < 1`;
* `N_β = |f_k(0)| = 1` and `D = |f_k(1)| = k − 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Polynomial Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration

theorem mnPoly_degree_sum_lt (k : ℕ) : (∑ i ∈ range k, (X : ℤ[X]) ^ i).degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [coeff_X_pow]
  have := mem_range.1 hi
  split_ifs <;> omega

theorem mnPoly_monic (k : ℕ) : (mnPoly k).Monic := monic_X_pow_sub (mnPoly_degree_sum_lt k)

theorem mnPoly_degree (k : ℕ) : (mnPoly k).degree = k := by
  unfold mnPoly
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact mnPoly_degree_sum_lt k

theorem mnPoly_natDegree (k : ℕ) : (mnPoly k).natDegree = k :=
  natDegree_eq_of_degree_eq_some (mnPoly_degree k)

theorem mnPoly_coeff (k j : ℕ) :
    (mnPoly k).coeff j = (if j = k then 1 else 0) - (if j < k then 1 else 0) := by
  unfold mnPoly
  rw [coeff_sub, coeff_X_pow, finsetSum_coeff]
  congr 1
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp

theorem mnPoly_coeff_zero (k : ℕ) (hk : 1 ≤ k) : (mnPoly k).coeff 0 = -1 := by
  rw [mnPoly_coeff]
  simp [show (0 : ℕ) ≠ k by omega, show 0 < k by omega]

theorem mnPoly_eval_one (k : ℕ) : (mnPoly k).eval 1 = 1 - k := by
  simp [mnPoly, eval_finsetSum]

theorem aeval_mnPoly {A : Type*} [CommRing A] (k : ℕ) (x : A) :
    aeval x (mnPoly k) = x ^ k - ∑ i ∈ range k, x ^ i := by
  simp [mnPoly]

/-! ## The real root -/

/-- `f_k(x)/x^k` is increasing on `x > 0`: if `f_k(x) ≥ 0` and `x < y` then `f_k(y) > 0`. -/
theorem mn_strict (k : ℕ) (hk : 1 ≤ k) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hfx : 0 ≤ x ^ k - ∑ i ∈ range k, x ^ i) : 0 < y ^ k - ∑ i ∈ range k, y ^ i := by
  set t := y / x with ht
  have ht1 : 1 < t := (one_lt_div hx).2 hxy
  have hy : y = t * x := by rw [ht, div_mul_cancel₀ y hx.ne']
  have hsum : ∑ i ∈ range k, (t ^ k - t ^ i) * x ^ i =
      t ^ k * ∑ i ∈ range k, x ^ i - ∑ i ∈ range k, (t * x) ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hpos : 0 < ∑ i ∈ range k, (t ^ k - t ^ i) * x ^ i := by
    refine Finset.sum_pos' (fun i hi => ?_) ⟨0, mem_range.2 (by omega), ?_⟩
    · have : t ^ i ≤ t ^ k := pow_le_pow_right₀ ht1.le (mem_range.1 hi).le
      have : 0 ≤ x ^ i := pow_nonneg hx.le i
      nlinarith
    · have : 1 < t ^ k := one_lt_pow₀ ht1 (by omega)
      simp only [pow_zero, mul_one]
      linarith
  have htk : 0 ≤ t ^ k * (x ^ k - ∑ i ∈ range k, x ^ i) :=
    mul_nonneg (pow_nonneg (by linarith) k) hfx
  rw [hy]
  have : (t * x) ^ k = t ^ k * x ^ k := mul_pow t x k
  nlinarith

/-- Two positive roots of `f_k` coincide. -/
theorem mn_root_unique (k : ℕ) (hk : 1 ≤ k) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hfx : x ^ k - ∑ i ∈ range k, x ^ i = 0) (hfy : y ^ k - ∑ i ∈ range k, y ^ i = 0) :
    x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := mn_strict k hk hx h hfx.ge
    linarith
  · exact h
  · have := mn_strict k hk hy h hfy.ge
    linarith

theorem mn_sum_two (k : ℕ) : ∑ i ∈ range k, (2 : ℝ) ^ i = 2 ^ k - 1 := by
  have := geom_sum_mul (2 : ℝ) k
  norm_num at this
  exact this

/-- `f_k` has a root in `(1, 2)`. -/
theorem mn_exists_root (k : ℕ) (hk : 2 ≤ k) :
    ∃ β : ℝ, 1 < β ∧ β < 2 ∧ β ^ k - ∑ i ∈ range k, β ^ i = 0 := by
  have hcont : Continuous fun x : ℝ => x ^ k - ∑ i ∈ range k, x ^ i := by fun_prop
  have h1 : (fun x : ℝ => x ^ k - ∑ i ∈ range k, x ^ i) 1 < 0 := by
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h2 : 0 < (fun x : ℝ => x ^ k - ∑ i ∈ range k, x ^ i) 2 := by
    simp only [mn_sum_two]
    linarith
  obtain ⟨β, ⟨hβ1, hβ2⟩, hβ⟩ :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn ⟨h1, h2⟩
  exact ⟨β, hβ1, hβ2, hβ⟩

section Root

variable {k : ℕ} {β : ℝ}

/-- A root `β > 1` of `f_k` is `< 2`. -/
theorem mn_root_lt_two (hk : 2 ≤ k) (_hβ1 : 1 < β) (hβ : β ^ k - ∑ i ∈ range k, β ^ i = 0) :
    β < 2 := by
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with h | h
  · rw [← h, mn_sum_two] at hβ
    linarith
  · have := mn_strict k (by omega) (by norm_num) h (by rw [mn_sum_two]; linarith)
    linarith

theorem mn_root_le_of_nonpos (hk : 1 ≤ k) (hβ0 : 0 < β) (hβ : β ^ k - ∑ i ∈ range k, β ^ i = 0)
    {r : ℝ} (hr : r ^ k - ∑ i ∈ range k, r ^ i ≤ 0) : r ≤ β := by
  by_contra h
  push Not at h
  have := mn_strict k hk hβ0 h hβ.ge
  linarith

theorem mn_le_root_of_nonneg (hk : 1 ≤ k) (hβ : β ^ k - ∑ i ∈ range k, β ^ i = 0)
    {r : ℝ} (hr0 : 0 < r) (hr : 0 ≤ r ^ k - ∑ i ∈ range k, r ^ i) : β ≤ r := by
  by_contra h
  push Not at h
  have := mn_strict k hk hr0 h hr
  linarith

/-- Every complex root of `f_k` other than `β` lies in the open unit disk. -/
theorem mn_complex_root (hk : 2 ≤ k) (hβ1 : 1 < β) (hβ : β ^ k - ∑ i ∈ range k, β ^ i = 0)
    {z : ℂ} (hz : z ^ k - ∑ i ∈ range k, z ^ i = 0) : z = β ∨ ‖z‖ < 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hzβ, hr1⟩ := hcon
  set r := ‖z‖ with hr
  have hzk : z ^ k = ∑ i ∈ range k, z ^ i := sub_eq_zero.1 hz
  have hA : r ^ k - ∑ i ∈ range k, r ^ i ≤ 0 := by
    have : r ^ k ≤ ∑ i ∈ range k, r ^ i := by
      calc r ^ k = ‖z ^ k‖ := (norm_pow z k).symm
        _ = ‖∑ i ∈ range k, z ^ i‖ := by rw [hzk]
        _ ≤ ∑ i ∈ range k, ‖z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ range k, r ^ i := by simp only [norm_pow, hr]
    linarith
  have hgeom : (∑ i ∈ range k, z ^ i) * (z - 1) = z ^ k - 1 := geom_sum_mul z k
  have hB : z ^ k * (2 - z) = 1 := by
    have : z ^ k * (z - 1) = z ^ k - 1 := by rw [hzk] at hgeom ⊢; rw [← hgeom, ← hzk]
    linear_combination -this
  have hB' : r ^ k * ‖2 - z‖ = 1 := by rw [hr, ← norm_pow, ← norm_mul, hB, norm_one]
  have hnormsq : r ^ 2 = z.re * z.re + z.im * z.im := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply]
  rcases eq_or_lt_of_le hr1 with h1 | h1
  · -- `|z| = 1`: then `|2 − z| = 1` forces `z = 1`, which is not a root
    rw [← h1, one_pow, one_mul] at hB'
    have h2 : ‖2 - z‖ ^ 2 = 1 := by rw [hB', one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat] at h2
    rw [← h1] at hnormsq
    have hre : z.re = 1 := by nlinarith
    have him : z.im = 0 := by nlinarith
    have hz1 : z = 1 := Complex.ext (by simp [hre]) (by simp [him])
    rw [hz1] at hz
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
    have : (k : ℂ) = 1 := by linear_combination -hz
    have : k = 1 := by exact_mod_cast this
    omega
  · -- `|z| > 1`: then `|z| = β` and the triangle inequality is an equality
    have hrk : 2 * r ^ k ≤ r ^ (k + 1) + 1 := by
      have h2z : 2 * z ^ k = z ^ (k + 1) + 1 := by rw [pow_succ]; linear_combination hB
      calc 2 * r ^ k = ‖2 * z ^ k‖ := by
            rw [norm_mul, norm_pow, Complex.norm_two]
        _ = ‖z ^ (k + 1) + 1‖ := by rw [h2z]
        _ ≤ ‖z ^ (k + 1)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = r ^ (k + 1) + 1 := by rw [norm_pow, norm_one]
    have hgr : (∑ i ∈ range k, r ^ i) * (r - 1) = r ^ k - 1 := geom_sum_mul r k
    have hfr : 0 ≤ r ^ k - ∑ i ∈ range k, r ^ i := by
      have hid : (r - 1) * (r ^ k - ∑ i ∈ range k, r ^ i) = r ^ (k + 1) - 2 * r ^ k + 1 := by
        rw [pow_succ]; linear_combination (-1 : ℝ) * hgr
      have hprod : 0 ≤ (r - 1) * (r ^ k - ∑ i ∈ range k, r ^ i) := by rw [hid]; linarith
      by_contra hneg
      push Not at hneg
      have : (r - 1) * (r ^ k - ∑ i ∈ range k, r ^ i) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hneg
      linarith
    have hfr0 : r ^ k - ∑ i ∈ range k, r ^ i = 0 := le_antisymm hA hfr
    have hrβ : r = β := mn_root_unique k (by omega) (by linarith) (by linarith) hfr0 hβ
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hzk hfr0
    have hle1 : ‖∑ i ∈ range k', z ^ (i + 1 + 1)‖ ≤ ∑ i ∈ range k', r ^ (i + 1 + 1) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [norm_pow, hr]
    have hle : r ^ (k' + 2) ≤ ‖∑ i ∈ range k', z ^ (i + 1 + 1)‖ + ‖z + 1‖ := by
      calc r ^ (k' + 2) = ‖z ^ (k' + 2)‖ := (norm_pow z _).symm
        _ = ‖∑ i ∈ range k', z ^ (i + 1 + 1) + (z + 1)‖ := by
            rw [hzk]; congr 1; simp only [zero_add, pow_one, pow_zero]; ring
        _ ≤ _ := norm_add_le _ _
    have hz1 : r + 1 ≤ ‖z + 1‖ := by
      simp only [zero_add, pow_one, pow_zero] at hfr0
      linarith
    have hsq : (r + 1) ^ 2 ≤ ‖z + 1‖ ^ 2 := pow_le_pow_left₀ (by positivity) hz1 2
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero] at hsq
    have hr0 : 0 ≤ r := norm_nonneg z
    have hre : r ≤ z.re := by nlinarith
    have him : z.im = 0 := by nlinarith
    have hre' : z.re = r := by nlinarith
    exact hzβ (Complex.ext (by simp [hre', hrβ]) (by simp [him]))

end Root

/-! ## Minimal polynomial and irreducibility -/

section Minpoly

variable {k : ℕ} {β : ℝ}

theorem mn_isIntegral (hβ : aeval β (mnPoly k) = 0) : IsIntegral ℤ β :=
  ⟨mnPoly k, mnPoly_monic k, by rwa [← aeval_def]⟩

theorem mn_mul_pow_pred (x : ℝ) (n : ℕ) : x * ((n : ℝ) * x ^ (n - 1)) = n * x ^ n := by
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

/-- `β` is a simple root: `β f_k'(β) = ∑_{i<k} (k − i)β^i > 0`. -/
theorem mn_deriv_ne (hk : 2 ≤ k) (hβ1 : 1 < β) (hβ : aeval β (mnPoly k) = 0) :
    aeval β (derivative (mnPoly k)) ≠ 0 := by
  rw [aeval_mnPoly] at hβ
  have hval : β * aeval β (derivative (mnPoly k)) =
      ∑ i ∈ range k, ((k : ℝ) - i) * β ^ i := by
    have hd : aeval β (derivative (mnPoly k)) = (k : ℝ) * β ^ (k - 1) -
        ∑ i ∈ range k, (i : ℝ) * β ^ (i - 1) := by
      simp [mnPoly, derivative_X_pow, map_sum]
    rw [hd, mul_sub, Finset.mul_sum, mn_mul_pow_pred]
    simp only [mn_mul_pow_pred]
    have hβk : β ^ k = ∑ i ∈ range k, β ^ i := sub_eq_zero.1 hβ
    rw [hβk, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  intro h0
  rw [h0, mul_zero] at hval
  have hpos : 0 < ∑ i ∈ range k, ((k : ℝ) - i) * β ^ i := by
    refine Finset.sum_pos (fun i hi => ?_) ⟨0, mem_range.2 (by omega)⟩
    have : (i : ℝ) < k := by exact_mod_cast mem_range.1 hi
    exact mul_pos (by linarith) (pow_pos (by linarith) i)
  linarith

theorem mn_multiset_prod_lt (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ < 1) (hne : s ≠ 0) :
    ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := hs a (Multiset.mem_cons_self a s)
    by_cases hs0 : s = 0
    · subst hs0
      simpa using ha
    · have := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)) hs0
      calc ‖a‖ * ‖s.prod‖ < 1 * 1 := mul_lt_mul'' ha this (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1

/-- Paper: c:multinacci (proof). `f_k` is the minimal polynomial of its root `β > 1`. -/
theorem mn_minpoly (hk : 2 ≤ k) (hβ1 : 1 < β) (hβ : aeval β (mnPoly k) = 0) :
    minpoly ℤ β = mnPoly k := by
  have hint := mn_isIntegral hβ
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint hβ
  have hpm : (minpoly ℤ β).Monic := minpoly.monic hint
  have hqm : q.Monic := by
    have := mnPoly_monic k
    rw [hq] at this
    exact hpm.of_mul_monic_left this
  by_cases hq1 : q = 1
  · rw [hq, hq1, mul_one]
  exfalso
  have hqdeg : 0 < q.natDegree := by
    by_contra h
    exact hq1 (hqm.natDegree_eq_zero.1 (by omega))
  have hqβ : aeval β q ≠ 0 := by
    intro h0
    apply mn_deriv_ne hk hβ1 hβ
    rw [hq, derivative_mul, map_add, map_mul, map_mul, h0, minpoly.aeval]
    ring
  have hβ' : β ^ k - ∑ i ∈ range k, β ^ i = 0 := by rwa [aeval_mnPoly] at hβ
  set qC := q.map (Int.castRingHom ℂ) with hqC
  have hqCm : qC.Monic := hqm.map _
  have hsplit : qC.Splits := IsAlgClosed.splits qC
  have hroot : ∀ z ∈ qC.roots, ‖z‖ < 1 := by
    intro z hz
    rw [mem_roots hqCm.ne_zero, IsRoot, hqC, eval_map, ← algebraMap_int_eq, ← aeval_def] at hz
    have hfz : z ^ k - ∑ i ∈ range k, z ^ i = 0 := by
      rw [← aeval_mnPoly, hq, map_mul, hz, mul_zero]
    rcases mn_complex_root hk hβ1 hβ' hfz with h | h
    · exfalso
      apply hqβ
      rw [h] at hz
      have h2 := Polynomial.aeval_algebraMap_apply (R := ℤ) ℂ β q
      rw [Complex.coe_algebraMap] at h2
      rw [hz] at h2
      exact_mod_cast h2.symm
    · exact h
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) hq
    simp only [mul_coeff_zero, h0, mul_zero, mnPoly_coeff_zero k (by omega)] at this
    exact absurd this (by norm_num)
  have hge : (1 : ℝ) ≤ ‖qC.coeff 0‖ := by
    rw [hqC, coeff_map, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hq0
  have hne : qC.roots ≠ 0 := by
    intro h0
    have := hsplit.natDegree_eq_card_roots
    rw [h0, Multiset.card_zero, hqC, hqm.natDegree_map] at this
    omega
  have hlt : ‖qC.coeff 0‖ < 1 := by
    rw [hsplit.coeff_zero_eq_prod_roots_of_monic hqCm, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    exact mn_multiset_prod_lt _ hroot hne
  linarith

/-- Paper: c:multinacci. `f_k` is irreducible. -/
theorem mn_irreducible (hk : 2 ≤ k) (hβ1 : 1 < β) (hβ : aeval β (mnPoly k) = 0) :
    Irreducible (mnPoly k) := by
  rw [← mn_minpoly hk hβ1 hβ]
  exact minpoly.irreducible (mn_isIntegral hβ)

/-- Paper: c:multinacci. The root `β > 1` of `f_k` is a Pisot number. -/
theorem mn_isPisot (hk : 2 ≤ k) (hβ1 : 1 < β) (hβ : aeval β (mnPoly k) = 0) : IsPisot β := by
  refine ⟨mn_isIntegral hβ, hβ1, fun z hz hzβ => ?_⟩
  rw [mn_minpoly hk hβ1 hβ, aeval_mnPoly] at hz
  rcases mn_complex_root hk hβ1 (by rwa [aeval_mnPoly] at hβ) hz with h | h
  · exact absurd h hzβ
  · exact h

/-- `N_β = |f_k(0)| = 1`. -/
theorem mn_cfprmNβ (hk : 2 ≤ k) (hβ1 : 1 < β) (hβ : aeval β (mnPoly k) = 0) :
    cfprmNβ β = 1 := by
  unfold cfprmNβ
  rw [mn_minpoly hk hβ1 hβ, mnPoly_coeff_zero k (by omega)]
  rfl

/-- `D = |f_k(1)| = k − 1`. -/
theorem mn_resonanceD (hk : 2 ≤ k) (hβ1 : 1 < β) (hβ : aeval β (mnPoly k) = 0) :
    PisotNumeration.resonanceD β = k - 1 := by
  unfold PisotNumeration.resonanceD
  rw [mn_minpoly hk hβ1 hβ, mnPoly_eval_one]
  have : (1 : ℤ) - k = -((k - 1 : ℕ) : ℤ) := by omega
  rw [this, Int.natAbs_neg, Int.natAbs_natCast]

theorem mn_not_int (hβ1 : 1 < β) (hβ2 : β < 2) : ∀ n : ℤ, (n : ℝ) ≠ β := by
  intro n hn
  have h1 : (1 : ℝ) < n := hn ▸ hβ1
  have h2 : (n : ℝ) < 2 := hn ▸ hβ2
  have h1' : 1 < n := by exact_mod_cast h1
  have h2' : n < 2 := by exact_mod_cast h2
  omega

end Minpoly

end GelfondSarnak.LocalLaws
