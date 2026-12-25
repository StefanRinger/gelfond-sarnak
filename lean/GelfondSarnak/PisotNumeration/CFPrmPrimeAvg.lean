import GelfondSarnak.PisotNumeration.CFPrmStatement
import GelfondSarnak.Arithmetic.PrimeBounds
import GelfondSarnak.GRH.MangoldtProgressions

/-!
# From von Mangoldt sums to normalized prime averages

Paper, proof of Theorem `c:finite-state-primes`: "Higher prime powers cost
`O(√X log²(2X))`. Partial summation with `1/log t` and the modulus-one prime number theorem give
the normalized prime estimate, with possibly smaller exponent."

* `cfprm_pnt`: the modulus-one prime number theorem with a power saving,
  `|ψ(N) − N| ≤ C₀ N^{1−1/20000}`, from Dirichlet GRH (Lemma `a:grh-progression`,
  `GRH.progressionEstimate_of_GRH`, with modulus one).
* `cfprm_primeAvg_of`: if `|∑_{n ≤ N} Λ(n) g(n) − N C| ≤ K N^{1−η}` for all `N ≥ 2` (`|g| ≤ 1`,
  `|C| ≤ 1`), then `|π(X)⁻¹ ∑_{p ≤ X} g(p) − C| ≤ K' X^{−η'}`, with `η', K'` depending only on
  `η, K` (discrete partial summation with the weights `1/log max(n, 2)`, removal of higher prime
  powers and the Chebyshev lower bound for `π`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Arithmetic

/-- Paper: a:grh-progression with modulus one (the prime number theorem with a power
saving), from Dirichlet GRH. -/
theorem cfprm_pnt (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ N : ℕ, 2 ≤ N →
      ‖mangoldtSum (fun _ => 1) N - (N : ℂ)‖ ≤ C₀ * (N : ℝ) ^ (1 - GRH.progressionExponent) := by
  obtain ⟨C₀, hC₀, h⟩ := GRH.progressionEstimate_of_GRH hGRH
  refine ⟨C₀, hC₀, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hmod : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ GRH.progressionExponent := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by unfold GRH.progressionExponent; norm_num)
  have := h (N : ℝ) hN2 1 le_rfl hmod 0 1 N le_rfl le_rfl .vonMangoldt (Or.inr rfl)
  have hsum : GRH.progressionSum .vonMangoldt 1 N 1 0 = mangoldtSum (fun _ => 1) N := by
    unfold GRH.progressionSum mangoldtSum
    rw [Finset.filter_true_of_mem fun n _ => Subsingleton.elim _ _]
    simp [Targets.ArithmeticWeight.value]
  have hmain : GRH.progressionMainTerm .vonMangoldt 1 N 1 0 = (N : ℂ) := by
    unfold GRH.progressionMainTerm
    split_ifs with hc
    · simp
    · exact absurd ⟨rfl, isUnit_of_subsingleton _⟩ hc
  rwa [hsum, hmain] at this

/-- The Chebyshev lower bound `π(N) ≥ (log 2/3) N/log N`, from `N = 2`. -/
theorem cfprm_primeCount_lower (N : ℕ) (hN : 2 ≤ N) :
    (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) ≤
      ((((Finset.Icc 1 N).filter Nat.Prime).card : ℕ) : ℝ) := by
  rcases Nat.lt_or_ge N 3 with h | h
  · have hN2 : N = 2 := by omega
    subst hN2
    have hc : ((Finset.Icc 1 2).filter Nat.Prime).card = 1 := by decide
    rw [hc]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast
    rw [div_le_iff₀ hl]; nlinarith
  · exact primeCount_lower N h

/-- The weights `1/log max(n, 2)` of the partial summation. -/
def cfprmW (n : ℕ) : ℝ := (Real.log (max (n : ℝ) 2))⁻¹

theorem cfprmW_antitone : Antitone cfprmW := by
  intro m n hmn
  unfold cfprmW
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hm : Real.log 2 ≤ Real.log (max (m : ℝ) 2) := Real.log_le_log (by norm_num) (le_max_right _ _)
  apply inv_anti₀ (by linarith)
  apply Real.log_le_log (by positivity)
  exact max_le_max (by exact_mod_cast hmn) le_rfl

theorem cfprmW_nonneg (n : ℕ) : 0 ≤ cfprmW n := by
  unfold cfprmW
  exact inv_nonneg.2 (Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _)))

theorem cfprmW_le (n : ℕ) : cfprmW n ≤ (Real.log 2)⁻¹ := by
  have := cfprmW_antitone (Nat.zero_le n)
  simpa [cfprmW] using this

/-- The prime log sum as a range sum of the coefficients `a(n) = 1_{n prime} log n · g(n)`. -/
theorem cfprm_primeLog_range (g : ℕ → ℂ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (if Nat.Prime j then (Real.log j : ℂ) * g j else 0) =
      primeLogSum g k := by
  unfold primeLogSum
  rw [Finset.sum_filter, Finset.range_eq_Ico]
  have : Finset.Ico 0 (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [this, Finset.sum_insert (by simp)]
  simp [Nat.not_prime_zero]

/-- Partial summation: `|∑_{p ≤ N} G(p)| ≤ (2/log 2) B` when `|∑_{p ≤ k} log p · G(p)| ≤ B`
for all `k ≤ N`. -/
theorem cfprm_abel (G : ℕ → ℂ) (N : ℕ) {B : ℝ}
    (hB : ∀ k ≤ N, ‖primeLogSum G k‖ ≤ B) :
    ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, G p‖ ≤ 2 * (Real.log 2)⁻¹ * B := by
  set a : ℕ → ℂ := fun j => if Nat.Prime j then (Real.log j : ℂ) * G j else 0 with ha
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (Nat.zero_le _))
  have hsum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, G p =
      ∑ i ∈ Finset.range (N + 1), cfprmW i • a i := by
    rw [Finset.range_eq_Ico]
    have : Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [this, Finset.sum_insert (by simp), Finset.sum_filter]
    simp only [ha, Nat.not_prime_zero, ite_false, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hl : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [cfprmW, max_eq_left hp2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hl, Complex.ofReal_one, one_mul]
    · simp
  rw [hsum, Finset.sum_range_by_parts]
  simp only [Nat.add_sub_cancel, ha, cfprm_primeLog_range G]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖cfprmW N • primeLogSum G N‖ ≤ (Real.log 2)⁻¹ * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cfprmW_nonneg N)]
    exact mul_le_mul (cfprmW_le N) (hB N le_rfl) (norm_nonneg _) (by positivity)
  have h2 : ‖∑ i ∈ Finset.range N, (cfprmW (i + 1) - cfprmW i) • primeLogSum G i‖ ≤
      (Real.log 2)⁻¹ * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range N, ‖(cfprmW (i + 1) - cfprmW i) • primeLogSum G i‖
        ≤ ∑ i ∈ Finset.range N, (cfprmW i - cfprmW (i + 1)) * B := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 (cfprmW_antitone (Nat.le_succ i)))]
          exact mul_le_mul_of_nonneg_left (hB i hi.le)
            (sub_nonneg.2 (cfprmW_antitone (Nat.le_succ i)))
      _ = (cfprmW 0 - cfprmW N) * B := by rw [← Finset.sum_mul, Finset.sum_range_sub']
      _ ≤ (Real.log 2)⁻¹ * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          have := cfprmW_nonneg N
          have := cfprmW_le 0
          linarith
  linarith

/-- `√N log N ≤ 4 N^{3/4}`. -/
theorem cfprm_sqrt_log_le (N : ℕ) :
    Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rcases eq_or_lt_of_le hN with h | h
  · rw [← h]; simp
  have hlog := Real.log_le_rpow_div hN (by norm_num : (0 : ℝ) < 1 / 4)
  have hsq : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hsplit : (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add h]; norm_num
  rw [hsq, hsplit]
  have hs0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hN _
  calc (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log N ≤ (N : ℝ) ^ ((1 : ℝ) / 2) *
        ((N : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4)) := mul_le_mul_of_nonneg_left hlog hs0
    _ = _ := by ring

/-- Paper, proof of c:finite-state-primes: partial summation with `1/log t`, removal of higher
prime powers and the modulus-one prime number theorem turn the von Mangoldt estimate into the
normalized prime estimate, with constants depending only on those of the von Mangoldt
estimate. -/
theorem cfprm_primeAvg_of (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (η K : ℝ) (hη : 0 < η) : ∃ η' K' : ℝ, 0 < η' ∧
    ∀ (g : ℕ → ℂ) (C : ℂ), (∀ n, ‖g n‖ ≤ 1) → ‖C‖ ≤ 1 →
      (∀ N : ℕ, 2 ≤ N → ‖mangoldtSum g N - (N : ℂ) * C‖ ≤ K * (N : ℝ) ^ (1 - η)) →
      ∀ X : ℝ, 2 ≤ X → ‖cfprmPrimeAvg g X - C‖ ≤ K' * X ^ (-η') := by
  obtain ⟨C₀, hC₀, hpnt⟩ := cfprm_pnt hGRH
  set γ := GRH.progressionExponent with hγ
  have hγ0 : 0 < γ := by rw [hγ]; unfold GRH.progressionExponent; norm_num
  set η₃ := min (min η γ) (1 / 4) with hη₃
  have hη₃0 : 0 < η₃ := lt_min (lt_min hη hγ0) (by norm_num)
  have hη₃η : η₃ ≤ η := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη₃γ : η₃ ≤ γ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη₃4 : η₃ ≤ 1 / 4 := min_le_right _ _
  set K₁ := max K 0
  set K₂ := K₁ + C₀ + 16
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K₄ := 2 * (Real.log 2)⁻¹ * K₂ * (3 / Real.log 2) * (2 / η₃) * 2 ^ (η₃ / 2) with hK₄
  refine ⟨η₃ / 2, K₄, by positivity, ?_⟩
  intro g C hg hC hmain X hX
  set G : ℕ → ℂ := fun n => g n - C with hG
  have hGb : ∀ n, ‖G n / 2‖ ≤ 1 := by
    intro n
    rw [norm_div]
    have : ‖G n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hg n])
    simp only [Complex.norm_ofNat]; linarith
  -- the von Mangoldt sum of `G`
  have hlin : ∀ N, mangoldtSum G N = mangoldtSum g N - C * mangoldtSum (fun _ => 1) N := by
    intro N
    simp only [mangoldtSum, hG, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by ring
  have hhalf : ∀ N, mangoldtSum (fun n => G n / 2) N = mangoldtSum G N / 2 ∧
      primeLogSum (fun n => G n / 2) N = primeLogSum G N / 2 := by
    intro N
    simp only [mangoldtSum, primeLogSum, Finset.sum_div]
    exact ⟨Finset.sum_congr rfl fun n _ => by ring, Finset.sum_congr rfl fun n _ => by ring⟩
  have hprimeLog : ∀ k : ℕ, ‖primeLogSum G k‖ ≤ K₂ * (k : ℝ) ^ (1 - η₃) := by
    intro k
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have : (Finset.Icc 1 k).filter Nat.Prime = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨hp1, hp2⟩; have := hp2.two_le; omega
      rw [primeLogSum, this, Finset.sum_empty, norm_zero]
      positivity
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by norm_num) hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hpp := higherPrimePowers_error (fun n => G n / 2) k (by omega) hGb
    rw [(hhalf k).1, (hhalf k).2, ← sub_div, norm_div] at hpp
    simp only [Complex.norm_ofNat] at hpp
    have hpp' : ‖mangoldtSum G k - primeLogSum G k‖ ≤ 4 * (Real.sqrt k * Real.log k) := by
      linarith
    have hM : ‖mangoldtSum G k‖ ≤ K₁ * (k : ℝ) ^ (1 - η) + C₀ * (k : ℝ) ^ (1 - γ) := by
      rw [hlin]
      have e : mangoldtSum g k - C * mangoldtSum (fun _ => 1) k =
          (mangoldtSum g k - (k : ℂ) * C) - C * (mangoldtSum (fun _ => 1) k - (k : ℂ)) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact le_trans (hmain k hk)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk0.le _))
      · rw [norm_mul]
        calc ‖C‖ * ‖mangoldtSum (fun _ => 1) k - (k : ℂ)‖ ≤ 1 * (C₀ * (k : ℝ) ^ (1 - γ)) :=
              mul_le_mul hC (hpnt k hk) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    have hmono : ∀ a : ℝ, η₃ ≤ a → (k : ℝ) ^ (1 - a) ≤ (k : ℝ) ^ (1 - η₃) := fun a ha =>
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    have h34 : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) ^ (1 - η₃) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    have hsl := cfprm_sqrt_log_le k
    have hK₁0 : 0 ≤ K₁ := le_max_right _ _
    calc ‖primeLogSum G k‖ = ‖mangoldtSum G k - (mangoldtSum G k - primeLogSum G k)‖ := by
          ring_nf
      _ ≤ ‖mangoldtSum G k‖ + ‖mangoldtSum G k - primeLogSum G k‖ := norm_sub_le _ _
      _ ≤ K₁ * (k : ℝ) ^ (1 - η) + C₀ * (k : ℝ) ^ (1 - γ) + 16 * (k : ℝ) ^ ((3 : ℝ) / 4) := by
          linarith
      _ ≤ K₁ * (k : ℝ) ^ (1 - η₃) + C₀ * (k : ℝ) ^ (1 - η₃) + 16 * (k : ℝ) ^ (1 - η₃) := by
          gcongr
      _ = K₂ * (k : ℝ) ^ (1 - η₃) := by ring
  -- partial summation
  set N := ⌊X⌋₊ with hNdef
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNX : X / 2 ≤ (N : ℝ) := by have := Nat.lt_floor_add_one X; linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hBk : ∀ k ≤ N, ‖primeLogSum G k‖ ≤ K₂ * (N : ℝ) ^ (1 - η₃) := by
    intro k hk
    refine le_trans (hprimeLog k) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk) (by linarith)
  have habel := cfprm_abel G N hBk
  set π := ((Finset.Icc 1 N).filter Nat.Prime).card with hπ
  have hπlow := cfprm_primeCount_lower N hN2
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hπpos : (0 : ℝ) < π := by
    have : 0 < (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) := by positivity
    linarith
  have hπC : (π : ℂ) ≠ 0 := by exact_mod_cast hπpos.ne'
  have hid : cfprmPrimeAvg g X - C =
      (π : ℂ)⁻¹ * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, G p := by
    unfold cfprmPrimeAvg
    rw [← hNdef, ← hπ]
    simp only [hG, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hπ]
    field_simp
  rw [hid, norm_mul, norm_inv, Complex.norm_natCast]
  -- `π⁻¹ ≤ 3 log N/(log 2 · N)` and `log N ≤ (2/η₃) N^{η₃/2}`
  have hinv : (π : ℝ)⁻¹ ≤ (3 / Real.log 2) * Real.log N / N := by
    rw [inv_le_comm₀ hπpos (by positivity)]
    calc ((3 / Real.log 2) * Real.log N / N)⁻¹ = (Real.log 2 / 3) * (N : ℝ) / Real.log N := by
          field_simp
      _ ≤ π := hπlow
  have hlogle : Real.log (N : ℝ) ≤ (2 / η₃) * (N : ℝ) ^ (η₃ / 2) := by
    have := Real.log_le_rpow_div (Nat.cast_nonneg N) (by positivity : 0 < η₃ / 2)
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (η₃ / 2) / (η₃ / 2) := this
      _ = _ := by field_simp
  have hNpow : (N : ℝ) ^ (1 - η₃) = N * (N : ℝ) ^ (-η₃) := by
    rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
  have hcomb : (N : ℝ) ^ (η₃ / 2) * (N : ℝ) ^ (-η₃) = (N : ℝ) ^ (-(η₃ / 2)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hNX' : (N : ℝ) ^ (-(η₃ / 2)) ≤ 2 ^ (η₃ / 2) * X ^ (-(η₃ / 2)) := by
    have hX0 : 0 < X := by linarith
    calc (N : ℝ) ^ (-(η₃ / 2)) ≤ (X / 2) ^ (-(η₃ / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hNX (by linarith)
      _ = 2 ^ (η₃ / 2) * X ^ (-(η₃ / 2)) := by
          rw [Real.div_rpow hX0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
  have hK₂0 : 0 ≤ K₂ := by have : 0 ≤ K₁ := le_max_right _ _; positivity
  calc (π : ℝ)⁻¹ * ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, G p‖
      ≤ ((3 / Real.log 2) * Real.log N / N) * (2 * (Real.log 2)⁻¹ * (K₂ * (N : ℝ) ^ (1 - η₃))) :=
        mul_le_mul hinv habel (norm_nonneg _) (by positivity)
    _ = 2 * (Real.log 2)⁻¹ * K₂ * (3 / Real.log 2) * Real.log N * (N : ℝ) ^ (-η₃) := by
        rw [hNpow]; field_simp
    _ ≤ 2 * (Real.log 2)⁻¹ * K₂ * (3 / Real.log 2) * ((2 / η₃) * (N : ℝ) ^ (η₃ / 2)) *
          (N : ℝ) ^ (-η₃) := by gcongr
    _ = 2 * (Real.log 2)⁻¹ * K₂ * (3 / Real.log 2) * (2 / η₃) * (N : ℝ) ^ (-(η₃ / 2)) := by
        rw [← hcomb]; ring
    _ ≤ 2 * (Real.log 2)⁻¹ * K₂ * (3 / Real.log 2) * (2 / η₃) *
          (2 ^ (η₃ / 2) * X ^ (-(η₃ / 2))) := by gcongr
    _ = K₄ * X ^ (-(η₃ / 2)) := by rw [hK₄]; ring

end GelfondSarnak.PisotNumeration
