import GelfondSarnak.Supplements.GrowingModuliTools

/-!
# Growing output moduli (Corollary `b:cor-growing-moduli`)

The three parts follow from the modulus-uniform error `b:cons-uniform-moduli`
(`uniformModuliErrorStatement_holds`), as in `appendices/integer-laws.tex`:

* uniform counts: for `gcd(m, q-1) = 1` the saving is `exp(-c log N / m²) ≤ (log N)^{-λ}` in the
  range `m ≤ c_A √(log N / log log N)`, `c_A² λ ≤ c`;
* least starts: the count is positive at one `N ≤ exp(K m² log 2m)` in this range;
* integer-valued polynomials: a solvable system of congruences modulo `d = gcd(m, q-1)` has a
  whole progression of difference `D d` of solutions (`integerValued_periodic`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Filter

namespace GelfondSarnak.Supplements

open Targets

/-- `L^ℓ · L^{-λ} ≤ L^{-A}` once `ℓ - λ ≤ -A` and `L ≥ 1`, with `m^ℓ ≤ L^ℓ`. -/
theorem pow_mul_rpow_neg_le {L m : ℝ} (ℓ : ℕ) (x A : ℝ) (hL : 1 ≤ L) (hm0 : 0 ≤ m) (hmL : m ≤ L)
    (hx : (ℓ : ℝ) + x ≤ -A) : m ^ ℓ * L ^ x ≤ L ^ (-A) := by
  have hL0 : 0 < L := by linarith
  calc m ^ ℓ * L ^ x ≤ L ^ ℓ * L ^ x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0 hmL ℓ) (Real.rpow_nonneg hL0.le _)
    _ = L ^ ((ℓ : ℝ) + x) := by rw [Real.rpow_add hL0, Real.rpow_natCast]
    _ ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL hx

/-- Paper: `b:cor-growing-moduli`, first sentence (uniform counts). -/
theorem growingModuliCountsStatement_holds : GrowingModuliCountsStatement := by
  intro input q hq ℓ hℓ A hA
  obtain ⟨c, C, Cs, hc, hC, hCs, herr⟩ :=
    uniformModuliErrorStatement_holds input q hq ℓ hℓ (fun j => j.val) Fin.val_injective
  obtain ⟨n₀, hn₀⟩ := input.eventually_nonnegative
  set lam : ℝ := A + ℓ + Cs + 2 with hlamdef
  have hlam : 0 < lam := by positivity
  set cA : ℝ := min 1 (Real.sqrt (c / lam)) with hcAdef
  have hcA : 0 < cA := lt_min one_pos (Real.sqrt_pos.mpr (div_pos hc hlam))
  have hcA1 : cA ≤ 1 := min_le_left _ _
  have hcAlam : cA ^ 2 * lam ≤ c := by
    have h1 : cA ≤ Real.sqrt (c / lam) := min_le_right _ _
    have h2 : cA ^ 2 ≤ c / lam := by
      calc cA ^ 2 ≤ (Real.sqrt (c / lam)) ^ 2 := pow_le_pow_left₀ hcA.le h1 2
        _ = c / lam := Real.sq_sqrt (div_pos hc hlam).le
    rw [le_div_iff₀ hlam] at h2
    linarith
  set β : ℝ := Real.log 2 / 3 with hβdef
  have hβ : 0 < β := div_pos (Real.log_pos one_lt_two) three_pos
  have hβ1 : β ≤ 1 := by rw [hβdef]; linarith [log_two_le_one]
  have hn₀1 : (0 : ℝ) < (n₀ : ℝ) + 1 := by positivity
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 1) one_pos).bound (div_pos hβ hn₀1))
  set C' : ℝ := C + 1 + C * 2 ^ Cs / β with hC'
  refine ⟨cA, C', max (max ⌈Y⌉₊ ⌈Real.exp (Real.exp 1)⌉₊) 3, hcA, by positivity, ?_⟩
  intro N hN m hm hcop hmN word
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNY : Y ≤ (N : ℝ) := (Nat.le_ceil Y).trans
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hNee : Real.exp (Real.exp 1) ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hLe : Real.exp 1 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hNpos]; exact hNee
  have hL1 : 1 ≤ L := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hLe
  have hL0 : 0 < L := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨hexp, hmL⟩ := moduli_range_saving c lam cA L m 1 hcA hcA1 hcAlam hlam.le hLe hmR le_rfl
    hmN
  have hgcd : m.gcd (q - 1) = 1 := hcop
  obtain ⟨herr0, herr1⟩ := herr N (by omega) m hm word
  rw [hgcd, Nat.cast_one] at herr0 herr1
  rw [growingWordCount_eq, growingWordCount_eq]
  -- the input counts
  obtain ⟨hI0u, hI0l⟩ := coprime_input_bounds input q m ℓ hcop n₀ hn₀ word N false
    (Finset.Icc 1 N) (fun n => by simp)
  obtain ⟨hI1u, hI1l⟩ := coprime_input_bounds input q m ℓ hcop n₀ hn₀ word N true
    ((Finset.Icc 1 N).filter Nat.Prime) (fun n => by simp)
  have hIcc : ((Finset.Icc 1 N).card : ℝ) = N := by rw [Nat.card_Icc]; simp
  have hprime : (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) = primeCount N := rfl
  rw [hIcc] at hI0u hI0l
  rw [hprime] at hI1u hI1l
  set I0 := (positionInputCount input q m ℓ (fun j => j.val) word N false : ℝ)
  set I1 := (positionInputCount input q m ℓ (fun j => j.val) word N true : ℝ)
  set G0 := (positionDigitCount input q m ℓ (fun j => j.val) word N false : ℝ)
  set G1 := (positionDigitCount input q m ℓ (fun j => j.val) word N true : ℝ)
  set μ : ℝ := (1 / (m : ℝ)) ^ ℓ with hμ
  have hμ0 : 0 < μ := by positivity
  have hμE : μ * (m : ℝ) ^ ℓ = 1 := by rw [hμ, one_div_pow]; field_simp
  have hNμ : (N : ℝ) / (m : ℝ) ^ ℓ = μ * N := by rw [hμ, one_div_pow]; field_simp
  -- the little-o threshold: `(n₀ + 1) L^{A+1} ≤ β N`
  have hYN := hY N hNY
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg (by positivity),
    Real.rpow_one] at hYN
  have hYN' : ((n₀ : ℝ) + 1) * L ^ (A + 1) ≤ β * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn₀1] at hYN
    linarith
  have hLA0 : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLA1 : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have hn₀LA : (n₀ : ℝ) * L ^ A * L ≤ β * N := by
    have : (n₀ : ℝ) * L ^ A * L ≤ ((n₀ : ℝ) + 1) * L ^ (A + 1) := by
      rw [hLA1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hLA0.le) hL0.le
    linarith
  have hLnegA : L ^ (-A) = (L ^ A)⁻¹ := Real.rpow_neg hL0.le A
  have hn₀N : (n₀ : ℝ) ≤ N * L ^ (-A) := by
    rw [hLnegA, ← div_eq_mul_inv, le_div_iff₀ hLA0]
    have h0 : 0 ≤ (n₀ : ℝ) * L ^ A := by positivity
    calc (n₀ : ℝ) * L ^ A = (n₀ : ℝ) * L ^ A * 1 := (mul_one _).symm
      _ ≤ (n₀ : ℝ) * L ^ A * L := mul_le_mul_of_nonneg_left hL1 h0
      _ ≤ β * N := hn₀LA
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right hβ1 hNpos.le
      _ = N := one_mul _
  -- `π(N) ≥ β N / L`
  have hπ : β * N / L ≤ primeCount N := by
    have := Arithmetic.primeCount_lower N hN3
    rw [hβdef]; exact this
  have hn₀π : (n₀ : ℝ) ≤ primeCount N * L ^ (-A) := by
    rw [hLnegA, ← div_eq_mul_inv, le_div_iff₀ hLA0]
    have h1 : (n₀ : ℝ) * L ^ A ≤ β * N / L := by
      rw [le_div_iff₀ hL0]; linarith
    linarith
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * L := by
    rw [Real.log_mul two_ne_zero hNpos.ne']
    linarith [log_two_le_one]
  constructor
  · -- integer starts
    have hfirst : C * N * Real.exp (-c * ((1 / (m : ℝ)) ^ 2 * L)) ≤ C * (μ * N) * L ^ (-A) := by
      have h1 : C * N * Real.exp (-c * ((1 / (m : ℝ)) ^ 2 * L)) ≤ C * N * L ^ (-lam) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      have h2 : (m : ℝ) ^ ℓ * L ^ (-lam) ≤ L ^ (-A) :=
        pow_mul_rpow_neg_le ℓ (-lam) A hL1 hm0.le hmL (by rw [hlamdef]; linarith)
      have h3 : L ^ (-lam) ≤ μ * L ^ (-A) := by
        calc L ^ (-lam) = μ * ((m : ℝ) ^ ℓ * L ^ (-lam)) := by rw [← mul_assoc, hμE, one_mul]
          _ ≤ μ * L ^ (-A) := mul_le_mul_of_nonneg_left h2 hμ0.le
      calc C * N * Real.exp (-c * ((1 / (m : ℝ)) ^ 2 * L)) ≤ C * N * L ^ (-lam) := h1
        _ ≤ C * N * (μ * L ^ (-A)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = C * (μ * N) * L ^ (-A) := by ring
    have hsecond : |μ * I0 - μ * N| ≤ μ * N * L ^ (-A) := by
      rw [← mul_sub, abs_mul, abs_of_pos hμ0, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hμ0.le
      rw [abs_le]; constructor <;> linarith
    rw [hNμ]
    calc |G0 - μ * N| ≤ |G0 - μ * I0| + |μ * I0 - μ * N| := abs_sub_le _ _ _
      _ ≤ C * (μ * N) * L ^ (-A) + μ * N * L ^ (-A) := add_le_add (herr0.trans hfirst) hsecond
      _ ≤ C' * (μ * N) * L ^ (-A) := by
          have : 0 ≤ μ * N * L ^ (-A) := by positivity
          have hextra : 0 ≤ C * 2 ^ Cs / β * (μ * N * L ^ (-A)) := by positivity
          rw [hC']; linarith
  · -- prime starts
    have hNle : (N : ℝ) ≤ primeCount N * L / β := by
      rw [le_div_iff₀ hβ]
      rw [div_le_iff₀ hL0] at hπ
      linarith
    have hfirst : C * N * Real.log (2 * (N : ℝ)) ^ Cs *
        Real.exp (-c * ((1 / (m : ℝ)) ^ 2 * L)) ≤
        C * 2 ^ Cs / β * (μ * primeCount N) * L ^ (-A) := by
      have hlogpow : Real.log (2 * (N : ℝ)) ^ Cs ≤ 2 ^ Cs * L ^ Cs := by
        rw [← Real.mul_rpow (by norm_num) hL0.le]
        have hN1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          linarith
        exact Real.rpow_le_rpow (Real.log_nonneg hN1) hlog2N hCs
      have h2 : (m : ℝ) ^ ℓ * L ^ (1 + Cs - lam) ≤ L ^ (-A) :=
        pow_mul_rpow_neg_le ℓ (1 + Cs - lam) A hL1 hm0.le hmL (by rw [hlamdef]; linarith)
      have hcomb : L * L ^ Cs * L ^ (-lam) = L ^ (1 + Cs - lam) := by
        rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
      have h3 : L * L ^ Cs * L ^ (-lam) ≤ μ * L ^ (-A) := by
        rw [hcomb]
        calc L ^ (1 + Cs - lam) = μ * ((m : ℝ) ^ ℓ * L ^ (1 + Cs - lam)) := by
              rw [← mul_assoc, hμE, one_mul]
          _ ≤ μ * L ^ (-A) := mul_le_mul_of_nonneg_left h2 hμ0.le
      have hπ0 : (0 : ℝ) ≤ primeCount N := Nat.cast_nonneg _
      have hLs : 0 ≤ L ^ Cs := Real.rpow_nonneg hL0.le _
      have hLl : 0 ≤ L ^ (-lam) := Real.rpow_nonneg hL0.le _
      calc C * N * Real.log (2 * (N : ℝ)) ^ Cs * Real.exp (-c * ((1 / (m : ℝ)) ^ 2 * L))
          ≤ C * N * (2 ^ Cs * L ^ Cs) * L ^ (-lam) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hlogpow (by positivity)) hexp
              (Real.exp_pos _).le (by positivity)
        _ ≤ C * (primeCount N * L / β) * (2 ^ Cs * L ^ Cs) * L ^ (-lam) := by
            apply mul_le_mul_of_nonneg_right _ hLl
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hNle hC.le
        _ = C * 2 ^ Cs / β * primeCount N * (L * L ^ Cs * L ^ (-lam)) := by
            field_simp
        _ ≤ C * 2 ^ Cs / β * primeCount N * (μ * L ^ (-A)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = C * 2 ^ Cs / β * (μ * primeCount N) * L ^ (-A) := by ring
    have hsecond : |μ * I1 - μ * primeCount N| ≤ μ * primeCount N * L ^ (-A) := by
      rw [← mul_sub, abs_mul, abs_of_pos hμ0, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hμ0.le
      rw [abs_le]; constructor <;> linarith
    have hπμ : (primeCount N : ℝ) / (m : ℝ) ^ ℓ = μ * primeCount N := by
      rw [hμ, one_div_pow]; field_simp
    rw [hπμ]
    calc |G1 - μ * primeCount N| ≤ |G1 - μ * I1| + |μ * I1 - μ * primeCount N| :=
          abs_sub_le _ _ _
      _ ≤ C * 2 ^ Cs / β * (μ * primeCount N) * L ^ (-A) + μ * primeCount N * L ^ (-A) :=
          add_le_add (herr1.trans hfirst) hsecond
      _ ≤ C' * (μ * primeCount N) * L ^ (-A) := by
          have hextra : 0 ≤ C * (μ * primeCount N * L ^ (-A)) := by positivity
          rw [hC']; linarith

/-- Paper: `b:cor-growing-moduli`, second sentence (least integer and prime starts). -/
theorem growingModuliLeastStartStatement_holds : GrowingModuliLeastStartStatement := by
  intro input q hq ℓ hℓ
  obtain ⟨cA, C, N₀, hcA, hC, hcount⟩ :=
    growingModuliCountsStatement_holds input q hq ℓ hℓ 1 one_pos
  obtain ⟨K, hK, hscale⟩ := exists_start_scale cA (max (2 * C + 2) ((N₀ : ℝ) + 3)) hcA
  refine ⟨K, hK, ?_⟩
  intro m hm hcop word
  obtain ⟨N, hNle, hML, hmN⟩ := hscale m hm
  have hLC : 2 * C + 2 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hML
  have hLN₀ : (N₀ : ℝ) + 3 ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hML
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hLN₀
      linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    · exact_mod_cast h
  have hlogle := Real.log_le_sub_one_of_pos hNpos
  have hNN₀ : N₀ ≤ N := by
    have : (N₀ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    exact_mod_cast this
  obtain ⟨h0, h1⟩ := hcount N hNN₀ m hm hcop hmN word
  set L := Real.log (N : ℝ)
  have hL0 : 0 < L := by linarith
  have hsmall : C * L ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith
  have hm0 : (0 : ℝ) < (m : ℝ) ^ ℓ := by positivity
  -- positivity of both counts
  have hpos : ∀ (X G : ℝ), 0 < X → |G - X / (m : ℝ) ^ ℓ| ≤
      C * (X / (m : ℝ) ^ ℓ) * L ^ (-1 : ℝ) → 0 < G := by
    intro X G hX hG
    have hXm : 0 < X / (m : ℝ) ^ ℓ := div_pos hX hm0
    have h' : C * (X / (m : ℝ) ^ ℓ) * L ^ (-1 : ℝ) ≤ X / (m : ℝ) ^ ℓ / 2 := by
      have := mul_le_mul_of_nonneg_left hsmall hXm.le
      linarith
    rw [abs_le] at hG
    linarith [hG.1]
  have hπpos : (0 : ℝ) < primeCount N := by
    have : 0 < primeCount N := by
      unfold primeCount
      apply Finset.card_pos.mpr
      exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, hN2⟩, Nat.prime_two⟩⟩
    exact_mod_cast this
  have hG0 := hpos N _ hNpos h0
  have hG1 := hpos _ _ hπpos h1
  obtain ⟨n, hnN, -, hn⟩ := exists_start_of_count_pos input q m ℓ word N false hG0
  obtain ⟨p, hpN, hp, hps⟩ := exists_start_of_count_pos input q m ℓ word N true hG1
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hpN' : (p : ℝ) ≤ N := by exact_mod_cast hpN
  exact ⟨⟨n, hn, hnN'.trans hNle⟩, ⟨p, hp rfl, hps, hpN'.trans hNle⟩⟩

/-- Paper: `b:cor-growing-moduli`, last sentence (integer-valued polynomials, all moduli). -/
theorem growingModuliIntegerValuedStatement_holds : GrowingModuliIntegerValuedStatement := by
  intro P hdeg hlead hint q hq ℓ hℓ
  set input : AdmissibleInput := .polynomial P hdeg hlead with hinput
  obtain ⟨c, C, Cs, hc, hC, hCs, herr⟩ :=
    uniformModuliErrorStatement_holds input q hq ℓ hℓ (fun j => j.val) Fin.val_injective
  obtain ⟨n₀, hn₀⟩ := input.eventually_nonnegative
  obtain ⟨D, hD, -, hper⟩ := integerValued_periodic P hint
  set lam : ℝ := ℓ + 2 with hlamdef
  have hlam : 0 < lam := by positivity
  set cA : ℝ := min 1 (Real.sqrt (c / lam)) with hcAdef
  have hcA : 0 < cA := lt_min one_pos (Real.sqrt_pos.mpr (div_pos hc hlam))
  have hcA1 : cA ≤ 1 := min_le_left _ _
  have hcAlam : cA ^ 2 * lam ≤ c := by
    have h1 : cA ≤ Real.sqrt (c / lam) := min_le_right _ _
    have h2 : cA ^ 2 ≤ c / lam := by
      calc cA ^ 2 ≤ (Real.sqrt (c / lam)) ^ 2 := pow_le_pow_left₀ hcA.le h1 2
        _ = c / lam := Real.sq_sqrt (div_pos hc hlam).le
    rw [le_div_iff₀ hlam] at h2
    linarith
  set K₀ : ℝ := (n₀ : ℝ) + 2 with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (4 * D * K₀) by positivity))
  obtain ⟨K, hK, hscale⟩ := exists_start_scale cA
    (max (max (Real.exp 1) (2 * C * D + 1)) (max Y 2)) hcA
  refine ⟨K, hK, ?_⟩
  intro m hm word hsol
  obtain ⟨N, hNle, hML, hmN⟩ := hscale m hm
  set L := Real.log (N : ℝ) with hLdef
  have hLe : Real.exp 1 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hML
  have hLCD : 2 * C * D + 1 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hML
  have hLY : Y ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hML
  have hL2 : 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hML
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [hLdef, h, Nat.cast_zero, Real.log_zero] at hL2; linarith
    · exact_mod_cast h
  have hlogle : L ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hNpos
  have hNY : Y ≤ (N : ℝ) := by linarith
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  -- `K₀ ≤ N / (4 D L)`
  have hYN := hY N hNY
  rw [Real.norm_of_nonneg hL0.le, id, Real.norm_of_nonneg hNpos.le] at hYN
  have hK₀N : K₀ * (4 * D * L) ≤ N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hYN
    linarith
  set d := m.gcd (q - 1) with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdm : d ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have hdmR : (d : ℝ) ≤ m := by exact_mod_cast hdm
  obtain ⟨hexp, hmL⟩ := moduli_range_saving c lam cA L m d hcA hcA1 hcAlam hlam.le hLe hmR hdR
    hmN
  obtain ⟨herr0, -⟩ := herr N hN2 m hm word
  have hinput_lower := integerValued_input_lower P hdeg hlead q m ℓ n₀ hn₀ D hD (by omega) hper
    word hsol N
  set I0 := (positionInputCount input q m ℓ (fun j => j.val) word N false : ℝ)
  set G0 := (positionDigitCount input q m ℓ (fun j => j.val) word N false : ℝ)
  have hI0 : 0 ≤ I0 := Nat.cast_nonneg _
  -- lower bound for the input count
  have hTle : ((D * d : ℕ) : ℝ) ≤ D * L := by
    push_cast
    exact mul_le_mul_of_nonneg_left (hdmR.trans hmL) hDR.le
  have hTpos : (0 : ℝ) < ((D * d : ℕ) : ℝ) := by push_cast; positivity
  have hI0low : 3 * N / (4 * D * L) ≤ I0 := by
    have h1 : (N : ℝ) / (D * L) ≤ (N : ℝ) / ((D * d : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hNpos.le hTpos hTle
    have h2 : K₀ ≤ (N : ℝ) / (4 * D * L) := by
      rw [le_div_iff₀ (by positivity)]; exact hK₀N
    have h3 : (N : ℝ) / (D * L) = 4 * ((N : ℝ) / (4 * D * L)) := by field_simp
    have h4 : 3 * (N : ℝ) / (4 * D * L) = 3 * ((N : ℝ) / (4 * D * L)) := by ring
    linarith
  -- the error term
  have hLlam : L ^ (-lam) = 1 / (L ^ ℓ * L ^ 2) := by
    rw [hlamdef, Real.rpow_neg hL0.le, Real.rpow_add hL0, Real.rpow_natCast,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hLℓ : 0 < L ^ ℓ := by positivity
  have hμ : 1 / L ^ ℓ ≤ ((d : ℝ) / m) ^ ℓ := by
    rw [div_pow, one_div]
    rw [inv_le_comm₀ hLℓ (by positivity), inv_div]
    calc (m : ℝ) ^ ℓ / (d : ℝ) ^ ℓ ≤ (m : ℝ) ^ ℓ := div_le_self (by positivity) (one_le_pow₀ hdR)
      _ ≤ L ^ ℓ := pow_le_pow_left₀ hm0.le hmL ℓ
  have hmain : 1 / L ^ ℓ * (3 * N / (4 * D * L)) ≤ ((d : ℝ) / m) ^ ℓ * I0 :=
    mul_le_mul hμ hI0low (by positivity) (by positivity)
  have herror : C * N * Real.exp (-c * (((d : ℝ) / m) ^ 2 * L)) ≤ C * N * (1 / (L ^ ℓ * L ^ 2)) := by
    rw [← hLlam]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hcompare : C * N * (1 / (L ^ ℓ * L ^ 2)) < 1 / L ^ ℓ * (3 * N / (4 * D * L)) := by
    have hrw1 : C * N * (1 / (L ^ ℓ * L ^ 2)) = (N / L ^ ℓ) * (C / L ^ 2) := by
      field_simp
    have hrw2 : 1 / L ^ ℓ * (3 * N / (4 * D * L)) = (N / L ^ ℓ) * (3 / (4 * D * L)) := by
      field_simp
    rw [hrw1, hrw2]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hCD : 4 * C * D < 3 * L := by linarith
    calc C * (4 * D * L) = (4 * C * D) * L := by ring
      _ < (3 * L) * L := mul_lt_mul_of_pos_right hCD hL0
      _ = 3 * L ^ 2 := by ring
  have hG0 : 0 < G0 := by
    rw [abs_le] at herr0
    have := herr0.1
    linarith
  have hG0' : (0 : ℝ) < growingWordCount input q m ℓ word N false := by
    rw [growingWordCount_eq]; exact hG0
  obtain ⟨n, hnN, -, hn⟩ := exists_start_of_count_pos input q m ℓ word N false hG0'
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  exact ⟨n, hn, hnN'.trans hNle⟩

/-- Paper: `b:cor-growing-moduli`, all three parts. -/
theorem growingModuliStatement_holds : GrowingModuliStatement :=
  ⟨growingModuliCountsStatement_holds, growingModuliLeastStartStatement_holds,
    growingModuliIntegerValuedStatement_holds⟩

end GelfondSarnak.Supplements
