import GelfondSarnak.LocalLaws.BergmanDigits

/-!
# Completion of `cllt:bg`, the cost difference

Paper, `pisot-laws.tex`, proof "Completion of Theorem `cllt:bg`", first sentence: "The actual
total cost differs from `Z + 2mμ_*` by `O_P(w)` uniformly. This uses only zero padding above a
common even top `L + O_P(1)` and that all omitted edge costs are at most two, with one terminal
digit."

* `bgCentSet`: the indices `i, −i, i − 1, −(i − 1)` of the central pairs;
* `bg_cent_sum`: the digit sum over `bgCentSet` is the sum of the central pair costs;
* `bg_cost_diff`: if the leading place is at most `L + B`, the full digit sum exceeds the
  central pair costs by at most `4w + 2B + 8` (all digits are `0` or `1`; the digits vanish
  above the leading place and below minus the depth, which is at most the leading place plus
  four, `bg_depth_le`);
* `bg_central_count`: `|L − 2m| ≤ 2w + 2` for the number `m` of central pairs;
* `bg_score_close`: for an integer-valued `P` the score differs from `Z + 2μ_*m` by at most
  `4w + C_P` on every sample point.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Real

/-! ## Digits of zero -/

theorem bg_digit_zero (i : ℤ) : bgDigit 0 i = 0 := by
  unfold bgDigit cqDig cqRem
  have h0 : ∀ k : ℕ, (betaMap goldenRatio)^[k] 0 = 0 := fun k =>
    Function.iterate_fixed (cq_betaMap_zero goldenRatio) k
  split_ifs
  · simp
  · simp [h0]

theorem bg_pairCost_zero (i : ℕ) : bgPairCostAt 0 i = 0 := by
  simp [bgPairCostAt, bg_digit_zero]

/-! ## The central index set -/

/-- The indices `i, −i, i − 1, −(i − 1)` of the central pairs. -/
def bgCentSet (L : ℝ) : Finset ℤ :=
  (bgCentralPairs L).biUnion fun i => {(i : ℤ), -(i : ℤ), (i : ℤ) - 1, -((i : ℤ) - 1)}

theorem bg_central_mem {L : ℝ} {i : ℕ} (hi : i ∈ bgCentralPairs L) :
    i ≤ ⌊L⌋₊ ∧ Even i ∧ bgW L + 1 ≤ i ∧ (i : ℝ) ≤ L - bgW L := by
  unfold bgCentralPairs at hi
  rw [Finset.mem_filter, Finset.mem_range] at hi
  exact ⟨by omega, hi.2⟩

theorem bg_central_two {L : ℝ} {i : ℕ} (hi : i ∈ bgCentralPairs L) : ∃ k : ℕ, i = 2 * k ∧ 1 ≤ k := by
  obtain ⟨-, ⟨k, hk⟩, h1, -⟩ := bg_central_mem hi
  exact ⟨k, by omega, by omega⟩

theorem bg_cent_sum (v : ℕ) (L : ℝ) :
    ∑ j ∈ bgCentSet L, (bgDigit v j : ℤ) = ∑ i ∈ bgCentralPairs L, (bgPairCostAt v i : ℤ) := by
  unfold bgCentSet
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨k, rfl, hk⟩ := bg_central_two hi
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    unfold bgPairCostAt
    push_cast
    ring
  · intro i hi i' hi' hne
    obtain ⟨k, rfl, hk⟩ := bg_central_two hi
    obtain ⟨k', rfl, hk'⟩ := bg_central_two hi'
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hj'
    push_cast at hj hj'
    omega

/-- Every index `j` with `w + 2 ≤ |j| ≤ ⌊L⌋ − w − 1` is central. -/
theorem bg_mem_cent {L : ℝ} (hL : 0 ≤ L) {j : ℤ} (h1 : (bgW L : ℤ) + 2 ≤ |j|)
    (h2 : |j| + bgW L + 1 ≤ (⌊L⌋₊ : ℤ)) : j ∈ bgCentSet L := by
  have hN : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL
  have hmem : ∀ i : ℕ, Even i → bgW L + 1 ≤ i → i + bgW L ≤ ⌊L⌋₊ → i ∈ bgCentralPairs L := by
    intro i he hi1 hi2
    unfold bgCentralPairs
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, he, hi1, ?_⟩
    have : ((i + bgW L : ℕ) : ℝ) ≤ ⌊L⌋₊ := by exact_mod_cast hi2
    push_cast at this
    linarith
  rw [← Int.natCast_natAbs] at h1 h2
  have hj := Int.natAbs_eq j
  unfold bgCentSet
  rw [Finset.mem_biUnion]
  rcases Nat.even_or_odd j.natAbs with he | ho
  · refine ⟨j.natAbs, hmem _ he (by omega) (by omega), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have he : Even (j.natAbs + 1) := ho.add_one
    refine ⟨j.natAbs + 1, hmem _ he (by omega) (by omega), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_add, Nat.cast_one]
    omega

/-! ## The cost difference -/

/-- Paper, completion of `cllt:bg`: if the leading place is at most `L + B`, the digit sum
differs from the central pair costs by at most `4w + 2B + 8`. -/
theorem bg_cost_diff (v : ℕ) {L : ℝ} (hL : 0 ≤ L) (B : ℕ)
    (hT : (topPlace goldenRatio v : ℝ) ≤ L + B) :
    0 ≤ (bergmanSum v : ℝ) - ∑ i ∈ bgCentralPairs L, (bgPairCostAt v i : ℝ) ∧
      (bergmanSum v : ℝ) - ∑ i ∈ bgCentralPairs L, (bgPairCostAt v i : ℝ) ≤
        4 * bgW L + 2 * B + 8 := by
  classical
  set T := topPlace goldenRatio v with hTdef
  set D := bgDepth v with hDdef
  set N := ⌊L⌋₊ with hNdef
  set w := bgW L with hwdef
  have hD : D ≤ T + 4 := bg_depth_le v
  have hTN : T ≤ N + B := by
    have h1 : L < N + 1 := Nat.lt_floor_add_one L
    have h2 : (T : ℝ) < ((N + B + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.mp h2
    omega
  set I := Finset.Icc (-(D : ℤ)) ((T : ℤ) - 1) with hIdef
  have hsupp : ∀ j : ℤ, bgDigit v j ≠ 0 → j ∈ I := by
    intro j hj
    have := bg_digit_support v hj
    rw [hIdef, Finset.mem_Icc]
    omega
  -- the full digit sum as a sum over `(I \ Cent) ∪ Cent`
  have hsum : bergmanSum v = ∑ j ∈ I \ bgCentSet L, (bgDigit v j : ℤ) +
      ∑ j ∈ bgCentSet L, (bgDigit v j : ℤ) := by
    rw [bg_expansion_sum, ← Finset.sum_union Finset.sdiff_disjoint]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    have hj' : bgDigit v j ≠ 0 := by
      intro h0; apply hj; simp [h0]
    rw [Finset.coe_union, Finset.coe_sdiff]
    by_cases hc : j ∈ bgCentSet L
    · exact Or.inr hc
    · exact Or.inl ⟨hsupp j hj', hc⟩
  -- the non-central indices lie in three intervals
  set I₁ := Finset.Icc (-((w : ℤ) + 1)) ((w : ℤ) + 1)
  set I₂ := Finset.Icc ((N : ℤ) - w) ((T : ℤ) - 1)
  set I₃ := Finset.Icc (-(D : ℤ)) (-((N : ℤ) - w))
  have hsub : I \ bgCentSet L ⊆ I₁ ∪ I₂ ∪ I₃ := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    obtain ⟨hjI, hjc⟩ := hj
    rw [hIdef, Finset.mem_Icc] at hjI
    by_contra hno
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_Icc, not_or, not_and_or, not_le] at hno
    apply hjc
    apply bg_mem_cent hL
    · rw [le_abs']; omega
    · rcases abs_cases j with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  have hcard : ((I \ bgCentSet L).card : ℤ) ≤ 4 * w + 2 * B + 8 := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (I₁ ∪ I₂) I₃
    have h3 := Finset.card_union_le I₁ I₂
    have c1 : (I₁.card : ℤ) = 2 * w + 3 := by
      simp only [I₁, Int.card_Icc]; omega
    have c2 : (I₂.card : ℤ) ≤ B + w := by
      simp only [I₂, Int.card_Icc]; omega
    have c3 : (I₃.card : ℤ) ≤ B + w + 5 := by
      simp only [I₃, Int.card_Icc]; omega
    have : ((I \ bgCentSet L).card : ℤ) ≤ I₁.card + I₂.card + I₃.card := by
      exact_mod_cast h1.trans (h2.trans (by omega))
    omega
  have hrest0 : 0 ≤ ∑ j ∈ I \ bgCentSet L, (bgDigit v j : ℤ) :=
    Finset.sum_nonneg fun j _ => by positivity
  have hrest1 : ∑ j ∈ I \ bgCentSet L, (bgDigit v j : ℤ) ≤ ((I \ bgCentSet L).card : ℤ) := by
    have : ∑ j ∈ I \ bgCentSet L, (bgDigit v j : ℤ) ≤ ∑ _j ∈ I \ bgCentSet L, (1 : ℤ) :=
      Finset.sum_le_sum fun j _ => by exact_mod_cast bg_digit_le_one v j
    simpa using this
  have hcent := bg_cent_sum v L
  have key : (bergmanSum v : ℤ) - ∑ i ∈ bgCentralPairs L, (bgPairCostAt v i : ℤ) =
      ∑ j ∈ I \ bgCentSet L, (bgDigit v j : ℤ) := by
    rw [hsum, hcent]; ring
  have hcast : (bergmanSum v : ℝ) - ∑ i ∈ bgCentralPairs L, (bgPairCostAt v i : ℝ) =
      (((bergmanSum v : ℤ) - ∑ i ∈ bgCentralPairs L, (bgPairCostAt v i : ℤ) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, key]
  constructor
  · exact_mod_cast hrest0
  · have : ∑ j ∈ I \ bgCentSet L, (bgDigit v j : ℤ) ≤ 4 * w + 2 * B + 8 := hrest1.trans hcard
    exact_mod_cast this

/-! ## The number of central pairs -/

theorem bg_central_card_eq {L : ℝ} (hL0 : 0 ≤ L) :
    bgCentralPairs L = (Finset.Icc ((bgW L + 2) / 2) ((⌊L⌋₊ - bgW L) / 2)).image (2 * ·) := by
  ext i
  have hL : ∀ i : ℕ, ((i : ℝ) ≤ L - bgW L ↔ i + bgW L ≤ ⌊L⌋₊) := by
    intro i
    constructor
    · intro h
      have : ((i + bgW L : ℕ) : ℝ) ≤ L := by push_cast; linarith
      exact Nat.le_floor this
    · intro h
      have h1 : ((i + bgW L : ℕ) : ℝ) ≤ ⌊L⌋₊ := by exact_mod_cast h
      have h2 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0
      push_cast at h1
      linarith
  unfold bgCentralPairs
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hL]
  constructor
  · rintro ⟨h1, ⟨k, hk⟩, h2, h3⟩
    exact ⟨k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    exact ⟨by omega, ⟨k, by ring⟩, by omega, by omega⟩

theorem bg_central_card_nat {L : ℝ} (hL0 : 0 ≤ L) :
    2 * (bgCentralPairs L).card ≤ ⌊L⌋₊ + 1 ∧ ⌊L⌋₊ ≤ 2 * (bgCentralPairs L).card + 2 * bgW L + 1 := by
  rw [bg_central_card_eq hL0, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Nat.card_Icc]
  omega

/-- `|L − 2m| ≤ 2w + 2`, and `2m ≤ L + 1`. -/
theorem bg_central_count {L : ℝ} (hL : 0 ≤ L) :
    |L - 2 * (bgCentralPairs L).card| ≤ 2 * bgW L + 2 ∧
      2 * ((bgCentralPairs L).card : ℝ) ≤ L + 1 := by
  obtain ⟨h1, h2⟩ := bg_central_card_nat hL
  have hN : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL
  have hN' : L < ⌊L⌋₊ + 1 := Nat.lt_floor_add_one L
  have r1 : (2 * (bgCentralPairs L).card : ℝ) ≤ ⌊L⌋₊ + 1 := by exact_mod_cast h1
  have r2 : (⌊L⌋₊ : ℝ) ≤ 2 * (bgCentralPairs L).card + 2 * bgW L + 1 := by exact_mod_cast h2
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-! ## The polynomial values -/

/-- `|P(n)| ≤ C_P n^s` (a copy of `ost_poly_bound`, `LocalLaws/OstSmallArcA.lean`). -/
theorem bg_poly_bound {P : Polynomial ℚ} (hP : IntegerValued P) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ n : ℕ, 1 ≤ n → |(intEval P n : ℝ)| ≤ CP * (n : ℝ) ^ P.natDegree := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |(P.coeff i : ℝ)|, by positivity, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ := hP n
  have hI : intEval P n = m := by unfold intEval; rw [hm]; simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hev : ((P.eval (n : ℚ) : ℚ) : ℝ) =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * (n : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
  have hval : (intEval P n : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) := by rw [hI, hm]; simp
  rw [hval, hev, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_right₀ hn1 (by have := Finset.mem_range.mp hi; omega)

theorem bg_top_le {v : ℕ} {K : ℕ} (h : (v : ℝ) < goldenRatio ^ K) : topPlace goldenRatio v ≤ K :=
  Nat.sInf_le h

theorem bgL_nonneg (P : Polynomial ℚ) {X : ℝ} (hX : 1 ≤ X) : 0 ≤ bgL P X := by
  unfold bgL
  exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_goldenRatio hX)

/-- The leading place of `P(n)` for `1 ≤ n ≤ X` is at most `L₀ + B`. -/
theorem bg_poly_top {P : Polynomial ℚ} (hP : IntegerValued P) :
    ∃ B : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      (topPlace goldenRatio (intEval P n).toNat : ℝ) ≤ bgL P X + B := by
  obtain ⟨CP, hCP, hbd⟩ := bg_poly_bound hP
  set b : ℕ := ⌈Real.logb goldenRatio (CP + 1)⌉₊ with hb
  refine ⟨b + 2, fun X hX n hn hnX => ?_⟩
  have hφ := one_lt_goldenRatio
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hX0 : 0 < X := by linarith
  set L := bgL P X
  have hL0 : 0 ≤ L := bgL_nonneg P hX
  set K : ℕ := ⌈L⌉₊ + b + 1
  have hv : ((intEval P n).toNat : ℝ) ≤ CP * X ^ P.natDegree := by
    have h1 : ((intEval P n).toNat : ℝ) ≤ |(intEval P n : ℝ)| := by
      rcases le_or_gt 0 (intEval P n) with h | h
      · rw [show ((intEval P n).toNat : ℝ) = ((intEval P n : ℤ) : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg h]
        exact le_abs_self _
      · rw [Int.toNat_of_nonpos h.le]; simp
    refine h1.trans ((hbd n hn).trans (mul_le_mul_of_nonneg_left ?_ hCP))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnX _
  have hpowL : goldenRatio ^ L = X ^ P.natDegree := by
    show goldenRatio ^ ((P.natDegree : ℝ) * Real.logb goldenRatio X) = _
    rw [mul_comm, Real.rpow_mul hφ0.le, Real.rpow_logb hφ0 hφ.ne' hX0, Real.rpow_natCast]
  have hpowb : CP + 1 ≤ goldenRatio ^ (b : ℝ) := by
    rw [← Real.logb_le_iff_le_rpow hφ (by linarith)]
    exact Nat.le_ceil _
  have hlt : ((intEval P n).toNat : ℝ) < goldenRatio ^ K := by
    have hXs : 0 < X ^ P.natDegree := by positivity
    calc ((intEval P n).toNat : ℝ) ≤ CP * X ^ P.natDegree := hv
      _ < (CP + 1) * X ^ P.natDegree := by nlinarith
      _ ≤ goldenRatio ^ (b : ℝ) * goldenRatio ^ L := by rw [hpowL]; gcongr
      _ = goldenRatio ^ ((b : ℝ) + L) := by rw [Real.rpow_add hφ0]
      _ ≤ goldenRatio ^ (K : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hφ.le
          have := Nat.le_ceil L
          simp only [K]; push_cast; linarith
      _ = goldenRatio ^ K := Real.rpow_natCast _ _
  have h1 := bg_top_le hlt
  have h2 : (topPlace goldenRatio (intEval P n).toNat : ℝ) ≤ K := by exact_mod_cast h1
  have h3 : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL0
  simp only [K] at h2
  push_cast at h2 ⊢
  linarith

/-- Paper, completion of `cllt:bg`: "The actual total cost differs from `Z + 2mμ_*` by
`O_P(w)` uniformly." -/
theorem bg_score_close {P : Polynomial ℚ} (hP : IntegerValued P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X → ∀ (primes : Bool) (n : ℕ), n ∈ bgSample primes X →
      |(bgScore P n : ℝ) - (bgCentralZ P X n + 2 * bgMu * (bgCentralPairs (bgL P X)).card)| ≤
        4 * bgW (bgL P X) + B := by
  obtain ⟨B, hB⟩ := bg_poly_top hP
  refine ⟨2 * B + 8, by positivity, fun X hX primes n hn => ?_⟩
  have hn' : 1 ≤ n ∧ n ≤ ⌊X⌋₊ := by
    unfold bgSample at hn
    split_ifs at hn
    · exact Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1
    · exact Finset.mem_Icc.1 hn
  have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 hn'.2).trans (Nat.floor_le (by linarith))
  have hZ : bgCentralZ P X n + 2 * bgMu * (bgCentralPairs (bgL P X)).card =
      ∑ i ∈ bgCentralPairs (bgL P X), (bgPairCostAt (intEval P n).toNat i : ℝ) := by
    unfold bgCentralZ; ring
  rw [hZ]
  rcases le_or_gt 0 (intEval P n) with h0 | h0
  · have hsc : (bgScore P n : ℝ) = (bergmanSum ((intEval P n).toNat : ℕ) : ℝ) := by
      unfold bgScore; rw [Int.toNat_of_nonneg h0]
    rw [hsc]
    obtain ⟨d1, d2⟩ := bg_cost_diff (intEval P n).toNat (bgL_nonneg P hX) B
      (hB X hX n hn'.1 hnX)
    rw [abs_of_nonneg d1]
    linarith
  · have hsc : bgScore P n = 0 := by
      unfold bgScore bergmanSum cquadS
      split_ifs with h
      · omega
      · rfl
    rw [hsc, Int.toNat_of_nonpos h0.le]
    simp only [bg_pairCost_zero, Int.cast_zero, Nat.cast_zero, Finset.sum_const_zero, sub_zero,
      abs_zero]
    positivity

end GelfondSarnak.LocalLaws
