import GelfondSarnak.AutomaticOrbits.NormalTests
import GelfondSarnak.Supplements.Statements

/-!
# Dyadic summation and digit blocks as arcs

Elementary tools for the proof of `b:automatic-normality`:

* `normal_dyadic_count`: a power-saving count on every dyadic block `[2^i, 2^{i+1})` gives a
  power-saving count on `[1, N]`.
* `normal_block_arc_contains`: the digits at positions `[L−B, L)` of `⌊F⌋` determine the
  `q`-adic arc of length `q^{−B}` containing `F/q^L mod 1` ("by counting its `q`-adic cylinder
  arcs").
* `normal_pow_floor_logb_le`, `normal_le_pow_floor_logb`: `q^{⌊c log_q X⌋} ≍ X^c`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open scoped BigOperators

/-! ### Dyadic summation -/

/-- A power-saving count on every dyadic block above a fixed index gives a power-saving count on
every initial segment `[1, N]`. -/
theorem normal_dyadic_count (P : ℕ → Prop) (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) (hη1 : η < 1)
    (i₀ : ℕ)
    (hblock : ∀ i : ℕ, i₀ ≤ i →
      ((((Finset.Ico (2 ^ i) (2 ^ (i + 1))).filter P).card : ℝ)) ≤ C * ((2 : ℝ) ^ i) ^ (1 - η)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N : ℕ, 1 ≤ N →
      ((((Finset.Icc 1 N).filter P).card : ℝ)) ≤ C' * (N : ℝ) ^ (1 - η) := by
  set r : ℝ := (2 : ℝ) ^ (1 - η) with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  refine ⟨(2 : ℝ) ^ i₀ + C * (r / (r - 1)), by
    have : 0 < r - 1 := by linarith
    positivity, ?_⟩
  intro N hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set K := Nat.log 2 N
  have hcover : (Finset.Icc 1 N).filter P ⊆ Finset.range (2 ^ i₀) ∪
      (Finset.range (K + 1)).biUnion (fun i =>
        if i₀ ≤ i then (Finset.Ico (2 ^ i) (2 ^ (i + 1))).filter P else ∅) := by
    intro n hn
    obtain ⟨hnI, hPn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    by_cases hsmall : n < 2 ^ i₀
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsmall)
    · apply Finset.mem_union_right
      set i := Nat.log 2 n
      have hlo : 2 ^ i ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hhi : n < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hi0 : i₀ ≤ i := by
        by_contra h
        push Not at h
        have : 2 ^ (i + 1) ≤ 2 ^ i₀ := Nat.pow_le_pow_right (by norm_num) h
        omega
      have hiK : i < K + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hnN)
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hiK, ?_⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hi0 h)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hPn⟩
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcard2 : ((((Finset.Icc 1 N).filter P).card : ℝ)) ≤ (2 : ℝ) ^ i₀ +
      ∑ i ∈ Finset.range (K + 1), C * r ^ i := by
    have h1 : ((((Finset.Icc 1 N).filter P).card : ℝ)) ≤ ((2 ^ i₀ : ℕ) : ℝ) +
        (((Finset.range (K + 1)).biUnion (fun i =>
          if i₀ ≤ i then (Finset.Ico (2 ^ i) (2 ^ (i + 1))).filter P else ∅)).card : ℝ) := by
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard
    refine h1.trans ?_
    push_cast
    apply add_le_add le_rfl
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    push_cast
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · refine (hblock i hi).trans (le_of_eq ?_)
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm (i : ℝ)]
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hgeom : ∑ i ∈ Finset.range (K + 1), r ^ i ≤ (r / (r - 1)) * (N : ℝ) ^ (1 - η) := by
    have hden : 0 < r - 1 := by linarith
    have hlogPow : r ^ K ≤ (N : ℝ) ^ (1 - η) := by
      have hnat : ((2 ^ K : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      calc r ^ K = ((2 : ℝ) ^ K) ^ (1 - η) := by
            rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (N : ℝ) ^ (1 - η) :=
            Real.rpow_le_rpow (by positivity) (by simpa using hnat) (by linarith)
    rw [geom_sum_eq hr1.ne']
    calc (r ^ (K + 1) - 1) / (r - 1) ≤ r ^ (K + 1) / (r - 1) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
      _ = (r / (r - 1)) * r ^ K := by rw [pow_succ]; ring
      _ ≤ (r / (r - 1)) * (N : ℝ) ^ (1 - η) :=
          mul_le_mul_of_nonneg_left hlogPow (div_nonneg (by linarith) hden.le)
  have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - η) := Real.one_le_rpow hNR (by linarith)
  calc _ ≤ (2 : ℝ) ^ i₀ + ∑ i ∈ Finset.range (K + 1), C * r ^ i := hcard2
    _ = (2 : ℝ) ^ i₀ + C * ∑ i ∈ Finset.range (K + 1), r ^ i := by rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ i₀ * (N : ℝ) ^ (1 - η) + C * ((r / (r - 1)) * (N : ℝ) ^ (1 - η)) := by
        apply add_le_add
        · exact le_mul_of_one_le_right (by positivity) hNpow
        · exact mul_le_mul_of_nonneg_left hgeom hC
    _ = _ := by ring

/-! ### Powers of the base and logarithms -/

/-- `q^{⌊c log_q X⌋} ≤ X^c`. -/
theorem normal_pow_floor_logb_le {q : ℕ} (hq : 2 ≤ q) {X c : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ c) :
    (q : ℝ) ^ ⌊c * Real.logb q X⌋₊ ≤ X ^ c := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlog : 0 ≤ Real.logb q X := Real.logb_nonneg hq1 hX
  rw [← Real.rpow_natCast]
  calc (q : ℝ) ^ (⌊c * Real.logb q X⌋₊ : ℝ) ≤ (q : ℝ) ^ (c * Real.logb q X) :=
        Real.rpow_le_rpow_of_exponent_le hq1.le (Nat.floor_le (by positivity))
    _ = ((q : ℝ) ^ Real.logb q X) ^ c := by
        rw [← Real.rpow_mul (by positivity), mul_comm]
    _ = X ^ c := by rw [Real.rpow_logb (by positivity) hq1.ne' (by linarith)]

/-- `X^c ≤ q · q^{⌊c log_q X⌋}`. -/
theorem normal_le_pow_floor_logb {q : ℕ} (hq : 2 ≤ q) {X c : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ c) :
    X ^ c ≤ (q : ℝ) * (q : ℝ) ^ ⌊c * Real.logb q X⌋₊ := by
  have _hc := hc
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlog : 0 ≤ Real.logb q X := Real.logb_nonneg hq1 hX
  have hlt := Nat.lt_floor_add_one (c * Real.logb q X)
  calc X ^ c = ((q : ℝ) ^ Real.logb q X) ^ c := by
        rw [Real.rpow_logb (by positivity) hq1.ne' (by linarith)]
    _ = (q : ℝ) ^ (c * Real.logb q X) := by rw [← Real.rpow_mul (by positivity), mul_comm]
    _ ≤ (q : ℝ) ^ ((⌊c * Real.logb q X⌋₊ : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le hq1.le hlt.le
    _ = (q : ℝ) * (q : ℝ) ^ ⌊c * Real.logb q X⌋₊ := by
        rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_natCast]; ring

/-! ### Digit blocks and arcs -/

/-- The half-open `q`-adic arc `[k/q^B, (k+1)/q^B)`. -/
def normalDigitArc (q B k : ℕ) (hq : 1 ≤ q) : CircleArc where
  start := (k : ℝ) / (q : ℝ) ^ B
  length := ((q : ℝ) ^ B)⁻¹
  length_nonneg := by positivity
  length_le_one := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq))

/-- Paper: proof of `b:automatic-normality` ("by counting its `q`-adic cylinder arcs"). The
digit block of `⌊F⌋` at positions `[L−B, L)` is the index of the `q`-adic arc of length `q^{−B}`
containing `F/q^L mod 1`. -/
theorem normal_block_arc_contains {q : ℕ} (hq : 2 ≤ q) (F : ℝ) (hF : 0 ≤ F) (L B : ℕ)
    (hBL : B ≤ L) :
    (normalDigitArc q B ((⌊F⌋.toNat / q ^ (L - B)) % q ^ B) (by omega)).contains
      (F / (q : ℝ) ^ L) := by
  have hqpos : 0 < q := by omega
  set y := ⌊F⌋.toNat with hy
  have hyF : (y : ℝ) ≤ F ∧ F < (y : ℝ) + 1 := by
    have h0 : 0 ≤ ⌊F⌋ := Int.floor_nonneg.mpr hF
    have hyz : ((y : ℕ) : ℤ) = ⌊F⌋ := Int.toNat_of_nonneg h0
    have hyR : (y : ℝ) = ((⌊F⌋ : ℤ) : ℝ) := by rw [← hyz]; push_cast; rfl
    rw [hyR]
    exact ⟨Int.floor_le F, Int.lt_floor_add_one F⟩
  set θ := F - y
  have hθ0 : 0 ≤ θ := by simp only [θ]; linarith [hyF.1]
  have hθ1 : θ < 1 := by simp only [θ]; linarith [hyF.2]
  set D := q ^ (L - B)
  set k := (y / D) % q ^ B
  set a := y / q ^ L
  set b' := y % D
  have hDpos : 0 < D := pow_pos hqpos _
  have hLsplit : q ^ L = D * q ^ B := by
    simp only [D]; rw [← pow_add, Nat.sub_add_cancel hBL]
  -- y = q^L a + D k + b'
  have hydec : y = q ^ L * a + D * k + b' := by
    have h1 := Nat.mod_add_div y D
    have h2 := Nat.mod_add_div (y / D) (q ^ B)
    have h3 : y / D / q ^ B = a := by
      simp only [a]; rw [Nat.div_div_eq_div_mul, hLsplit]
    rw [h3] at h2
    simp only [b', k]
    rw [hLsplit]
    nlinarith
  have hb' : b' < D := Nat.mod_lt _ hDpos
  have hQL : (0 : ℝ) < (q : ℝ) ^ L := by positivity
  have hQB : (0 : ℝ) < (q : ℝ) ^ B := by positivity
  have hDR : ((D : ℕ) : ℝ) * (q : ℝ) ^ B = (q : ℝ) ^ L := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hLsplit
    push_cast at this ⊢
    linarith
  unfold CircleArc.contains normalDigitArc
  simp only
  set δ := ((b' : ℝ) + θ) / (q : ℝ) ^ L
  have hfract : Int.fract (F / (q : ℝ) ^ L - (k : ℝ) / (q : ℝ) ^ B) = δ := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, ?_, ⟨(a : ℤ), ?_⟩⟩
    · rw [div_lt_one hQL]
      have : (b' : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hb'
      have hD1 : (D : ℝ) ≤ (q : ℝ) ^ L := by
        rw [← hDR]; exact le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega)))
      linarith
    · have hFy : F = (y : ℝ) + θ := by simp only [θ]; ring
      have hyR : (y : ℝ) = (q : ℝ) ^ L * a + (D : ℝ) * k + b' := by
        have := congrArg (fun n : ℕ => (n : ℝ)) hydec
        push_cast at this ⊢
        linarith
      rw [hFy, hyR]
      simp only [δ]
      field_simp
      rw [← hDR]
      push_cast
      ring
  rw [hfract]
  simp only [δ]
  rw [div_lt_iff₀ hQL, ← hDR]
  have : (b' : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hb'
  calc (b' : ℝ) + θ < (D : ℝ) := by linarith
    _ = ((q : ℝ) ^ B)⁻¹ * ((D : ℝ) * (q : ℝ) ^ B) := by field_simp

end GelfondSarnak.AutomaticOrbits
