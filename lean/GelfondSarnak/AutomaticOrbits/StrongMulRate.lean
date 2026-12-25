import GelfondSarnak.AutomaticOrbits.StrongMulCarry
import GelfondSarnak.AutomaticOrbits.StrongMulShift
import GelfondSarnak.GRH.PolynomialHigherMinorArcs
import GelfondSarnak.Unconditional.GRHProved
import GelfondSarnak.PisotNumeration.CFPrmLevel
import GelfondSarnak.PisotNumeration.CFOrbConst

/-!
# `StrongMulShiftRateStatement` (quantitative part of `b:z1-one-a`)

Paper: proof of `b:z1-one-a`, `appendices/integer-automata.tex`.

* `smr_const_sum`: the constant case ("Constant observables and constant `P` follow from the
  arithmetic input"): `∑_{n ∈ [m₁, m₂]} u(n) = O(X^{1−η})` for `u ∈ {μ, λ}`, from the proved
  Dirichlet GRH in degree zero (`GRH.grh_polynomialTwistEstimate_all_degrees
  Unconditional.grhDirichlet 0`).
* `smr_inactive`: inactive digit characters ("`g(y)^t = e(yβ)` and one can sum on at most
  `B(q−1)q^l` progressions using the arithmetic input"): the GRH polynomial twist estimate on
  progressions, uniform in the modulus (`GRH.grh_polynomialTwistEstimate_all_degrees`).
* `smr_split_int`, `smr_active`: active digit characters ("write `m = m₀ + q^W m₁` …
  `g(m+P(n))^t = g(m₁+v)^t g(P(n)+m₀−vq^W)^t` … Apply the scalar assertion of
  Proposition `b:z1-comparison` … with zero twist"). Deviation in the proof (not in the
  statement): the height exponent is `B₀ = s + c` with `2^c ≥ q(C_P + 1)` instead of `B₀ = s + 2`,
  so that `|b| ≤ q^W ≤ q(C_P X^s + 1) ≤ X^{B₀}` holds for every `X ≥ 2`.
* `strongMulShiftRate_of : ZOneComparisonStatement → StrongMulShiftRateStatement`: case
  distinction constant / contracting digit (`smk_contract`, no GRH) / unimodular
  (`smc_rate_of_prog`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped ComplexConjugate

/-- Paper: proof of `b:z1-one-a` ("Constant observables and constant `P` follow from the
arithmetic input"): `∑_{n ∈ [m₁, m₂]} u(n) = O(X^{1−η})` for `u ∈ {μ, λ}` (Dirichlet GRH, degree
zero). -/
theorem smr_const_sum :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ)‖ ≤ C * X ^ (1 - η) := by
  obtain ⟨C, hC, hest⟩ := GRH.grh_polynomialTwistEstimate_all_degrees Unconditional.grhDirichlet 0
  refine ⟨GRH.polynomialExponent 0, C, GRH.polynomialExponent_pos 0, hC.le, ?_⟩
  intro X hX u hu m₁ m₂ hm₁ hm₂
  have hX0 : 0 ≤ X := by linarith
  have hN2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hm₂N : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
  have h := hest ⌊X⌋₊ hN2 0 (by simp) 1 le_rfl 0 m₁ m₂ hm₁ hm₂N u hu
  unfold GRH.polynomialProgressionSum at h
  have hfilt : (Finset.Icc m₁ m₂).filter (fun n : ℕ => (n : ZMod 1) = 0) = Finset.Icc m₁ m₂ :=
    Finset.filter_true_of_mem fun n _ => Subsingleton.elim _ _
  simp only [hfilt, Polynomial.eval_zero, e_zero, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hX0)
    (by linarith [GRH.polynomialExponent_lt_half 0])

/-- The value of an integer-valued polynomial as a real number. -/
theorem smr_intEval_cast {P : Polynomial ℚ} (hP : IntegerValued P) (n : ℕ) :
    ((intEval P n : ℤ) : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) := by
  obtain ⟨z, hz⟩ := hP n
  rw [intEval, hz, Int.floor_intCast, Rat.cast_intCast]

/-- Paper: proof of `b:z1-one-a`, inactive characters ("`g(d)^t = e(dβ)` and `(q−1)β ∈ ℤ` …
Thus `g(y)^t = e(yβ)` and one can sum on at most `B(q−1)q^l` progressions using the arithmetic
input"): the GRH polynomial twist estimate on progressions (uniform in the modulus). -/
theorem smr_inactive {q : ℕ} (hq : 2 ≤ q) {W : ℕ → ℝ} (hW : W 0 = 0)
    (hD : carryDefect q W = 0) {P : Polynomial ℚ} (hP : IntegerValued P)
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) : SmRateProg (digitCharacter q W) P := by
  obtain ⟨hlin, -⟩ := (carryDefect_eq_zero_iff_linear_character hq W hW).mp hD
  obtain ⟨C, hC, hest⟩ :=
    GRH.grh_polynomialTwistEstimate_all_degrees Unconditional.grhDirichlet P.natDegree
  refine ⟨GRH.polynomialExponent P.natDegree, C, GRH.polynomialExponent_pos _, ?_⟩
  intro X hX m R ρ m₁ m₂ hR hm₁ hm₂ u hu
  have hX0 : 0 ≤ X := by linarith
  set Q : Polynomial ℝ := Polynomial.C (W 1) * P.map (Rat.castHom ℝ) with hQ
  have hQdeg : Q.natDegree ≤ P.natDegree :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_map_le
  have hN2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hm₂N : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
  have hpt : ∀ n ∈ Finset.Icc m₁ m₂,
      (u.value n : ℂ) * digitCharacter q W (m + (intEval P n).toNat) =
        e (W 1 * m) * ((u.value n : ℂ) * e (Q.eval (n : ℝ))) := by
    intro n hn
    have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.mp hn).1
    have hnn := smk_intEval_nonneg hPn hn1
    rw [hlin]
    have hcast : (((m + (intEval P n).toNat : ℕ) : ℝ)) = m + ((P.eval (n : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [← smr_intEval_cast hP n]
      congr 1
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hQe : Q.eval (n : ℝ) = W 1 * ((P.eval (n : ℚ) : ℚ) : ℝ) := by
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast_map]
      rfl
    rw [hcast, hQe, mul_add, e_add]
    ring
  by_cases hρ : ρ < R
  · rw [Finset.sum_congr rfl (fun n hn => hpt n (Finset.mem_filter.mp hn).1), ← Finset.mul_sum,
      norm_mul, norm_e, one_mul, smp_filter_zmod _ hρ]
    have h := hest ⌊X⌋₊ hN2 Q hQdeg R hR (ρ : ZMod R) m₁ m₂ hm₁ hm₂N u hu
    unfold GRH.polynomialProgressionSum at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hX0)
      (by linarith [GRH.polynomialExponent_lt_half P.natDegree])
  · have hempty : (Finset.Icc m₁ m₂).filter (fun n => n % R = ρ) = ∅ :=
      Finset.filter_false_of_mem fun n _ => by have := Nat.mod_lt n hR; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg hX0 _)

/-- Paper: proof of `b:z1-one-a` (active case, "On each interval where
`v = ⌊(P(n)+m₀)/q^W⌋` is fixed, `g(m+P(n))^t = g(m₁+v)^t g(P(n)+m₀−vq^W)^t`"), written with
`m₀ = m mod q^W`, `m₁ = ⌊m/q^W⌋` and the indicator of `v = 1`. -/
theorem smr_split_int {q : ℕ} (hq : 2 ≤ q) {G : ℕ → ℂ} (hsm : StronglyQMultiplicative q G)
    (Wd m : ℕ) (z : ℤ) (hz0 : 0 ≤ z) (hzQ : z < ((q ^ Wd : ℕ) : ℤ)) :
    G (m + z.toNat) = G (m / q ^ Wd) * G (z + ((m % q ^ Wd : ℕ) : ℤ)).toNat +
      (if 0 ≤ z + (((m % q ^ Wd : ℕ) : ℤ) - ((q ^ Wd : ℕ) : ℤ)) then
        (G (m / q ^ Wd + 1) - G (m / q ^ Wd) * G 1) *
          G (z + (((m % q ^ Wd : ℕ) : ℤ) - ((q ^ Wd : ℕ) : ℤ))).toNat
      else 0) := by
  set Q := q ^ Wd with hQ
  have hQ0 : 0 < Q := pow_pos (by omega) Wd
  set a := m / Q
  set r := m % Q with hr
  have hrQ : r < Q := Nat.mod_lt _ hQ0
  have hm : Q * a + r = m := Nat.div_add_mod m Q
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, z = (y : ℤ) := ⟨z.toNat, (Int.toNat_of_nonneg hz0).symm⟩
  have hyQ : y < Q := by exact_mod_cast hzQ
  have ht1 : ((y : ℤ) + (r : ℤ)).toNat = y + r := by omega
  rw [Int.toNat_natCast, ht1]
  by_cases hc : y + r < Q
  · have hneg : ¬ (0 ≤ (y : ℤ) + ((r : ℤ) - (Q : ℤ))) := by omega
    simp only [hneg, ↓reduceIte, add_zero]
    have := smd_pow_mul_add hsm hq Wd a (r + y) (by omega)
    rw [← hm, add_assoc, this, Nat.add_comm r y]
  · have hpos : 0 ≤ (y : ℤ) + ((r : ℤ) - (Q : ℤ)) := by omega
    simp only [hpos, ↓reduceIte]
    have ht2 : ((y : ℤ) + ((r : ℤ) - (Q : ℤ))).toNat = y + r - Q := by omega
    rw [ht2]
    have hlt : y + r - Q < Q := by omega
    have h1 := smd_pow_mul_add hsm hq Wd (a + 1) (y + r - Q) hlt
    have h2 := smd_pow_mul_add hsm hq Wd 1 (y + r - Q) hlt
    have e1 : Q * (a + 1) + (y + r - Q) = m + y := by rw [← hm, Nat.mul_succ]; omega
    have e2 : Q * 1 + (y + r - Q) = y + r := by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    ring

/-- The interval-progression cut `[m₁, m₂]`, `n ≡ ρ (mod R)`, at scale `X`. Origin: adapted
from `PisotNumeration.cfprm_cut_Icc` (`PisotNumeration/CFPrmLevel.lean`, modulus one). -/
theorem smr_cut_indices {X : ℝ} {m₁ m₂ R ρ : ℕ} (hR : 1 ≤ R) (hρ : ρ < R) (hm₁ : 1 ≤ m₁)
    (hm₂ : (m₂ : ℝ) ≤ X) :
    (ProgressionCut.mk (m₁ : ℝ) (m₂ : ℝ) (ρ : ℤ) R hR).indices ⌊X⌋₊ =
      (Finset.Icc m₁ m₂).filter (fun n => n % R = ρ) := by
  have hfl : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
  ext n
  simp only [ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc]
  rw [Int.natCast_modEq_iff]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hρ]
  constructor
  · rintro ⟨-, h1, h2, h3⟩; exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by omega, by omega⟩, by exact_mod_cast h1, by exact_mod_cast h2, h3⟩

/-- Paper: proof of `b:z1-one-a`, active characters ("In the active case choose `q^W` minimal
above `max_{n ≤ X} P(n)` … Apply the scalar assertion of Proposition `b:z1-comparison` at
`B₀ = s+2` to each progression on these intervals with zero twist."), with `B₀ = s + c`. -/
theorem smr_active (hC : ZOneComparisonStatement) {q : ℕ} (hq : 2 ≤ q) {W : ℕ → ℝ}
    (hW0 : W 0 = 0) (hact : 0 < carryDefect q W) {P : Polynomial ℚ} (hP : IntegerValued P)
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (hdeg : 1 ≤ P.natDegree) :
    SmRateProg (digitCharacter q W) P := by
  have hlc := cfprm_leadingCoeff_pos hdeg hPn
  obtain ⟨CP, hCP0, hCP⟩ := smp_growth P
  obtain ⟨Bc, hBc⟩ := pow_unbounded_of_one_lt ((q : ℝ) * (CP + 1)) (by norm_num : (1 : ℝ) < 2)
  set s := P.natDegree with hs
  set B₀ : ℝ := ((s + Bc : ℕ) : ℝ) with hB₀
  have hB₀pos : 0 < B₀ := by rw [hB₀]; exact_mod_cast (show 0 < s + Bc by omega)
  obtain ⟨η₀, C₀, hη₀, hC₀⟩ := hC.2 q hq W hW0 hact P hP hdeg hlc B₀ hB₀pos 0
  have hχsm := smd_digitCharacter_sqm hq hW0
  refine ⟨η₀, 3 * max C₀ 0, hη₀, ?_⟩
  intro X hX m R ρ m₁ m₂ hR hm₁ hm₂ u hu
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hC₁ : 0 ≤ max C₀ 0 := le_max_right _ _
  have hXpow : 0 ≤ X ^ (1 - η₀) := Real.rpow_nonneg hX0.le _
  by_cases hρ : ρ < R
  swap
  · have hempty : (Finset.Icc m₁ m₂).filter (fun n => n % R = ρ) = ∅ :=
      Finset.filter_false_of_mem fun n _ => by have := Nat.mod_lt n hR; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  -- the cut at `q^W`
  set K := ⌊CP * X ^ s⌋₊ with hK
  obtain ⟨Wd, hKQ, hQle⟩ := smp_pow_above hq K
  set Q := q ^ Wd with hQ
  set F := (Finset.Icc m₁ m₂).filter (fun n => n % R = ρ) with hF
  have hyQ : ∀ n ∈ F, 0 ≤ intEval P n ∧ intEval P n < ((Q : ℕ) : ℤ) := by
    intro n hn
    have hn' := (Finset.mem_filter.mp hn).1
    have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.mp hn').1
    have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn').2) hm₂
    have hnn := smk_intEval_nonneg hPn hn1
    refine ⟨hnn, ?_⟩
    have h1 : ((intEval P n : ℤ) : ℝ) ≤ CP * X ^ s := by
      rw [smr_intEval_cast hP n]; exact hCP X n hX1 hnX
    have h2 : (intEval P n).toNat ≤ K := by
      apply Nat.le_floor
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      exact h1
    omega
  -- the shifts
  set r := m % Q with hr
  have hrQ : r < Q := Nat.mod_lt _ (pow_pos (by omega) Wd)
  set b₀ : ℤ := (r : ℤ) with hb₀
  set b₁ : ℤ := (r : ℤ) - (Q : ℤ) with hb₁
  have hQX : (Q : ℝ) ≤ X ^ B₀ := by
    have hXs : 1 ≤ X ^ s := one_le_pow₀ hX1
    have hX2B : (2 : ℝ) ^ Bc ≤ X ^ Bc := pow_le_pow_left₀ (by norm_num) hX Bc
    have hK' : (K : ℝ) ≤ CP * X ^ s := Nat.floor_le (by positivity)
    calc (Q : ℝ) ≤ q * (K + 1) := by exact_mod_cast hQle
      _ ≤ q * (CP * X ^ s + X ^ s) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = X ^ s * (q * (CP + 1)) := by ring
      _ ≤ X ^ s * X ^ Bc := mul_le_mul_of_nonneg_left (hBc.le.trans hX2B) (by positivity)
      _ = X ^ B₀ := by rw [hB₀, Real.rpow_natCast, pow_add]
  have hb₀X : |(b₀ : ℝ)| ≤ X ^ B₀ := by
    rw [hb₀, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_trans (by exact_mod_cast hrQ.le) hQX
  have hb₁X : |(b₁ : ℝ)| ≤ X ^ B₀ := by
    have : |(b₁ : ℝ)| = (Q : ℝ) - r := by
      rw [hb₁]; push_cast
      rw [abs_of_nonpos (by linarith [(show (r : ℝ) < Q by exact_mod_cast hrQ)])]; ring
    rw [this]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  -- the cut for `b:z1-comparison`
  set cut : ProgressionCut := ⟨(m₁ : ℝ), (m₂ : ℝ), (ρ : ℤ), R, hR⟩ with hcut
  have hind : cut.indices ⌊X⌋₊ = F := smr_cut_indices hR hρ hm₁ hm₂
  have hZ : ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ →
      ‖∑ n ∈ F.filter (fun n => 0 ≤ intEval P n + b),
          (u.value n : ℂ) * digitCharacter q W (intEval P n + b).toNat‖ ≤ max C₀ 0 * X ^ (1 - η₀) := by
    intro b hb
    have h := hC₀ X hX b hb u cut hm₂ 0 (by simp)
    rw [hind] at h
    simp only [Polynomial.eval_zero, eR, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpow)
  -- the decomposition
  set χ := digitCharacter q W with hχ
  have hdec : ∑ n ∈ F, (u.value n : ℂ) * χ (m + (intEval P n).toNat) =
      χ (m / Q) * ∑ n ∈ F.filter (fun n => 0 ≤ intEval P n + b₀),
          (u.value n : ℂ) * χ (intEval P n + b₀).toNat +
        (χ (m / Q + 1) - χ (m / Q) * χ 1) * ∑ n ∈ F.filter (fun n => 0 ≤ intEval P n + b₁),
          (u.value n : ℂ) * χ (intEval P n + b₁).toNat := by
    have hf0 : F.filter (fun n => 0 ≤ intEval P n + b₀) = F :=
      Finset.filter_true_of_mem fun n hn => by
        have := (hyQ n hn).1; rw [hb₀]; omega
    rw [hf0, Finset.sum_filter (p := fun n => 0 ≤ intEval P n + b₁), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h0, hlt⟩ := hyQ n hn
    rw [smr_split_int hq hχsm Wd m (intEval P n) h0 hlt]
    rw [← hb₀, ← hb₁]
    split_ifs <;> ring
  rw [hdec]
  have hχ1 : ∀ y, ‖χ y‖ = 1 := fun y => norm_digitCharacter q W y
  calc _ ≤ ‖χ (m / Q) * ∑ n ∈ F.filter (fun n => 0 ≤ intEval P n + b₀),
          (u.value n : ℂ) * χ (intEval P n + b₀).toNat‖ +
        ‖(χ (m / Q + 1) - χ (m / Q) * χ 1) * ∑ n ∈ F.filter (fun n => 0 ≤ intEval P n + b₁),
          (u.value n : ℂ) * χ (intEval P n + b₁).toNat‖ := norm_add_le _ _
    _ ≤ 1 * (max C₀ 0 * X ^ (1 - η₀)) + 2 * (max C₀ 0 * X ^ (1 - η₀)) := by
        apply add_le_add
        · rw [norm_mul, hχ1]; exact mul_le_mul_of_nonneg_left (hZ b₀ hb₀X) zero_le_one
        · rw [norm_mul]
          have h2 : ‖χ (m / Q + 1) - χ (m / Q) * χ 1‖ ≤ 2 := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, hχ1, hχ1, hχ1]; norm_num
          exact mul_le_mul h2 (hZ b₁ hb₁X) (norm_nonneg _) (by norm_num)
    _ = 3 * max C₀ 0 * X ^ (1 - η₀) := by ring

/-- Paper: proof of `b:z1-one-a` at the genuine shifts (`StrongMulShiftRateStatement`), from
the scalar assertion of Proposition `b:z1-comparison` and the proved Dirichlet GRH. -/
theorem strongMulShiftRate_of (hC : ZOneComparisonStatement) : StrongMulShiftRateStatement := by
  intro q hq g hg hsm P hP hPn h k
  by_cases hA : k = 0 ∨ P.natDegree = 0
  · obtain ⟨η, C, hη, hC0, hconst⟩ := smr_const_sum
    refine ⟨η, C, hη, fun X hX m u hu m₁ m₂ hm₁ hm₂ => ?_⟩
    set V := smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P 1).toNat (cfOrbShift m g))
      with hV
    have hVn : ∀ n ∈ Finset.Icc m₁ m₂,
        smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat (cfOrbShift m g)) = V := by
      intro n _
      rcases hA with hk | hP0
      · subst hk; simp [hV, smObs]
      · rw [hV, cfOrb_intEval_const hP0 n, cfOrb_intEval_const hP0 1]
    rw [Finset.sum_congr rfl (fun n hn => by rw [hVn n hn]), ← Finset.sum_mul, norm_mul]
    have hV1 : ‖V‖ ≤ 1 := smd_monomial_norm_le k fun j _ => smd_norm_le_one hsm hq hg _
    have hX0 : 0 ≤ X := by linarith
    calc _ ≤ C * X ^ (1 - η) * 1 :=
          mul_le_mul (hconst X hX u hu m₁ m₂ hm₁ hm₂) hV1 (norm_nonneg _)
            (mul_nonneg hC0 (Real.rpow_nonneg hX0 _))
      _ = C * X ^ (1 - η) := mul_one _
  push Not at hA
  obtain ⟨hk, hdeg0⟩ := hA
  have hdeg : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg0
  by_cases hcon : ∃ d, d < q ∧ ‖g d‖ < 1
  · obtain ⟨d₀, hd₀, hlt⟩ := hcon
    obtain ⟨η, C, hη, hb⟩ := smk_contract hq hg hsm hd₀ hlt hP hPn hdeg k hk
    refine ⟨η, C, hη, fun X hX m u hu m₁ m₂ hm₁ hm₂ => ?_⟩
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans
      (hb X hX m m₁ m₂ hm₁ hm₂))
    rw [norm_mul]
    calc _ ≤ 1 * ‖smObs (MvPolynomial.monomial k 1)
          (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ :=
          mul_le_mul_of_nonneg_right (GRH.signedWeight_norm_le_one u hu n) (norm_nonneg _)
      _ = _ := one_mul _
  · push Not at hcon
    have hdig : ∀ d, d < q → ‖g d‖ = 1 :=
      fun d hd => le_antisymm (smd_norm_le_one hsm hq hg d) (hcon d hd)
    have hunit := smd_norm_eq_one hsm hq hdig
    have hGsm := smd_phi_sqm k hsm
    have hGunit : ∀ n, ‖smdPhi k (g n)‖ = 1 := fun n => smd_phi_norm k (hunit n)
    obtain ⟨W, hW0, hGW⟩ := smd_eq_digitCharacter hGsm hq hGunit
    have hprog : SmRateProg (fun n => smdPhi k (g n)) P := by
      have hfun : (fun n => smdPhi k (g n)) = digitCharacter q W := funext hGW
      rw [hfun]
      rcases (carryDefect_nonneg q W).eq_or_lt with h0 | hpos
      · exact smr_inactive hq hW0 h0.symm hP hPn
      · exact smr_active hC hq hW0 hpos hP hPn hdeg
    exact smc_rate_of_prog hq hg hsm hunit hP hPn hdeg k hprog

end GelfondSarnak.AutomaticOrbits
