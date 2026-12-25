import GelfondSarnak.Morphic.CommonModelAssembly
import GelfondSarnak.MorphicInputs.MRTLemmaC1
import GelfondSarnak.MorphicInputs.MRTC1Proof

/-!
# The choice of twists and equation (d:unique-twist)

Paper, proof of Theorem `d:weight-spectrum`, subsection "A common model and removal of a moving
twist", first two paragraphs:

"After a subsequence, either there are a fixed character `χ`, a fixed `C₁`, and `|t_j| ≤ C₁N_j`
for which `𝔻_{N_j}(u_j, χn^{it_j})` stays bounded, or the corresponding infimum tends to infinity
for every fixed `χ, C₁`; in the latter case set `t_j = 0`. Arrange `t_j/N_j → τ` [...]. For every
fixed `c, C₂ > 0` and every fixed one-bounded multiplicative `b` agreeing outside finitely many
primes with a Dirichlet character, one has (d:unique-twist). In the nonpretending case this is the
defining alternative, since finite prime changes cost a bounded amount. In the other case, a
bounded second distance and the squared triangle inequality would give a bounded distance between
`1` and a fixed character times `n^{it}`. Here for `|z| ≤ 1`, `|v| = 1`,
`|z − v|² ≤ 2(1 − Re(z v̄))`; apply this to the two unit targets at each prime. This contradicts
[MRT, Lemma C.1], applied to the real function `1` at height `max(1, c, C₂)N_j`. Changing a cutoff
by a fixed factor costs `o(1)` in the squared distance, by Mertens' estimate, and fixed
character-modulus primes cost only a constant."

A bounded cost suffices for changing the cutoff; it follows from counting integers in
`(X, KX]`. This file proves `TwistChoice` from the divergence form `MRTLemmaC1Unit` of MRT
Lemma C.1 for `f = 1`, which `MRTC1Proof.lean` proves from `LambertDigits`
(`twistChoice_holds`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology
open scoped BigOperators ComplexConjugate

/-! ### Sums over primes up to a cutoff -/

/-- The primes `p ≤ X`. -/
def primesUpTo (X : ℝ) : Finset ℕ := (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime

theorem mem_primesUpTo {X : ℝ} {p : ℕ} : p ∈ primesUpTo X ↔ p < ⌊X⌋₊ + 1 ∧ p.Prime := by
  simp [primesUpTo]

/-- Raising the cutoff from `X` to at most `KX` costs at most `2K` for terms bounded by `2/p`. -/
theorem sum_primesUpTo_le_of_cutoff {h : ℕ → ℝ} (h0 : ∀ p, 0 ≤ h p)
    (h2 : ∀ p : ℕ, 1 ≤ p → h p ≤ 2 / p) {X Y K : ℝ} (hX : 1 ≤ X) (hK : 1 ≤ K)
    (hY : Y ≤ K * X) :
    ∑ p ∈ primesUpTo Y, h p ≤ ∑ p ∈ primesUpTo X, h p + 2 * K := by
  set D := primesUpTo Y \ primesUpTo X with hD
  have hsub : primesUpTo Y ⊆ primesUpTo X ∪ D := by
    intro p hp
    by_cases h : p ∈ primesUpTo X
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
  have hX0 : (0 : ℝ) < X := by linarith
  have hDmem : ∀ p ∈ D, X < p ∧ p ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊ := by
    intro p hp
    obtain ⟨hpY, hpX⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpY1, hpr⟩ := mem_primesUpTo.mp hpY
    have hpX1 : ⌊X⌋₊ + 1 ≤ p := by
      by_contra hcon
      exact hpX (mem_primesUpTo.mpr ⟨by omega, hpr⟩)
    refine ⟨?_, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    have h1 := Nat.lt_floor_add_one X
    have h2 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hpX1
    push_cast at h2
    linarith
  have hcard : (D.card : ℝ) ≤ K * X - X + 1 := by
    have hc : D.card ≤ (Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊).card :=
      Finset.card_le_card fun p hp => (hDmem p hp).2
    rw [Nat.card_Ioc] at hc
    have hfY : (⌊Y⌋₊ : ℝ) ≤ K * X :=
      (Nat.cast_le.mpr (Nat.floor_le_floor hY)).trans (Nat.floor_le (by positivity))
    have hfX : X - 1 < (⌊X⌋₊ : ℝ) := by have := Nat.lt_floor_add_one X; linarith
    rcases le_total ⌊X⌋₊ ⌊Y⌋₊ with hle | hle
    · have : ((⌊Y⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) = (⌊Y⌋₊ : ℝ) - ⌊X⌋₊ := Nat.cast_sub hle
      have hc' : (D.card : ℝ) ≤ ((⌊Y⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) := by exact_mod_cast hc
      linarith
    · rw [Nat.sub_eq_zero_of_le hle] at hc
      have : D.card = 0 := by omega
      rw [this, Nat.cast_zero]
      nlinarith
  have htail : ∑ p ∈ D, h p ≤ 2 * K := by
    calc ∑ p ∈ D, h p ≤ ∑ p ∈ D, 2 / X := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hXp := (hDmem p hp).1
          have hp1 : 1 ≤ p := by
            have : (1 : ℝ) < p := by linarith
            exact_mod_cast this.le
          exact (h2 p hp1).trans (div_le_div_of_nonneg_left (by norm_num) hX0 hXp.le)
      _ = D.card * (2 / X) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K * X - X + 1) * (2 / X) := by gcongr
      _ = 2 * K - 2 + 2 / X := by field_simp
      _ ≤ 2 * K := by
          have : 2 / X ≤ 2 := by rw [div_le_iff₀ hX0]; linarith
          linarith
  calc ∑ p ∈ primesUpTo Y, h p ≤ ∑ p ∈ primesUpTo X ∪ D, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => h0 p
    _ = ∑ p ∈ primesUpTo X, h p + ∑ p ∈ D, h p :=
        Finset.sum_union Finset.disjoint_sdiff
    _ ≤ _ := by linarith

/-- Terms that agree outside a finite set `T` of primes, the first bounded by `2`, the second
nonnegative. -/
theorem sum_primesUpTo_le_add_card {h₁ h₂ : ℕ → ℝ} (X : ℝ) (T : Finset ℕ)
    (hle : ∀ p, p.Prime → p ∉ T → h₁ p ≤ h₂ p) (h₁2 : ∀ p, h₁ p ≤ 2) (h₂0 : ∀ p, 0 ≤ h₂ p) :
    ∑ p ∈ primesUpTo X, h₁ p ≤ ∑ p ∈ primesUpTo X, h₂ p + 2 * T.card := by
  have hpt : ∀ p ∈ primesUpTo X, h₁ p ≤ h₂ p + (if p ∈ T then (2 : ℝ) else 0) := by
    intro p hp
    split_ifs with hpT
    · linarith [h₁2 p, h₂0 p]
    · rw [add_zero]
      exact hle p (mem_primesUpTo.mp hp).2 hpT
  calc ∑ p ∈ primesUpTo X, h₁ p
      ≤ ∑ p ∈ primesUpTo X, (h₂ p + (if p ∈ T then (2 : ℝ) else 0)) := Finset.sum_le_sum hpt
    _ = ∑ p ∈ primesUpTo X, h₂ p + ∑ p ∈ primesUpTo X ∩ T, (2 : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
    _ ≤ ∑ p ∈ primesUpTo X, h₂ p + 2 * T.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        gcongr
        exact Finset.inter_subset_right

/-! ### Phases, real parts and characters -/

theorem conj_zArr (s : ℝ) (p : ℕ) : conj (zArr s p) = zArr (-s) p := by
  simp only [zArr]
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  rw [show ((-s * Real.log p : ℝ) : ℂ) = -((s * Real.log p : ℝ) : ℂ) by
    rw [← Complex.ofReal_neg]; congr 1; ring]
  ring

theorem zArr_mul_zArr (a b : ℝ) (p : ℕ) : zArr a p * zArr b p = zArr (a + b) p := by
  simp only [zArr]
  rw [← Complex.exp_add]
  congr 1
  rw [show (((a + b) * Real.log p : ℝ) : ℂ) = ((a * Real.log p : ℝ) : ℂ) +
      ((b * Real.log p : ℝ) : ℂ) by rw [← Complex.ofReal_add]; congr 1; ring]
  ring

theorem aArr_eq (u : ℕ → ℂ) (t : ℝ) (m : ℕ) : aArr u t m = u m * zArr (-t) m := by
  simp only [aArr, zArr]
  rw [show (-(t * Real.log m) : ℝ) = -t * Real.log m by ring]

theorem aArr_zero (u : ℕ → ℂ) : aArr u 0 = u := by
  funext m
  simp [aArr]

theorem pretDistSq_eq (X : ℝ) (f : ℕ → ℂ) (t : ℝ) :
    pretDistSq X f t = ∑ p ∈ primesUpTo X, (1 - (f p * zArr (-t) p).re) / p := by
  unfold pretDistSq primesUpTo zArr
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (-(t * Real.log p) : ℝ) = -t * Real.log p by ring]

theorem charDistSq_eq {q : ℕ} (x : ℝ) (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    MorphicInputs.charDistSq x f χ α =
      ∑ p ∈ primesUpTo x, (1 - (f p * conj (χ (p : ZMod q) * zArr α p)).re) / p := rfl

theorem one_sub_re_nonneg {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : 0 ≤ 1 - (z * w).re := by
  have h1 := Complex.re_le_norm (z * w)
  rw [norm_mul] at h1
  have : ‖z‖ * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  linarith

theorem one_sub_re_le_two {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : 1 - (z * w).re ≤ 2 := by
  have h1 := Complex.abs_re_le_norm (z * w)
  rw [norm_mul] at h1
  have : ‖z‖ * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  have := (abs_le.mp (h1.trans this)).1
  linarith

/-- The squared triangle inequality at one prime: for `|z| ≤ 1`, `|v₁| = |v₂| = 1`,
`1 − Re(v₁ v̄₂) ≤ 2(1 − Re(z v̄₁)) + 2(1 − Re(z v̄₂))`. -/
theorem one_sub_re_le {z v₁ v₂ : ℂ} (hz : ‖z‖ ≤ 1) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1) :
    1 - (v₁ * conj v₂).re ≤ 2 * (1 - (z * conj v₁).re) + 2 * (1 - (z * conj v₂).re) := by
  have n1 : Complex.normSq v₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h₁, one_pow]
  have n2 : Complex.normSq v₂ = 1 := by rw [Complex.normSq_eq_norm_sq, h₂, one_pow]
  have nz : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have e12 := Complex.normSq_sub v₁ v₂
  have ez1 := Complex.normSq_sub z v₁
  have ez2 := Complex.normSq_sub z v₂
  have hpar : Complex.normSq (v₁ - v₂) ≤
      2 * Complex.normSq (z - v₁) + 2 * Complex.normSq (z - v₂) := by
    have e : v₁ - v₂ = (z - v₂) - (z - v₁) := by ring
    rw [e, Complex.normSq_sub]
    have := Complex.normSq_nonneg ((z - v₂) + (z - v₁))
    rw [Complex.normSq_add] at this
    linarith
  linarith

/-- Terms of a squared pretentious distance lie in `[0, 2/p]`. -/
theorem term_nonneg {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (p : ℕ) :
    0 ≤ (1 - (z * w).re) / p :=
  div_nonneg (one_sub_re_nonneg hz hw) (Nat.cast_nonneg _)

theorem term_le_two_div {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (p : ℕ) :
    (1 - (z * w).re) / p ≤ 2 / p :=
  div_le_div_of_nonneg_right (one_sub_re_le_two hz hw) (Nat.cast_nonneg _)

theorem term_le_two {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (p : ℕ) :
    (1 - (z * w).re) / p ≤ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    exact (div_le_self (one_sub_re_nonneg hz hw) hp1).trans (one_sub_re_le_two hz hw)

theorem norm_char_natCast_of_coprime {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ}
    (h : p.Coprime q) : ‖χ (p : ZMod q)‖ = 1 := by
  have := χ.unit_norm_eq_one (ZMod.unitOfCoprime p h)
  rwa [ZMod.coe_unitOfCoprime] at this

theorem inv_eq_conj_of_norm_eq_one {w : ℂ} (h : ‖w‖ = 1) : w⁻¹ = conj w := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  simp

theorem char_inv_eq_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    (χ a)⁻¹ = conj (χ a) := by
  by_cases ha : IsUnit a
  · refine inv_eq_conj_of_norm_eq_one ?_
    have := χ.unit_norm_eq_one ha.unit
    rwa [IsUnit.unit_spec] at this
  · rw [MulChar.map_nonunit χ ha]
    simp

theorem conj_char_inv_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    conj (χ⁻¹ a) = χ a := by
  rw [MulChar.inv_apply_eq_inv', char_inv_eq_conj, Complex.conj_conj]

theorem changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hm : q ∣ m) {p : ℕ}
    (h : p.Coprime m) : DirichletCharacter.changeLevel hm χ (p : ZMod m) = χ (p : ZMod q) := by
  have := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hm (a := (p : ℤ))
    (Nat.isCoprime_iff_coprime.mpr h)
  simpa using this

/-! ### Equation (d:unique-twist) in the two cases -/

/-- The nonpretending case ("this is the defining alternative, since finite prime changes cost a
bounded amount"). -/
theorem uniqueTwist_of_nonpretending {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} (hN : Tendsto N atTop atTop)
    (hb : ∀ j n, ‖u j n‖ ≤ 1)
    (hnp : ∀ q : ℕ, 1 ≤ q → ∀ (χ : DirichletCharacter ℂ q) (C₁ B : ℝ), ∀ᶠ j in atTop,
      ∀ t : ℝ, |t| ≤ C₁ * N j → B < MorphicInputs.charDistSq (N j) (u j) χ t) :
    UniqueTwist N (fun j => aArr (u j) 0) := by
  intro c hc C₂ _ b ⟨hb1, _, q', hq', χ', S, hS⟩ B
  set K : ℝ := max 1 (1 / c) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  filter_upwards [hnp q' hq' χ'⁻¹ C₂ (B + 2 * K + 2 * S.card),
    hN.eventually (eventually_ge_atTop ⌈1 / c⌉₊)] with j hj hNj t _ ht2
  have hcN : 1 ≤ c * N j := by
    have h1 : 1 / c ≤ (N j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNj)
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  have h1 := hj t ht2
  set h₁ : ℕ → ℝ := fun p => (1 - (u j p * conj (χ'⁻¹ (p : ZMod q') * zArr t p)).re) / p
    with hh₁
  have hw : ∀ p : ℕ, ‖conj (χ'⁻¹ (p : ZMod q') * zArr t p)‖ ≤ 1 := fun p => by
    rw [Complex.norm_conj, norm_mul, norm_zArr, mul_one]
    exact (χ'⁻¹).norm_le_one _
  have step1 : MorphicInputs.charDistSq (N j) (u j) χ'⁻¹ t ≤
      ∑ p ∈ primesUpTo (c * N j), h₁ p + 2 * K := by
    rw [charDistSq_eq]
    refine sum_primesUpTo_le_of_cutoff (fun p => term_nonneg (hb j p) (hw p) p)
      (fun p _ => term_le_two_div (hb j p) (hw p) p) hcN hK1 ?_
    calc (N j : ℝ) = 1 / c * (c * N j) := by field_simp
      _ ≤ K * (c * N j) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have step2 : ∑ p ∈ primesUpTo (c * N j), h₁ p ≤
      pretDistSq (c * N j) (fun n => aArr (u j) 0 n * b n) t + 2 * S.card := by
    rw [pretDistSq_eq]
    refine sum_primesUpTo_le_add_card _ S (fun p _ hpS => le_of_eq ?_)
      (fun p => term_le_two (hb j p) (hw p) p) (fun p => ?_)
    · have e : u j p * conj (χ'⁻¹ (p : ZMod q') * zArr t p) =
          aArr (u j) 0 p * b p * zArr (-t) p := by
        rw [aArr_zero, map_mul, conj_char_inv_apply, conj_zArr, hS p ‹_› hpS]
        ring
      simp only [hh₁]
      rw [e]
    · refine term_nonneg ?_ (by rw [norm_zArr]) p
      rw [aArr_zero, norm_mul]
      nlinarith [hb j p, hb1 p, norm_nonneg (u j p), norm_nonneg (b p)]
  linarith

/-- The pretending case: the squared triangle inequality and MRT Lemma C.1, in the divergence
form for `f = 1` (`MRTLemmaC1Unit`). -/
theorem uniqueTwist_of_pretending_unit (hC1 : MorphicInputs.MRTLemmaC1Unit) {N : ℕ → ℕ}
    {u : ℕ → ℕ → ℂ} (hN : Tendsto N atTop atTop) (hN1 : ∀ j, 1 ≤ N j)
    (hb : ∀ j n, ‖u j n‖ ≤ 1) {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q)
    {t : ℕ → ℝ} {B₁ : ℝ} (hD : ∀ j, MorphicInputs.charDistSq (N j) (u j) χ (t j) ≤ B₁) :
    UniqueTwist N (fun j => aArr (u j) (t j)) := by
  intro c hc C₂ _ b ⟨hb1, _, q', hq', χ', S, hS⟩ B
  set m := q * q' with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set ψ : DirichletCharacter ℂ m := (DirichletCharacter.changeLevel (dvd_mul_right q q') χ *
    DirichletCharacter.changeLevel (dvd_mul_left q' q) χ')⁻¹ with hψ
  set K : ℝ := max 1 (max c C₂) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKc : c ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : C₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  set K' : ℝ := max 1 (K / c) with hK'
  have hK'1 : 1 ≤ K' := le_max_left _ _
  set T : Finset ℕ := S ∪ m.primeFactors with hT
  set M : ℝ := 2 * (B₁ + 2 * K) + 2 * (B + 2 * K') + 2 * T.card with hM
  have hKpos : 0 < K := by linarith
  have hlarge : ∀ᶠ j in atTop, ∀ α : ℝ, 1 ≤ |α| → |α| ≤ K * N j →
      M < MorphicInputs.charDistSq (K * N j) (fun _ => 1) ψ α := by
    have h0 : Tendsto (fun j => K * (N j : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hKpos
    exact h0.eventually (hC1 m hm1 ψ M)
  filter_upwards [hlarge,
    hN.eventually (eventually_ge_atTop ⌈max 100 (1 / c)⌉₊)] with j hj hNj tt ht1 ht2
  by_contra hlt
  push_neg at hlt
  have hNj' : max 100 (1 / c) ≤ (N j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNj)
  have hN100 : (100 : ℝ) ≤ N j := (le_max_left _ _).trans hNj'
  have hcN : 1 ≤ c * N j := by
    have h1 : 1 / c ≤ (N j : ℝ) := (le_max_right _ _).trans hNj'
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  set x : ℝ := K * N j with hx
  have hx100 : 100 ≤ x := by
    calc (100 : ℝ) ≤ N j := hN100
      _ = 1 * N j := (one_mul _).symm
      _ ≤ K * N j := mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg _)
  have htx : |tt| ≤ x := ht2.trans (mul_le_mul_of_nonneg_right hKC (Nat.cast_nonneg _))
  have hN1' : (1 : ℝ) ≤ N j := by exact_mod_cast hN1 j
  -- the three distances at the common cutoff `x`
  have hw1 : ∀ p : ℕ, ‖conj (χ (p : ZMod q) * zArr (t j) p)‖ ≤ 1 := fun p => by
    rw [Complex.norm_conj, norm_mul, norm_zArr, mul_one]; exact χ.norm_le_one _
  have hab : ∀ p : ℕ, ‖aArr (u j) (t j) p * b p‖ ≤ 1 := fun p => by
    rw [norm_mul]
    nlinarith [norm_aArr_le (hb j) (t j) p, hb1 p, norm_nonneg (aArr (u j) (t j) p),
      norm_nonneg (b p)]
  have hz1 : ∀ p : ℕ, ‖zArr (-tt) p‖ ≤ 1 := fun p => (norm_zArr _ _).le
  have bound1 : MorphicInputs.charDistSq x (u j) χ (t j) ≤ B₁ + 2 * K := by
    rw [charDistSq_eq]
    have := sum_primesUpTo_le_of_cutoff (fun p => term_nonneg (hb j p) (hw1 p) p)
      (fun p _ => term_le_two_div (hb j p) (hw1 p) p) hN1' hK1 (le_refl (K * N j))
    have h2 := hD j
    rw [charDistSq_eq] at h2
    linarith
  have bound2 : pretDistSq x (fun n => aArr (u j) (t j) n * b n) tt ≤ B + 2 * K' := by
    rw [pretDistSq_eq]
    have := sum_primesUpTo_le_of_cutoff (fun p => term_nonneg (hab p) (hz1 p) p)
      (fun p _ => term_le_two_div (hab p) (hz1 p) p) hcN hK'1 (X := c * N j) (Y := x) (by
        calc x = K / c * (c * N j) := by rw [hx]; field_simp
          _ ≤ K' * (c * N j) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
    rw [pretDistSq_eq] at hlt
    linarith
  -- the per-prime squared triangle inequality
  have hψp : ∀ p : ℕ, p.Coprime m →
      conj (ψ (p : ZMod m)) = χ (p : ZMod q) * χ' (p : ZMod q') := by
    intro p hp
    rw [hψ, MulChar.inv_apply_eq_inv', MulChar.mul_apply,
      changeLevel_natCast χ (dvd_mul_right q q') hp,
      changeLevel_natCast χ' (dvd_mul_left q' q) hp, inv_eq_conj_of_norm_eq_one, Complex.conj_conj]
    rw [norm_mul, norm_char_natCast_of_coprime χ (Nat.Coprime.coprime_dvd_right
      (dvd_mul_right q q') hp), norm_char_natCast_of_coprime χ' (Nat.Coprime.coprime_dvd_right
      (dvd_mul_left q' q) hp), one_mul]
  have hw0 : ∀ p : ℕ, ‖conj (ψ (p : ZMod m) * zArr tt p)‖ ≤ 1 := fun p => by
    rw [Complex.norm_conj, norm_mul, norm_zArr, mul_one]; exact ψ.norm_le_one _
  have hone : ‖((1 : ℝ) : ℂ)‖ ≤ 1 := by simp
  have bound3 : MorphicInputs.charDistSq x (fun _ => ((1 : ℝ) : ℂ)) ψ tt ≤
      2 * MorphicInputs.charDistSq x (u j) χ (t j) +
        2 * pretDistSq x (fun n => aArr (u j) (t j) n * b n) tt + 2 * T.card := by
    rw [charDistSq_eq, charDistSq_eq, pretDistSq_eq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine sum_primesUpTo_le_add_card x T (fun p hp hpT => ?_)
      (fun p => term_le_two hone (hw0 p) p)
      (fun p => add_nonneg (mul_nonneg zero_le_two (term_nonneg (hb j p) (hw1 p) p))
        (mul_nonneg zero_le_two (term_nonneg (hab p) (hz1 p) p)))
    have hpS : p ∉ S := fun h => hpT (Finset.mem_union_left _ h)
    have hpm : p.Coprime m := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      exact hpT (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩))
    have hpq : p.Coprime q := Nat.Coprime.coprime_dvd_right (dvd_mul_right q q') hpm
    have hpq' : p.Coprime q' := Nat.Coprime.coprime_dvd_right (dvd_mul_left q' q) hpm
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    set v₁ : ℂ := χ (p : ZMod q) * zArr (t j) p with hv₁
    set v₂ : ℂ := conj (b p) * zArr (tt + t j) p with hv₂
    have hv₁n : ‖v₁‖ = 1 := by
      rw [hv₁, norm_mul, norm_zArr, mul_one, norm_char_natCast_of_coprime χ hpq]
    have hv₂n : ‖v₂‖ = 1 := by
      rw [hv₂, norm_mul, norm_zArr, mul_one, Complex.norm_conj, hS p hp hpS,
        norm_char_natCast_of_coprime χ' hpq']
    have key := one_sub_re_le (hb j p) hv₁n hv₂n
    have e0 : ((1 : ℝ) : ℂ) * conj (ψ (p : ZMod m) * zArr tt p) = v₁ * conj v₂ := by
      rw [hv₁, hv₂, map_mul, map_mul, hψp p hpm, Complex.conj_conj, conj_zArr, conj_zArr,
        hS p hp hpS, Complex.ofReal_one, one_mul]
      have : zArr (t j) p * zArr (-(tt + t j)) p = zArr (-tt) p := by
        rw [zArr_mul_zArr]; congr 1; ring
      calc χ (p : ZMod q) * χ' (p : ZMod q') * zArr (-tt) p
          = χ (p : ZMod q) * χ' (p : ZMod q') * (zArr (t j) p * zArr (-(tt + t j)) p) := by
            rw [this]
        _ = _ := by ring
    have e2 : aArr (u j) (t j) p * b p * zArr (-tt) p = u j p * conj v₂ := by
      rw [hv₂, map_mul, Complex.conj_conj, conj_zArr, aArr_eq]
      have : zArr (-t j) p * zArr (-tt) p = zArr (-(tt + t j)) p := by
        rw [zArr_mul_zArr]; congr 1; ring
      calc u j p * zArr (-t j) p * b p * zArr (-tt) p
          = u j p * b p * (zArr (-t j) p * zArr (-tt) p) := by ring
        _ = _ := by rw [this]; ring
    rw [e0, e2]
    have : (1 - (v₁ * conj v₂).re) / p ≤
        (2 * (1 - (u j p * conj v₁).re) + 2 * (1 - (u j p * conj v₂).re)) / p :=
      div_le_div_of_nonneg_right key hp0.le
    calc (1 - (v₁ * conj v₂).re) / p
        ≤ (2 * (1 - (u j p * conj v₁).re) + 2 * (1 - (u j p * conj v₂).re)) / p := this
      _ = 2 * ((1 - (u j p * conj v₁).re) / p) + 2 * ((1 - (u j p * conj v₂).re) / p) := by
          ring
  -- MRT Lemma C.1 for `f = 1`
  have hmrt := hj tt ht1 htx
  have hfin : MorphicInputs.charDistSq x (fun _ => ((1 : ℝ) : ℂ)) ψ tt ≤ M := by
    rw [hM]; linarith
  have e : (fun _ : ℕ => ((1 : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by funext; simp
  rw [e] at hfin
  linarith

/-! ### The choice of twists -/

/-- Paper: the choice of twists `t_j` with `t_j/N_j → τ` and equation (d:unique-twist), from
MRT Lemma C.1 in the divergence form for `f = 1` (`MRTLemmaC1Unit`). -/
theorem twistChoice_of_unit (hC1 : MorphicInputs.MRTLemmaC1Unit) : TwistChoice := by
  intro N u hN hN1 hb _ _
  by_cases hpret : ∃ q : ℕ, 1 ≤ q ∧ ∃ (χ : DirichletCharacter ℂ q) (C₁ B : ℝ),
      ∃ᶠ j in atTop, ∃ t : ℝ, |t| ≤ C₁ * N j ∧ MorphicInputs.charDistSq (N j) (u j) χ t ≤ B
  · obtain ⟨q, hq, χ, C₁, B₁, hfreq⟩ := hpret
    obtain ⟨φ₀, hφ₀, hP⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose t₀ ht₀ using hP
    have hbd : ∀ n, t₀ n / N (φ₀ n) ∈ Set.Icc (-|C₁|) |C₁| := by
      intro n
      have hNpos : (0 : ℝ) < N (φ₀ n) := by exact_mod_cast hN1 _
      have h1 : |t₀ n / N (φ₀ n)| ≤ |C₁| := by
        rw [abs_div, Nat.abs_cast, div_le_iff₀ hNpos]
        exact (ht₀ n).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hNpos.le)
      exact abs_le.mp h1
    obtain ⟨τ, _, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc _ _) hbd
    refine ⟨fun j => φ₀ (ψ j), hφ₀.comp hψ, fun j => t₀ (ψ j), τ, hlim, ?_⟩
    exact uniqueTwist_of_pretending_unit hC1 (hN.comp (hφ₀.comp hψ).tendsto_atTop)
      (fun j => hN1 _) (fun j n => hb _ _) hq χ (fun j => (ht₀ (ψ j)).2)
  · push_neg at hpret
    refine ⟨id, strictMono_id, fun _ => 0, 0, by simp, ?_⟩
    exact uniqueTwist_of_nonpretending hN hb hpret

/-- Paper: the choice of twists `t_j` and equation (d:unique-twist), proved: MRT Lemma C.1 for
`f = 1` follows from `LambertDigits` (`MorphicInputs.mrtLemmaC1Unit_holds`). -/
theorem twistChoice_holds : TwistChoice :=
  twistChoice_of_unit MorphicInputs.mrtLemmaC1Unit_holds

end
end GelfondSarnak.Morphic
