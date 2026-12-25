import GelfondSarnak.PisotNumeration.CNegSCell
import GelfondSarnak.PisotNumeration.CSepCore
import GelfondSarnak.PisotNumeration.CSepGood
import GelfondSarnak.PisotNumeration.CAlgNorm
import GelfondSarnak.PisotNumeration.CSmp3Params
import GelfondSarnak.PisotNumeration.CSmp3Chain
import GelfondSarnak.PisotNumeration.CNegStatement
import GelfondSarnak.PisotNumeration.CSepSlope

/-!
# Case (B) sampling: separation at the negative heights, part 1

Paper, `c:pisot-separation` in case (B), part 1 for the rows of the negative discarded
windows: for `r ∈ [A_1, H_-)`, `j = rW − u_0` and `0 < |k| ≤ Q^{200d}` the row
`k w_{-j} = N_β^{M₀} k A^j B` is nonzero.

If `k A^j B = 0` then `x = β^j ξ(k)` is rational (`calg_rowB_eq_zero_iff`), `L x` is a nonzero
integer (`csep_xi_integral`), and every nonphysical conjugate of `x` is `x`, so the negative
frequency `∑_{σ ≠ 1} ξ(k)^σ β_σ^j` has absolute value at least `|x| ≥ 1/|L|`; but it is at
most `|k| D ρ^j` (`cnegS_freq_upper`), and `ρ^{(A_1 − 1)W} ≤ Q^{−200d−1}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- The rows `k w_{-j}` are nonzero as soon as `|L| |k| D ρ^j < 1`. -/
theorem cnegT_row_ne_zero (hP : IsPisot β) (hd : 2 ≤ dimP β) {L : ℤ} (hL : L ≠ 0)
    (hLint : ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k)) (M₀ j : ℕ)
    {k : Fin (dimP β) → ℤ} (hk : k ≠ 0)
    (hsmall : |(L : ℝ)| * (‖k‖ * cnegSDualM β * csampRho β ^ j) < 1) :
    k ᵥ* cnegW β M₀ j ≠ 0 := by
  intro h0
  have hβ0 : β ≠ 0 := ne_of_gt (by linarith [hP.2.1])
  have hN : ((calgNβ β : ℤ) ^ M₀) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (calgNβ_pos hβ0).ne')
  rw [cnegW, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul] at h0
  have h1 : (k ᵥ* calgA β ^ j) ᵥ* calgB (1 : Fld β) = 0 := (smul_eq_zero.1 h0).resolve_left hN
  obtain ⟨q, hq⟩ := (calg_rowB_eq_zero_iff (1 : Fld β) _).1 h1
  rw [div_one, calgXi_vecMul_pow] at hq
  have hg : gen β ≠ 0 := fun h => hβ0 (by rw [← coe_gen β, h]; rfl)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact (mul_ne_zero (pow_ne_zero _ hg) (calgXi_ne_zero hk)) hq
  -- `L q` is a nonzero integer
  have hint : IsIntegral ℤ (algebraMap ℚ (Fld β) ((L : ℚ) * q)) := by
    rw [map_mul, map_intCast, ← hq, mul_left_comm]
    exact IsIntegral.mul (IsIntegral.pow isIntegral_gen j) (hLint k)
  rw [isIntegral_algebraMap_iff] at hint
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hLq : (1 : ℝ) ≤ |(L : ℝ)| * |(q : ℝ)| := by
    have hn0 : n ≠ 0 := by
      rintro rfl
      have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast hL
      simp only [map_zero] at hn
      exact mul_ne_zero hL0 hq0 hn.symm
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      exact_mod_cast this
    have h2 : (n : ℝ) = (L : ℝ) * (q : ℝ) := by
      have := congrArg (fun x : ℚ => (x : ℝ)) hn
      simpa using this
    rw [← abs_mul, ← h2]; exact h1
  -- the negative frequency is `#{σ ≠ 1} · q`
  have hfreq : cnegFreq β k j =
      ((Finset.univ.filter (fun σ : Emb β => σ ≠ realEmb β)).card : ℂ) * (q : ℂ) := by
    unfold cnegFreq
    have : ∀ σ : Emb β, σ (calgXi β k) * σ (gen β) ^ j = (q : ℂ) := fun σ => by
      rw [← map_pow, ← map_mul, mul_comm, hq, AlgHom.commutes]
      simp
    rw [Finset.sum_congr rfl fun σ _ => this σ, Finset.sum_const, nsmul_eq_mul]
  have hcard : (1 : ℝ) ≤ ((Finset.univ.filter (fun σ : Emb β => σ ≠ realEmb β)).card : ℝ) := by
    obtain ⟨σ, hσ⟩ := csep_exists_nonphys hd
    have : 0 < (Finset.univ.filter (fun σ : Emb β => σ ≠ realEmb β)).card :=
      Finset.card_pos.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩⟩
    exact_mod_cast this
  have hup := cnegS_freq_upper hP hd k j
  rw [hfreq, norm_mul, Complex.norm_natCast,
    show ‖(q : ℂ)‖ = |(q : ℝ)| by rw [← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs]] at hup
  have hq1 : |(q : ℝ)| ≤ ‖k‖ * cnegSDualM β * csampRho β ^ j :=
    le_trans (le_mul_of_one_le_left (abs_nonneg _) hcard) hup
  have := mul_le_mul_of_nonneg_left hq1 (abs_nonneg (L : ℝ))
  linarith

/-- `A_1 ≥ 1` and `200d + 1 ≤ ν (A_1 − 1)`. -/
theorem cnegT_A1_facts (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    1 ≤ csampA1 β ∧ ((200 * dimP β + 1 : ℕ) : ℝ) ≤ csampNu β * ((csampA1 β - 1 : ℕ) : ℝ) := by
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hc : (10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 / csampNu β ≤ (csampA1 β : ℝ) :=
    Nat.le_ceil _
  have hpos : 0 < (10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 / csampNu β := by positivity
  have h1 : 1 ≤ csampA1 β := by
    have : 0 < csampA1 β := Nat.ceil_pos.2 hpos
    omega
  refine ⟨h1, ?_⟩
  rw [Nat.cast_sub h1, Nat.cast_one]
  have h2 : (10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 ≤ csampNu β * csampA1 β := by
    rw [div_le_iff₀ hν] at hc; linarith
  have hd' : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
  push_cast
  nlinarith

/-- The exponent `A_2 = 1000 A_1 (s+1)` of the sampling weight satisfies `8 + 1/ν ≤ A_2`
(the hypothesis of `cnegT_affine_typeI`, `cnegT_affine_typeII`). -/
theorem cnegT_A2_ge (hP : IsPisot β) (hd : 2 ≤ dimP β) (s : ℕ) :
    8 + 1 / csampNu β ≤ (csmp3A2 β s : ℝ) := by
  obtain ⟨h1, h2⟩ := cnegT_A1_facts hP hd
  have hν := csep_nu_pos hP hd
  rw [Nat.cast_sub h1, Nat.cast_one] at h2
  have hd1 : (1 : ℝ) ≤ ((200 * dimP β + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 200 * dimP β + 1 by omega)
  have hA : 1 / csampNu β ≤ (csampA1 β : ℝ) - 1 := by
    rw [div_le_iff₀ hν]; linarith
  have hs : (1 : ℝ) ≤ (s : ℝ) + 1 := by have : (0 : ℝ) ≤ s := Nat.cast_nonneg _; linarith
  have hA0 : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
  have hν' : 0 < 1 / csampNu β := one_div_pos.mpr hν
  have e : (csmp3A2 β s : ℝ) = 1000 * (csampA1 β : ℝ) * ((s : ℝ) + 1) := by
    simp only [csmp3A2]; push_cast; ring
  rw [e]
  nlinarith

/-- Paper: c:pisot-separation, case (B), part 1: the rows `k w_{-(rW − u_0)}`,
`r ∈ [A_1, H_-)`, `0 < |k| ≤ Q^{200d}`, are nonzero. -/
theorem cnegT_sep_part1 (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ r ∈ cnegNegSet β ε N, ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
      (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
        k ᵥ* cnegW β (csampM0 β ε N) (r * csampW β ε N - csampU0 β ε N) ≠ 0 := by
  obtain ⟨L, hL, hLint⟩ := csep_xi_integral (β := β)
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hM := cnegS_dualM_nonneg (β := β)
  obtain ⟨Wmin, hWmin⟩ := pow_unbounded_of_one_lt (|(L : ℝ)| * cnegSDualM β) hβ1
  obtain ⟨N₀, -, hpow⟩ := csmp3_pow_facts hP hε Wmin
  obtain ⟨hA1, hA1ν⟩ := cnegT_A1_facts hP hd
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  refine ⟨N₀, fun N hN r hr k hk hkQ => cnegT_row_ne_zero hP hd hL hLint _ _ hk ?_⟩
  obtain ⟨hWm, -, -⟩ := hpow N hN
  set W := csampW β ε N with hW
  set Q := csampQ β ε N with hQ
  have hrA : csampA1 β ≤ r := (Finset.mem_Ico.1 hr).1
  have hj : (csampA1 β - 1) * W ≤ r * W - csampU0 β ε N := by
    have e1 : csampA1 β * W ≤ r * W := Nat.mul_le_mul_right _ hrA
    have e2 : csampU0 β ε N ≤ W := Nat.div_le_self _ _
    have e3 : (csampA1 β - 1) * W = csampA1 β * W - W := by rw [Nat.sub_mul, one_mul]
    omega
  have hρj : csampRho β ^ (r * W - csampU0 β ε N) ≤ csampRho β ^ ((csampA1 β - 1) * W) :=
    pow_le_pow_of_le_one hρ0.le hρ1.le hj
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hρβ : csampRho β ^ ((csampA1 β - 1) * W) * β ^ ((200 * dimP β + 1) * W) ≤ 1 := by
    refine csep_rho_beta_le_one hP hd ?_
    rw [Nat.cast_mul, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_right hA1ν hW0
    linarith
  have hQ0 : 0 < Q := pow_pos hβ0 _
  have hQpow : β ^ ((200 * dimP β + 1) * W) = Q ^ (200 * dimP β) * Q := by
    rw [pow_mul', pow_succ]; rfl
  have hρ' : csampRho β ^ (r * W - csampU0 β ε N) ≤ 1 / (Q ^ (200 * dimP β) * Q) := by
    rw [le_div_iff₀ (by positivity)]
    calc csampRho β ^ (r * W - csampU0 β ε N) * (Q ^ (200 * dimP β) * Q)
        ≤ csampRho β ^ ((csampA1 β - 1) * W) * (Q ^ (200 * dimP β) * Q) :=
          mul_le_mul_of_nonneg_right hρj (by positivity)
      _ = csampRho β ^ ((csampA1 β - 1) * W) * β ^ ((200 * dimP β + 1) * W) := by rw [hQpow]
      _ ≤ 1 := hρβ
  have hQbig : |(L : ℝ)| * cnegSDualM β < Q := lt_of_lt_of_le hWmin (pow_le_pow_right₀ hβ1.le hWm)
  calc |(L : ℝ)| * (‖k‖ * cnegSDualM β * csampRho β ^ (r * W - csampU0 β ε N))
      ≤ |(L : ℝ)| * (Q ^ (200 * dimP β) * cnegSDualM β * (1 / (Q ^ (200 * dimP β) * Q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hkQ hM) hρ'
          (pow_nonneg hρ0.le _) (mul_nonneg (by positivity) hM)) (abs_nonneg _)
    _ = |(L : ℝ)| * cnegSDualM β / Q := by field_simp
    _ < 1 := by rw [div_lt_one hQ0]; exact hQbig

/-!
# Case (B) sampling: separation at the negative heights, part 2 (statement)

Paper, `c:pisot-separation` (2) in case (B): for the negative discarded windows
`r ∈ [A_1, H_-)`, `j = rW − u_0`, the mixed rows `k w_{-j} + ℓ w_{R_*}` with `k` in the
anisotropic range and `0 < |ℓ| ≤ Q^{η_*}` are nonzero. These rows are the rows of the second
slope test of case (B) (`CNegSlopeTests`), whose nonvanishing the paper derives from
Lemma `c:small-coefficients` (comparison of two nonphysical embeddings for `d ≥ 3`, of the
physical and a nonphysical one for `d = 2`, `N_β > 1`), using upper and lower bounds of
absolute logarithmic heights in the Galois closure.

Part 2 is proved in `PisotNumeration/CNegHMain.lean`. This file contains

* `cnegT_mixed_row_eq_zero_iff`: the mixed row vanishes iff
  `β^j ξ(k) + β^{-R} ξ(ℓ) ∈ ℚ` (the algebraic content of part 2);
* `CNegSepTwoAtScale`, `CNegSepTwoStatement`: part 2 at one scale and for small `ε`, large
  `N` (used in the slope tests of case (B));
* `CNegSepTwoFromSmallCoefficients`: the implication `c:small-coefficients ⇒ part 2` proved
  in the paper with the height estimates described above (`cnegSepTwo_holds`).
-/

section
open GelfondSarnak.Pisot Matrix

theorem cnegT_calgXi_add (a b : Fin (dimP β) → ℤ) :
    calgXi β (a + b) = calgXi β a + calgXi β b := by
  simp only [calgXi, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- The mixed row `k w_{-j} + ℓ w_R` (`R ≤ M₀`) vanishes iff `β^j ξ(k) + β^{-R} ξ(ℓ) ∈ ℚ`. -/
theorem cnegT_mixed_row_eq_zero_iff (hβ0 : β ≠ 0) {M₀ R : ℕ} (hR : R ≤ M₀) (j : ℕ)
    (k ℓ : Fin (dimP β) → ℤ) :
    k ᵥ* cnegW β M₀ j + ℓ ᵥ* calgW (1 : Fld β) M₀ R = 0 ↔
      ∃ q : ℚ, gen β ^ j * calgXi β k + (gen β)⁻¹ ^ R * calgXi β ℓ =
        algebraMap ℚ (Fld β) q := by
  have hNpos : (0 : ℤ) < (calgNβ β : ℤ) := by exact_mod_cast calgNβ_pos hβ0
  have hN : ((calgNβ β : ℤ) ^ (M₀ - R)) ≠ 0 := pow_ne_zero _ hNpos.ne'
  have hNR : ((calgNβ β : Fld β) ^ R) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hNpos.ne')
  have hg : gen β ≠ 0 := fun h => hβ0 (by rw [← coe_gen β, h]; rfl)
  set m : Fin (dimP β) → ℤ := ((calgNβ β : ℤ) ^ R) • (k ᵥ* calgA β ^ j) +
    ℓ ᵥ* calgAinvN β ^ R with hm
  have hrow : k ᵥ* cnegW β M₀ j + ℓ ᵥ* calgW (1 : Fld β) M₀ R =
      ((calgNβ β : ℤ) ^ (M₀ - R)) • (m ᵥ* calgB (1 : Fld β)) := by
    rw [cnegW, calgW, Matrix.vecMul_smul, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, hm, Matrix.add_vecMul, Matrix.smul_vecMul, smul_add, smul_smul,
      ← pow_add, Nat.sub_add_cancel hR]
  have hxi : calgXi β m = (calgNβ β : Fld β) ^ R *
      (gen β ^ j * calgXi β k + (gen β)⁻¹ ^ R * calgXi β ℓ) := by
    rw [hm, cnegT_calgXi_add, calgXi_smul, calgXi_vecMul_pow, calgXi_vecMul_AinvN_pow hβ0,
      mul_pow]
    push_cast
    ring
  rw [hrow, smul_eq_zero, or_iff_right hN, calg_rowB_eq_zero_iff, div_one, hxi]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q / (calgNβ β : ℚ) ^ R, ?_⟩
    rw [map_div₀, map_pow, map_natCast, ← hq]
    field_simp
  · rintro ⟨q, hq⟩
    refine ⟨(calgNβ β : ℚ) ^ R * q, ?_⟩
    rw [hq, map_mul, map_pow, map_natCast]

variable (β)

/-- Paper: c:pisot-separation, case (B), part 2, at one scale `(ε, N)`: for every negative
discarded window `r ∈ [A_1, H_-)` (read at `j = rW − u_0`), every `k` in the anisotropic range
and every `0 < |ℓ| ≤ Q^{η_*}`, the mixed row `k w_{-j} + ℓ w_{R_*}` is nonzero. -/
def CNegSepTwoAtScale (ε N : ℝ) : Prop :=
  ∀ r ∈ cnegNegSet β ε N, ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
    ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
      k ᵥ* cnegW β (csampM0 β ε N) (r * csampW β ε N - csampU0 β ε N) +
        ℓ ᵥ* calgW (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N) ≠ 0

variable {β}

/-- Paper: c:pisot-separation, case (B), part 2: for every nonintegral Pisot number of case
(B) (`d ≥ 3` or `N_β > 1`), for small `ε` and large `N`. -/
def CNegSepTwoStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CNegSepTwoAtScale β ε N

/-- Paper: c:small-coefficients implies part 2 of c:pisot-separation in case (B). Proved as
`cnegSepTwo_holds` in `PisotNumeration/CNegHMain.lean`. -/
def CNegSepTwoFromSmallCoefficients : Prop :=
  CSmallCoefficientsSum → CNegSepTwoStatement

end

/-!
# Case (B) sampling: the negative slope tests from finitely many forms

Paper, the slope tests of case (B) (`CNegSlopeTests`): the rows `k w_{-j}` of the negative
discarded windows (`j = rW − u_0`, `r ∈ [A_1, H_-)`, `0 < |k| ≤ Q^{200d}`) and the mixed rows
`k w_{-j} v_i + ℓ w_{R_*} v_g` (`k` in the anisotropic range, `0 < |ℓ| ≤ Q^{η_*}`).

As in case (P) (`csep_slopeTests_of_forms`), all tested rows are among finitely many nonzero
forms `cnegTSlopeForms`, provided the rows are nonzero: part 1 (`cnegT_sep_part1`), part 1 of
case (P) at the height `R_*` (`CSepAtScale`), and part 2 of case (B) (`CNegSepTwoAtScale`,
see `cnegSepTwo_holds` in `PisotNumeration/CNegHMain.lean`).
-/

section
open GelfondSarnak.Pisot Matrix

section Forms

variable (sh : CSampLocalShape β) (ε N : ℝ)

/-- The candidate forms of the two families of negative slope tests. -/
def cnegTSlopeCand : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  ((Finset.univ ×ˢ (cnegNegSet β ε N ×ˢ csepBox (dimP β) (csepBq β ε N))).image
      fun p : Fin sh.ng × (ℕ × (Fin (dimP β) → ℤ)) =>
        (Pi.single p.1 (p.2.2 ᵥ* cnegW β (csampM0 β ε N)
          (p.2.1 * csampW β ε N - csampU0 β ε N)) : Fin sh.ng → Fin (dimP β - 1) → ℤ)) ∪
  ((Finset.univ ×ˢ (cnegNegSet β ε N ×ˢ
      (csepBox (dimP β) (csepBq β ε N) ×ˢ csepBox (dimP β) (csepBq β ε N)))).image
      fun p : Fin sh.ng × (ℕ × ((Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ))) =>
        (Pi.single p.1 (p.2.2.1 ᵥ* cnegW β (csampM0 β ε N)
            (p.2.1 * csampW β ε N - csampU0 β ε N)) +
          Pi.single sh.g₀ (p.2.2.2 ᵥ* calgW (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N)) :
          Fin sh.ng → Fin (dimP β - 1) → ℤ))

/-- The nonzero negative slope-test forms. -/
def cnegTSlopeForms : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  (cnegTSlopeCand sh ε N).filter (· ≠ 0)

end Forms

/-- Paper: the slope tests of case (B) follow from finitely many nonzero forms, at a scale
where parts 1 and 2 of `c:pisot-separation` (case (B)), part 1 of case (P) at `R_*` and the
size of the anisotropic range hold. -/
theorem cnegT_slopeTests_of_forms (hP : IsPisot β) (sh : CSampLocalShape β) {ε N : ℝ}
    (h1 : ∀ r ∈ cnegNegSet β ε N, ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
      (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
        k ᵥ* cnegW β (csampM0 β ε N) (r * csampW β ε N - csampU0 β ε N) ≠ 0)
    (h2 : CNegSepTwoAtScale β ε N)
    (hRs : ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
      ℓ ᵥ* calgW (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N) ≠ 0)
    (hsz : ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k → (‖k‖ : ℝ) ≤ csampQ β ε N ^ 2)
    (hF : 200 * dimP β ≤ csampF1 β) (hF2 : 2 ≤ csampF1 β)
    (hη1 : csampEtaStar β ≤ 1) (D : CSampLocalDatum sh)
    (hD : ∀ f ∈ cnegTSlopeForms sh ε N,
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ distZ (csepFormVal f D.vel)) :
    CNegSlopeTests sh ε N D := by
  have hβ1 : 1 ≤ β := hP.2.1.le
  set Q := csampQ β ε N with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ1
  have hQF : ∀ n : ℕ, n ≤ csampF1 β → Q ^ n ≤ Q ^ csampF1 β := fun n hn =>
    pow_le_pow_right₀ hQ1 hn
  have hηF : Q ^ csampEtaStar β ≤ Q ^ csampF1 β := by
    calc Q ^ csampEtaStar β ≤ Q ^ ((1 : ℕ) : ℝ) :=
          csep_rpow_mono hQ1 (by push_cast; exact hη1)
      _ = Q ^ 1 := Real.rpow_natCast Q 1
      _ ≤ Q ^ csampF1 β := hQF 1 (by omega)
  have hηd : Q ^ csampEtaStar β ≤ Q ^ (200 * dimP β) := by
    calc Q ^ csampEtaStar β ≤ Q ^ ((1 : ℕ) : ℝ) :=
          csep_rpow_mono hQ1 (by push_cast; exact hη1)
      _ = Q ^ 1 := Real.rpow_natCast Q 1
      _ ≤ Q ^ (200 * dimP β) := pow_le_pow_right₀ hQ1 (by have := calg_dimP_pos (β := β); omega)
  have hbox : ∀ {n : ℕ} {k : Fin n → ℤ}, (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      k ∈ csepBox n (csepBq β ε N) := fun h => csep_mem_box_of_norm h
  have hmem : ∀ f, f ∈ cnegTSlopeCand sh ε N → f ≠ 0 → f ∈ cnegTSlopeForms sh ε N :=
    fun f hf h0 => Finset.mem_filter.2 ⟨hf, h0⟩
  refine ⟨?_, ?_⟩
  · intro i r hr k hk hkQ
    have hne := h1 r hr k hk hkQ
    have := hD (Pi.single i (k ᵥ* cnegW β (csampM0 β ε N) (r * csampW β ε N - csampU0 β ε N)))
      (hmem _ (by
        refine Finset.mem_union_left _ (Finset.mem_image.2 ?_)
        exact ⟨(i, r, k), Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_product.2 ⟨hr, hbox (hkQ.trans (hQF _ hF))⟩⟩, rfl⟩)
        (csep_single_ne_zero _ hne))
    rwa [csep_formVal_single] at this
  · intro i r hr k hk ℓ hℓ hℓQ
    have hkQ := hsz k hk
    set u := k ᵥ* cnegW β (csampM0 β ε N) (r * csampW β ε N - csampU0 β ε N)
    set u' := ℓ ᵥ* calgW (1 : Fld β) (csampM0 β ε N) (csampRstar β ε N)
    have hu'0 : u' ≠ 0 := hRs ℓ hℓ (hℓQ.trans hηd)
    have hne : (Pi.single i u + Pi.single sh.g₀ u' : Fin sh.ng → Fin (dimP β - 1) → ℤ) ≠ 0 := by
      by_cases hig : i = sh.g₀
      · subst hig
        rw [← Pi.single_add]
        exact csep_single_ne_zero _ (h2 r hr k hk ℓ hℓ hℓQ)
      · exact csep_pair_ne_zero hig u hu'0
    have := hD _ (hmem _ (by
        refine Finset.mem_union_right _ (Finset.mem_image.2 ?_)
        exact ⟨(i, r, k, ℓ), Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_product.2 ⟨hr, Finset.mem_product.2
            ⟨hbox (hkQ.trans (hQF 2 hF2)), hbox (hℓQ.trans hηF)⟩⟩⟩, rfl⟩) hne)
    rwa [csep_formVal_add, csep_formVal_single, csep_formVal_single] at this

end

end GelfondSarnak.PisotNumeration
