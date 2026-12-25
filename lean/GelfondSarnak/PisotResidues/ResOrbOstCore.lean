import GelfondSarnak.PisotResidues.ResOrbOstSmooth
import GelfondSarnak.PisotNumeration.COstRResid
import GelfondSarnak.PisotNumeration.CFOrbConst

/-!
# Theorem `c:residue-orbits`, Ostrowski branch: the cylinder character on a block

Paper, proof of Theorem `c:residue-orbits` (Ostrowski digits). For `v = P(n) + b` and
`θ_j ∈ m^{-1}ℤ` the character `e(∑_{j<h} θ_j z(v+j))` factors as `e(θ z(v))` times the correction
`C(u) = e(∑_j θ_j (z(u+j) − z(u)))` of the prefix rank `u` of `v`, off the bad prefixes. The bad
inputs are counted with the smoothing of their indicator on the circle; the remaining sum is
smoothed:

* `roo_bad_count`: the number of `n ≤ N` whose prefix is bad is
  `≤ 6|Bad| N/q_L + 2(c_H H^{-6} N + 10 (K+1)² M_U)`;
* `roo_caseA`: if `d_α θ ∉ ℤ`: `e(θz(v))` stays in the weight, every mode is a twisted
  Ostrowski character sum (bounded by `M_C`);
* `roo_caseB`: if `d_α θ ∈ ℤ`: (c:ostrowski-residue-identity) reads `e(θz(v))` from the circle
  variable `{αv/d_α}` on each class `n mod s!d_α`; every mode is a polynomial twist (bounded by
  `M_G`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Targets Finset
open scoped ComplexConjugate

variable {a : ℕ → ℕ} {A : ℕ}

theorem roo_eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  rw [eR_eq_e, eR_eq_e, eR_eq_e, GelfondSarnak.e_add]

theorem roo_eR_int (k : ℤ) : eR (k : ℝ) = 1 := by rw [eR_eq_e, GelfondSarnak.e_intCast]

theorem roo_conj_eR (x : ℝ) : conj (eR x) = eR (-x) := by
  rw [eR_eq_e, eR_eq_e, GelfondSarnak.e_neg]

/-! ### The data of the circle variable -/

/-- `v(n) = b + P(n)`. -/
def rooV (P : Polynomial ℚ) (b n : ℕ) : ℕ := b + (intEval P n).toNat

/-- The integer row coefficients `a_l = rowCoeff P 0 (l+1)`. -/
def rooA (P : Polynomial ℚ) : Fin P.natDegree → ℤ := fun l => rowCoeff P 0 ((l : ℕ) + 1)

/-- The offset `αV(0)/D = α(P(0) + b)/D`. -/
def rooBeta (a : ℕ → ℕ) (P : Polynomial ℚ) (b D : ℕ) : ℝ :=
  alpha a * (((intEval P 0 : ℤ) : ℝ) + b) / D

/-- The circle variable `{αv(n)/D}`. -/
def rooYD (a : ℕ → ℕ) (P : Polynomial ℚ) (b D n : ℕ) : ℝ :=
  rooY (alpha a) (rooBeta a P b D) (rooA P) (P.natDegree.factorial * D) n

theorem roo_v_cast {P : Polynomial ℚ} (b n : ℕ) (hn : 0 ≤ intEval P n) :
    ((rooV P b n : ℕ) : ℝ) = b + ((intEval P n : ℤ) : ℝ) := by
  have h : (((intEval P n).toNat : ℕ) : ℝ) = ((intEval P n : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  unfold rooV
  push_cast
  rw [h]

theorem roo_y_eq {P : Polynomial ℚ} (hPi : IntegerValued P) {D : ℕ} (hD : 0 < D) (b n : ℕ)
    (hn : 0 ≤ intEval P n) :
    rooYD a P b D n = Int.fract (alpha a * (rooV P b n : ℝ) / D) := by
  unfold rooYD rooY
  congr 1
  have hid := costr_poly_identity P hPi 0 n
  simp only [Nat.add_zero] at hid
  have hBR : (0 : ℝ) < (P.natDegree.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hsum : ∑ l : Fin P.natDegree, ((rooA P l : ℤ) : ℝ) *
      (alpha a * (n : ℝ) ^ ((l : ℕ) + 1) / ((P.natDegree.factorial * D : ℕ) : ℝ)) =
      alpha a / (((P.natDegree.factorial : ℕ) : ℝ) * D) *
        ∑ l : Fin P.natDegree, ((rowCoeff P 0 (l + 1) : ℤ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [rooA]
    push_cast
    ring
  rw [hsum, ← hid, roo_v_cast b n hn, rooBeta]
  field_simp
  ring

/-- `cellIndex_L(D y_D(n))` is the prefix rank of `v(n)`. -/
theorem roo_cell_y (hb : Bounded a A) {P : Polynomial ℚ} (hPi : IntegerValued P) (L : ℕ)
    {D : ℕ} (hD : 0 < D) (b n : ℕ) (hn : 0 ≤ intEval P n) :
    cellIndex a L ((D : ℝ) * rooYD a P b D n) = prefixVal a L (rooV P b n) := by
  rw [roo_y_eq hPi hD b n hn]
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have : (D : ℝ) * Int.fract (alpha a * (rooV P b n : ℝ) / D) =
      alpha a * (rooV P b n : ℝ) + ((-(D * ⌊alpha a * (rooV P b n : ℝ) / D⌋) : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; field_simp; ring
  rw [this, roo_cellIndex_add_int hb, roo_cellIndex_alpha hb]

/-! ### The correction factor -/

/-- The correction `C(u) = e(∑_j θ_j (z(u+j) − z(u)))`. -/
def rooCorr (a : ℕ → ℕ) {h : ℕ} (θ : Fin h → ℝ) (u : ℕ) : ℂ :=
  eR (∑ i, θ i * ((z a (u + i) : ℝ) - z a u))

theorem roo_corr_norm (a : ℕ → ℕ) {h : ℕ} (θ : Fin h → ℝ) (u : ℕ) : ‖rooCorr a θ u‖ = 1 :=
  cchar_norm_eR _

/-- Paper: c:residue-orbits (proof): on a good prefix the character factors as `e(θz(v))`
times the correction of the prefix. -/
theorem roo_char_split (hb : Bounded a A) {L h v : ℕ} (hL : 1 ≤ L) (θ : Fin h → ℝ)
    (hg : rooGood a L h (prefixVal a L v)) :
    eR (∑ i, θ i * (z a (v + i) : ℝ)) =
      eR ((∑ i, θ i) * (z a v : ℝ)) * rooCorr a θ (prefixVal a L v) := by
  rw [rooCorr, ← roo_eR_add]
  congr 1
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h1 := roo_digit_shift hb hL hg i.2
  have h2 : ((z a (v + i) : ℤ) : ℝ) - ((z a v : ℤ) : ℝ) =
      ((z a (prefixVal a L v + i) : ℤ) : ℝ) - ((z a (prefixVal a L v) : ℤ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h2
  rw [← mul_add]
  congr 1
  linarith

/-! ### Splitting off the bad inputs -/

theorem roo_split (I : Finset ℕ) (good : ℕ → Prop) [DecidablePred good] (G G' : ℕ → ℂ)
    (hG : ∀ n ∈ I, ‖G n‖ ≤ 1) (hgood : ∀ n ∈ I, good n → G n = G' n)
    (hbad : ∀ n ∈ I, ¬ good n → G' n = 0) :
    ‖∑ n ∈ I, G n - ∑ n ∈ I, G' n‖ ≤ ((I.filter fun n => ¬ good n).card : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  have h : ∑ n ∈ I, (G n - G' n) = ∑ n ∈ I.filter (fun n => ¬ good n), G n := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun n hn => ?_
    by_cases hg : good n
    · simp [hgood n hn hg, hg]
    · simp [hbad n hn hg, hg]
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ I.filter (fun n => ¬ good n), ‖G n‖ ≤ ∑ _n ∈ I.filter (fun n => ¬ good n), (1 : ℝ) :=
        sum_le_sum fun n hn => hG n (mem_filter.1 hn).1
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-! ### Counting the bad inputs -/

open Classical in
/-- The number of `n ≤ N` whose prefix rank is bad. -/
def rooBadN (a : ℕ → ℕ) (L h : ℕ) (P : Polynomial ℚ) (b N : ℕ) : ℕ :=
  ((Icc 1 N).filter fun n => ¬ rooGood a L h (prefixVal a L (rooV P b n))).card

open Classical in
/-- Paper: c:residue-orbits (proof): the inputs with a bad prefix, counted with the smoothing of
the indicator of the bad cells (Haar measure `O(|Bad|/q_L)`). -/
theorem roo_bad_count (hb : Bounded a A) {P : Polynomial ℚ} (hPi : IntegerValued P)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ intEval P n) {L : ℕ} (h b N : ℕ) {H : ℝ} (hH : 2 ≤ H)
    (hcnt : (((q a L * 1 : ℕ) : ℝ) + 1) * 7 ≤ H) {MU : ℝ} (hMU0 : 0 ≤ MU)
    (hMU : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
      ‖∑ n ∈ Icc 1 N, eR ((rooPoly (alpha a) (rooBeta a P b 1) (rooA P)
        (P.natDegree.factorial * 1) κ).eval (n : ℝ))‖ ≤ MU) :
    (rooBadN a L h P b N : ℝ) ≤
      6 * (rooBad a L h).card / q a L * N +
        2 * (cfOrbCH 1 * (H ^ 6)⁻¹ * N + 5 * ((((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (MU + MU))) := by
  set fb : (Fin 1 → ℝ) → ℂ := fun t => if cellIndex a L (t 0) ∈ rooBad a L h then 1 else 0
    with hfb
  have hf1 : ∀ t, ‖fb t‖ ≤ 1 := fun t => by
    simp only [hfb]; split_ifs <;> simp
  obtain ⟨F, hFc, hF0, hF⟩ := roo_cell_piecewise hb L (d := 1) one_pos
  have hpw : CTermPiecewise fb H := by
    refine ⟨F, hFc.trans hcnt, hF0, fun t ht t' ht' hs => ?_⟩
    have := hF t ht t' ht' hs
    simp only [Nat.cast_one, one_mul] at this
    simp only [hfb, this]
  have key := roo_smooth hH (alpha a) (rooBeta a P b 1) (rooA P) (P.natDegree.factorial * 1)
    hf1 hpw (Icc 1 N) (fun _ => 1) (fun _ => by simp) hMU0 hMU0
    (fun κ h1 h2 => by simpa only [one_mul] using hMU κ h1 h2)
    (fun κ h1 h2 => by simpa only [map_one, one_mul] using hMU κ h1 h2) hMU
  have hval : ∀ n ∈ Icc 1 N, fb (fun _ => rooY (alpha a) (rooBeta a P b 1) (rooA P)
      (P.natDegree.factorial * 1) n) =
      if ¬ rooGood a L h (prefixVal a L (rooV P b n)) then 1 else 0 := by
    intro n hn
    have hn1 := (mem_Icc.1 hn).1
    have hc := roo_cell_y hb hPi L one_pos b n (hnn n hn1)
    simp only [Nat.cast_one, one_mul, rooYD] at hc
    simp only [hfb, hc, rooBad, mem_filter, mem_range, cost_prefixVal_lt hb, true_and]
  have hsum : ∑ n ∈ Icc 1 N, (1 : ℂ) * fb (fun _ => rooY (alpha a) (rooBeta a P b 1) (rooA P)
      (P.natDegree.factorial * 1) n) =
      (((Icc 1 N).filter fun n => ¬ rooGood a L h (prefixVal a L (rooV P b n))).card : ℂ) := by
    rw [Finset.natCast_card_filter]
    exact sum_congr rfl fun n hn => by rw [one_mul, hval n hn]
  rw [hsum] at key
  unfold rooBadN
  have hN : ∑ _n ∈ Icc 1 N, (1 : ℂ) = (N : ℂ) := by simp
  rw [hN] at key
  have hcardI : ((Icc 1 N).card : ℝ) = N := by simp
  rw [hcardI] at key
  have hH := roo_haar_bad hb L h
  have h1 := norm_sub_norm_le
    ((((Icc 1 N).filter fun n => ¬ rooGood a L h (prefixVal a L (rooV P b n))).card : ℂ))
    (cTermHaar fb * (N : ℂ))
  rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast] at h1
  have h2 : ‖cTermHaar fb‖ * (N : ℝ) ≤ 6 * (rooBad a L h).card / q a L * N :=
    mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _)
  linarith

/-! ### Sums over a progression cut -/

theorem roo_sum_cut (N : ℕ) (cut : ProgressionCut) (g : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, (if n ∈ cut.indices N then g n else 0) = ∑ n ∈ cut.indices N, g n := by
  rw [Finset.sum_ite_mem]
  congr 1
  refine Finset.inter_eq_right.2 ?_
  unfold ProgressionCut.indices
  exact filter_subset _ _

theorem roo_weight_norm {u : ArithmeticWeight} (hu : u = .moebius ∨ u = .liouville) (n : ℕ)
    (x y : ℝ) : ‖(u.value n : ℂ) * eR x * eR y‖ ≤ 1 := by
  rw [norm_mul, norm_mul, cchar_norm_eR, cchar_norm_eR, mul_one, mul_one]
  exact cfOrb_signed_norm_le hu n

theorem roo_conj_weight (u : ArithmeticWeight) (n : ℕ) (x : ℝ) :
    conj ((u.value n : ℂ) * eR x) = (u.value n : ℂ) * eR (-x) := by
  rw [map_mul, Complex.conj_ofReal, roo_conj_eR]

/-! ### Case `d_α θ ∉ ℤ` -/

/-- Paper: c:residue-orbits (proof), Ostrowski digits, `d_α θ ∉ ℤ`: after removing the bad
inputs, the correction factor is smoothed on the circle variable `{αv(n)}`; every mode is a
twisted Ostrowski character sum `∑ u(n) e(Q(n) ± θ z(v(n)))` (bounded by `M_C`). -/
theorem roo_caseA (hb : Bounded a A) {P : Polynomial ℚ} (hPi : IntegerValued P)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ intEval P n) {L h : ℕ} (hL : 1 ≤ L) (θ : Fin h → ℝ)
    (b N kd : ℕ) {u : ArithmeticWeight} (hu : u = .moebius ∨ u = .liouville)
    (cut : ProgressionCut) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ kd) {H : ℝ} (hH : 2 ≤ H)
    (hcnt : (((q a L * 1 : ℕ) : ℝ) + 1) * 7 ≤ H) {MU MC : ℝ} (hMU0 : 0 ≤ MU) (hMC0 : 0 ≤ MC)
    (hMU : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
      ‖∑ n ∈ Icc 1 N, eR ((rooPoly (alpha a) (rooBeta a P b 1) (rooA P)
        (P.natDegree.factorial * 1) κ).eval (n : ℝ))‖ ≤ MU)
    (hMC : ∀ (Q : Polynomial ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) → Q.natDegree ≤ max kd P.natDegree →
      ‖∑ n ∈ cut.indices N, (u.value n : ℂ) *
        eR (Q.eval (n : ℝ) + σ * (∑ i, θ i) * (z a (rooV P b n) : ℝ))‖ ≤ MC) :
    ‖∑ n ∈ cut.indices N, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        eR (∑ i, θ i * (z a (rooV P b n + i) : ℝ))‖ ≤
      (rooBadN a L h P b N : ℝ) +
        2 * (cfOrbCH 1 * (H ^ 6)⁻¹ * N + 5 * ((((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (MC + MU))) +
        MC := by
  classical
  set θs := ∑ i, θ i with hθs
  set y₁ := fun n : ℕ => rooY (alpha a) (rooBeta a P b 1) (rooA P) (P.natDegree.factorial * 1) n
    with hy₁
  set Gf : ℕ → ℂ := fun n => if n ∈ cut.indices N then
    (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * eR (∑ i, θ i * (z a (rooV P b n + i) : ℝ)) else 0
    with hGf
  set W : ℕ → ℂ := fun n => if n ∈ cut.indices N then
    (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * eR (θs * (z a (rooV P b n) : ℝ)) else 0 with hW
  set fA : (Fin 1 → ℝ) → ℂ := fun t =>
    if rooGood a L h (cellIndex a L (t 0)) then rooCorr a θ (cellIndex a L (t 0)) else 0 with hfA
  set G' : ℕ → ℂ := fun n => W n * fA (fun _ => y₁ n) with hG'
  have hcell : ∀ n ∈ Icc 1 N, cellIndex a L (y₁ n) = prefixVal a L (rooV P b n) := by
    intro n hn
    have hc := roo_cell_y hb hPi L one_pos b n (hnn n (mem_Icc.1 hn).1)
    simp only [Nat.cast_one, one_mul, rooYD] at hc
    exact hc
  have hsplit := roo_split (Icc 1 N) (fun n => rooGood a L h (prefixVal a L (rooV P b n))) Gf G'
    (fun n _ => by
      simp only [hGf]; split_ifs
      · exact roo_weight_norm hu n _ _
      · simp)
    (fun n hn hg => by
      simp only [hGf, hG', hW, hfA, hcell n hn, hg, ↓reduceIte]
      split_ifs
      · rw [roo_char_split hb hL θ hg]; ring
      · simp)
    (fun n hn hg => by
      simp only [hG', hfA, hcell n hn]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hg), mul_zero])
  have hGsum : ∑ n ∈ Icc 1 N, Gf n = ∑ n ∈ cut.indices N, (u.value n : ℂ) *
      eR (Q₀.eval (n : ℝ)) * eR (∑ i, θ i * (z a (rooV P b n + i) : ℝ)) := roo_sum_cut N cut _
  rw [hGsum] at hsplit
  have hbadN : (((Icc 1 N).filter fun n => ¬ rooGood a L h (prefixVal a L (rooV P b n))).card : ℝ)
      = rooBadN a L h P b N := by
    unfold rooBadN
    congr 2
  rw [hbadN] at hsplit
  -- the smoothing
  have hf1 : ∀ t, ‖fA t‖ ≤ 1 := fun t => by
    simp only [hfA]; split_ifs
    · rw [roo_corr_norm]
    · simp
  obtain ⟨F, hFc, hF0, hF⟩ := roo_cell_piecewise hb L (d := 1) one_pos
  have hpw : CTermPiecewise fA H := by
    refine ⟨F, hFc.trans hcnt, hF0, fun t ht t' ht' hs => ?_⟩
    have := hF t ht t' ht' hs
    simp only [Nat.cast_one, one_mul] at this
    simp only [hfA, this]
  have hWn : ∀ n, ‖W n‖ ≤ 1 := fun n => by
    simp only [hW]; split_ifs
    · exact roo_weight_norm hu n _ _
    · simp
  have hmodeW : ∀ (σ : ℝ) (Q : Polynomial ℝ), (σ = 1 ∨ σ = -1) →
      Q.natDegree ≤ max kd P.natDegree →
      ∑ n ∈ Icc 1 N, (if n ∈ cut.indices N then
        (u.value n : ℂ) * eR (Q.eval (n : ℝ) + σ * θs * (z a (rooV P b n) : ℝ)) else 0) =
      ∑ n ∈ cut.indices N, (u.value n : ℂ) *
        eR (Q.eval (n : ℝ) + σ * θs * (z a (rooV P b n) : ℝ)) :=
    fun σ Q _ _ => roo_sum_cut N cut _
  have hdegP : ∀ κ : ℤ, (rooPoly (alpha a) (rooBeta a P b 1) (rooA P)
      (P.natDegree.factorial * 1) κ).natDegree ≤ P.natDegree := fun κ => roo_poly_natDegree _ _ _ _ _
  have hM : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
      ‖∑ n ∈ Icc 1 N, W n * eR ((rooPoly (alpha a) (rooBeta a P b 1) (rooA P)
        (P.natDegree.factorial * 1) κ).eval (n : ℝ))‖ ≤ MC := by
    intro κ _ _
    set Q := Q₀ + rooPoly (alpha a) (rooBeta a P b 1) (rooA P) (P.natDegree.factorial * 1) κ
    have hQ : Q.natDegree ≤ max kd P.natDegree :=
      (Polynomial.natDegree_add_le _ _).trans (max_le_max hQ₀ (hdegP κ))
    have e1 : ∑ n ∈ Icc 1 N, W n * eR ((rooPoly (alpha a) (rooBeta a P b 1) (rooA P)
        (P.natDegree.factorial * 1) κ).eval (n : ℝ)) =
        ∑ n ∈ Icc 1 N, (if n ∈ cut.indices N then
          (u.value n : ℂ) * eR (Q.eval (n : ℝ) + 1 * θs * (z a (rooV P b n) : ℝ)) else 0) := by
      refine sum_congr rfl fun n _ => ?_
      simp only [hW]
      split_ifs
      · simp only [Q, Polynomial.eval_add, roo_eR_add, one_mul]; ring
      · simp
    rw [e1, hmodeW 1 Q (Or.inl rfl) hQ]
    exact hMC Q 1 (Or.inl rfl) hQ
  have hMc : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
      ‖∑ n ∈ Icc 1 N, conj (W n) * eR ((rooPoly (alpha a) (rooBeta a P b 1) (rooA P)
        (P.natDegree.factorial * 1) κ).eval (n : ℝ))‖ ≤ MC := by
    intro κ _ _
    set Q := -Q₀ + rooPoly (alpha a) (rooBeta a P b 1) (rooA P) (P.natDegree.factorial * 1) κ
    have hQ : Q.natDegree ≤ max kd P.natDegree :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le_max (by rw [Polynomial.natDegree_neg]; exact hQ₀) (hdegP κ))
    have e1 : ∑ n ∈ Icc 1 N, conj (W n) * eR ((rooPoly (alpha a) (rooBeta a P b 1) (rooA P)
        (P.natDegree.factorial * 1) κ).eval (n : ℝ)) =
        ∑ n ∈ Icc 1 N, (if n ∈ cut.indices N then
          (u.value n : ℂ) * eR (Q.eval (n : ℝ) + (-1) * θs * (z a (rooV P b n) : ℝ)) else 0) := by
      refine sum_congr rfl fun n _ => ?_
      simp only [hW]
      split_ifs
      · rw [map_mul, roo_conj_weight, roo_conj_eR]
        simp only [Q, Polynomial.eval_add, Polynomial.eval_neg, roo_eR_add]
        have : -(θs * (z a (rooV P b n) : ℝ)) = (-1) * θs * (z a (rooV P b n) : ℝ) := by ring
        rw [this]; ring
      · simp
    rw [e1, hmodeW (-1) Q (Or.inr rfl) hQ]
    exact hMC Q (-1) (Or.inr rfl) hQ
  have hsm := roo_smooth hH (alpha a) (rooBeta a P b 1) (rooA P) (P.natDegree.factorial * 1)
    hf1 hpw (Icc 1 N) W hWn hMC0 hMU0 hM hMc hMU
  have hcardI : ((Icc 1 N).card : ℝ) = N := by simp
  rw [hcardI] at hsm
  have hW0 : ‖∑ n ∈ Icc 1 N, W n‖ ≤ MC := by
    have e1 : ∑ n ∈ Icc 1 N, W n = ∑ n ∈ Icc 1 N, (if n ∈ cut.indices N then
        (u.value n : ℂ) * eR (Q₀.eval (n : ℝ) + 1 * θs * (z a (rooV P b n) : ℝ)) else 0) := by
      refine sum_congr rfl fun n _ => ?_
      simp only [hW]
      split_ifs
      · rw [roo_eR_add, one_mul]; ring
      · rfl
    rw [e1, hmodeW 1 Q₀ (Or.inl rfl) (hQ₀.trans (le_max_left _ _))]
    exact hMC Q₀ 1 (Or.inl rfl) (hQ₀.trans (le_max_left _ _))
  have hG'sum : ‖∑ n ∈ Icc 1 N, G' n‖ ≤
      2 * (cfOrbCH 1 * (H ^ 6)⁻¹ * N + 5 * ((((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (MC + MU))) + MC := by
    have h1 := norm_sub_norm_le (∑ n ∈ Icc 1 N, G' n) (cTermHaar fA * ∑ n ∈ Icc 1 N, W n)
    have h2 : ‖cTermHaar fA * ∑ n ∈ Icc 1 N, W n‖ ≤ MC := by
      rw [norm_mul]
      calc ‖cTermHaar fA‖ * ‖∑ n ∈ Icc 1 N, W n‖ ≤ 1 * MC :=
            mul_le_mul (cfOrb_haar_norm_le hf1) hW0 (norm_nonneg _) zero_le_one
        _ = MC := one_mul _
    have h3 : ‖∑ n ∈ Icc 1 N, G' n - cTermHaar fA * ∑ n ∈ Icc 1 N, W n‖ ≤
        2 * (cfOrbCH 1 * (H ^ 6)⁻¹ * N + 5 * ((((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (MC + MU))) := hsm
    linarith
  have h4 := norm_sub_norm_le (∑ n ∈ cut.indices N, (u.value n : ℂ) *
      eR (Q₀.eval (n : ℝ)) * eR (∑ i, θ i * (z a (rooV P b n + i) : ℝ))) (∑ n ∈ Icc 1 N, G' n)
  linarith

/-! ### Case `d_α θ ∈ ℤ` -/

/-- Paper: c:residue-orbits (proof), "Otherwise (c:ostrowski-residue-identity) reads the base
residue as a finite function of `αv/d_α` and `v mod d_α`": for `m ∣ d_α ∑ k_j` and
`n ≡ c (mod s!d_α)`, `e(θ z(v(n))) = e(θ G_{V(c)}({αv(n)/d_α}))`. -/
theorem roo_resid (hb : Bounded a A) {j₀ : ℕ} {r s : ℤ} (hc : ResChoice a (dAlpha a A) j₀ r s)
    {P : Polynomial ℚ} (hPi : IntegerValued P) (hper : ∀ x, Gres a (dAlpha a A) j₀ r s 0 (x + 1) =
      Gres a (dAlpha a A) j₀ r s 0 x)
    {m : ℕ} (hm : 1 ≤ m) {h : ℕ} (kk : Fin h → ℕ)
    (hres : (m : ℤ) ∣ (dAlpha a A : ℤ) * ∑ i, (kk i : ℤ)) (b n : ℕ) (hn : 0 ≤ intEval P n) :
    eR ((∑ i, (kk i : ℝ) / m) * (z a (rooV P b n) : ℝ)) =
      eR ((∑ i, (kk i : ℝ) / m) * (Gres a (dAlpha a A) j₀ r s
        (Vval P (fun _ => b) 0 (n % (P.natDegree.factorial * dAlpha a A) : ℕ))
        (rooYD a P b (dAlpha a A) n) : ℝ)) := by
  set d := dAlpha a A with hd
  have hd1 : 1 ≤ d := cost_dAlpha_pos hb
  have hV : 0 ≤ Vval P (fun _ => b) 0 (n : ℤ) := by
    rw [costr_Vval_nat, Nat.add_zero]; positivity
  have hpt := costr_pointwise hb hc P hPi (fun _ => b) 0 n _ rfl hV
  have hVn : (Vval P (fun _ => b) 0 (n : ℤ)).toNat = rooV P b n := by
    rw [costr_Vval_nat, Nat.add_zero, rooV]
    have h1 : ((intEval P n).toNat : ℤ) = intEval P n := Int.toNat_of_nonneg hn
    omega
  rw [hVn] at hpt
  have hGper' : ∀ (c : ℤ) (x : ℝ) (k : ℤ), Gres a (dAlpha a A) j₀ r s c (x + k) =
      Gres a (dAlpha a A) j₀ r s c x := by
    intro c x k
    rw [costr_gres_c, costr_gres_c (c := c) (x := x), costr_per_int hper]
  have harg : alpha a * Vval P (fun _ => b) 0 0 / dAlpha a A + ∑ l : Fin P.natDegree,
      (rowCoeff P 0 (l + 1) : ℝ) * costrParam (alpha a) P.natDegree
        (P.natDegree.factorial * dAlpha a A) n l =
      rooYD a P b (dAlpha a A) n + ((⌊rooBeta a P b (dAlpha a A) + ∑ l, (rooA P l : ℝ) *
        (alpha a * (n : ℝ) ^ ((l : ℕ) + 1) /
          ((P.natDegree.factorial * dAlpha a A : ℕ) : ℝ))⌋ -
        ∑ l : Fin P.natDegree, rowCoeff P 0 (l + 1) *
          ⌊alpha a * (n : ℝ) ^ ((l : ℕ) + 1) /
            ((P.natDegree.factorial * dAlpha a A : ℕ) : ℝ)⌋ : ℤ) : ℝ) := by
    have hV0 : Vval P (fun _ => b) 0 0 = intEval P 0 + b := by
      have := costr_Vval_nat P (fun _ => b) 0 0
      simpa using this
    simp only [rooYD, rooY, Int.fract, costrParam, rooBeta, rooA, hV0]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [harg, hGper'] at hpt
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.1 hpt.symm)
  obtain ⟨w, hw⟩ := hres
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hsplit : (∑ i, (kk i : ℝ) / m) * (z a (rooV P b n) : ℝ) =
      (∑ i, (kk i : ℝ) / m) * (Gres a (dAlpha a A) j₀ r s
        (Vval P (fun _ => b) 0 (n % (P.natDegree.factorial * dAlpha a A) : ℕ))
        (rooYD a P b (dAlpha a A) n) : ℝ) + ((w * t : ℤ) : ℝ) := by
    have h1 : ((z a (rooV P b n) : ℤ) : ℝ) - (Gres a (dAlpha a A) j₀ r s
        (Vval P (fun _ => b) 0 (n % (P.natDegree.factorial * dAlpha a A) : ℕ))
        (rooYD a P b (dAlpha a A) n) : ℝ) = (dAlpha a A : ℝ) * t := by
      exact_mod_cast ht
    have h2 : (dAlpha a A : ℝ) * ∑ i, (kk i : ℝ) = m * w := by exact_mod_cast hw
    rw [← Finset.sum_div]
    push_cast at h1 ⊢
    field_simp
    linear_combination (∑ i, (kk i : ℝ)) * h1 + (t : ℝ) * h2
  rw [hsplit, roo_eR_add, roo_eR_int, mul_one]

open Classical in
/-- Paper: c:residue-orbits (proof), Ostrowski digits, `d_α θ ∈ ℤ`: the character is read on
the circle variable `{αv(n)/d_α}` class by class modulo `s!d_α`; every smoothed mode is a
polynomial twist on a class intersected with the cut (bounded by `M_G`). -/
theorem roo_caseB (hb : Bounded a A) {j₀ : ℕ} {r s : ℤ} (hc : ResChoice a (dAlpha a A) j₀ r s)
    {P : Polynomial ℚ} (hPi : IntegerValued P) (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ intEval P n)
    (hper : ∀ x, Gres a (dAlpha a A) j₀ r s 0 (x + 1) = Gres a (dAlpha a A) j₀ r s 0 x)
    (Fb : Finset ℝ) (hFb : ∀ x y, 0 ≤ x → x ≤ y → y < 1 → (∀ b ∈ Fb, ¬ (x < b ∧ b ≤ y)) →
      Gres a (dAlpha a A) j₀ r s 0 x = Gres a (dAlpha a A) j₀ r s 0 y)
    {L h : ℕ} (hL : 1 ≤ L) {m : ℕ} (hm : 1 ≤ m) (kk : Fin h → ℕ)
    (hres : (m : ℤ) ∣ (dAlpha a A : ℤ) * ∑ i, (kk i : ℤ))
    (b N kd : ℕ) {u : ArithmeticWeight} (hu : u = .moebius ∨ u = .liouville)
    (cut : ProgressionCut) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ kd) {H : ℝ} (hH : 2 ≤ H)
    (hcnt : (((q a L * dAlpha a A : ℕ) : ℝ) + 1) * 7 + ((Fb.card : ℝ) + 1) * 7 ≤ H)
    {MU MG : ℝ} (hMU0 : 0 ≤ MU) (hMG0 : 0 ≤ MG)
    (hMU : ∀ c < P.natDegree.factorial * dAlpha a A, ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
      ‖∑ n ∈ (Icc 1 N).filter (fun n => n % (P.natDegree.factorial * dAlpha a A) = c),
        eR ((rooPoly (alpha a) (rooBeta a P b (dAlpha a A)) (rooA P)
          (P.natDegree.factorial * dAlpha a A) κ).eval (n : ℝ))‖ ≤ MU)
    (hMG : ∀ c < P.natDegree.factorial * dAlpha a A, ∀ Q : Polynomial ℝ,
      Q.natDegree ≤ max kd P.natDegree →
      ‖∑ n ∈ ((Icc 1 N).filter (fun n => n % (P.natDegree.factorial * dAlpha a A) = c)).filter
          (fun n => n ∈ cut.indices N), (u.value n : ℂ) * eR (Q.eval (n : ℝ))‖ ≤ MG) :
    ‖∑ n ∈ cut.indices N, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        eR (∑ i, ((kk i : ℝ) / m) * (z a (rooV P b n + i) : ℝ))‖ ≤
      (rooBadN a L h P b N : ℝ) + 2 * cfOrbCH 1 * (H ^ 6)⁻¹ * N +
        (P.natDegree.factorial * dAlpha a A : ℕ) *
          (10 * (((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (MG + MU) + MG) := by
  set d := dAlpha a A with hd
  set T := P.natDegree.factorial * d with hT
  have hd1 : 1 ≤ d := cost_dAlpha_pos hb
  have hT0 : 0 < T := Nat.mul_pos (Nat.factorial_pos _) hd1
  set θ : Fin h → ℝ := fun i => (kk i : ℝ) / m with hθ
  set θs := ∑ i, θ i with hθs
  set y := fun n : ℕ => rooYD a P b d n with hy
  set Gf : ℕ → ℂ := fun n => if n ∈ cut.indices N then
    (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * eR (∑ i, θ i * (z a (rooV P b n + i) : ℝ)) else 0
    with hGf
  set W : ℕ → ℂ := fun n => if n ∈ cut.indices N then
    (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) else 0 with hW
  set f : ℕ → (Fin 1 → ℝ) → ℂ := fun c t =>
    (if rooGood a L h (cellIndex a L ((d : ℝ) * t 0)) then
      rooCorr a θ (cellIndex a L ((d : ℝ) * t 0)) else 0) *
      eR (θs * (Gres a d j₀ r s (Vval P (fun _ => b) 0 (c : ℕ)) (t 0) : ℝ)) with hf
  set G' : ℕ → ℂ := fun n => W n * f (n % T) (fun _ => y n) with hG'
  have hcell : ∀ n ∈ Icc 1 N, cellIndex a L ((d : ℝ) * y n) = prefixVal a L (rooV P b n) :=
    fun n hn => roo_cell_y hb hPi L hd1 b n (hnn n (mem_Icc.1 hn).1)
  have hsplit := roo_split (Icc 1 N) (fun n => rooGood a L h (prefixVal a L (rooV P b n))) Gf G'
    (fun n _ => by
      simp only [hGf]; split_ifs
      · exact roo_weight_norm hu n _ _
      · simp)
    (fun n hn hg => by
      have hr := roo_resid hb hc hPi hper hm kk hres b n (hnn n (mem_Icc.1 hn).1)
      simp only [hGf, hG', hW, hf, hcell n hn, hg, ↓reduceIte]
      split_ifs
      · rw [roo_char_split hb hL θ hg]
        have : eR ((∑ i, θ i) * (z a (rooV P b n) : ℝ)) =
            eR (θs * (Gres a d j₀ r s (Vval P (fun _ => b) 0 (n % T : ℕ)) (y n) : ℝ)) := hr
        rw [this]; ring
      · simp)
    (fun n hn hg => by
      simp only [hG', hf, hcell n hn]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hg), zero_mul, mul_zero])
  have hGsum : ∑ n ∈ Icc 1 N, Gf n = ∑ n ∈ cut.indices N, (u.value n : ℂ) *
      eR (Q₀.eval (n : ℝ)) * eR (∑ i, θ i * (z a (rooV P b n + i) : ℝ)) := roo_sum_cut N cut _
  rw [hGsum] at hsplit
  have hbadN : (((Icc 1 N).filter fun n => ¬ rooGood a L h (prefixVal a L (rooV P b n))).card : ℝ)
      = rooBadN a L h P b N := by
    unfold rooBadN
    congr 2
  rw [hbadN] at hsplit
  -- the classes
  set Ic := fun c : ℕ => (Icc 1 N).filter (fun n => n % T = c) with hIc
  have hfib : ∑ n ∈ Icc 1 N, G' n = ∑ c ∈ range T, ∑ n ∈ Ic c, W n * f c (fun _ => y n) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % T) (t := range T)
      (fun n _ => mem_range.2 (Nat.mod_lt n hT0))]
    refine sum_congr rfl fun c _ => sum_congr rfl fun n hn => ?_
    simp only [hG', (mem_filter.1 hn).2]
  have hcardI : ∑ c ∈ range T, ((Ic c).card : ℝ) = N := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun n => n % T) (s := Icc 1 N) (t := range T)
      (fun n _ => mem_range.2 (Nat.mod_lt n hT0))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this.symm
  -- the piecewise structure
  obtain ⟨F₁, hF₁c, hF₁0, hF₁⟩ := roo_cell_piecewise hb L hd1
  obtain ⟨F₂, hF₂c, hF₂0, hF₂⟩ := costr_arc_affine hper Fb hFb (fun _ : Fin 1 => (1 : ℤ)) 0
  have hF₂c' : (F₂.card : ℝ) ≤ ((Fb.card : ℝ) + 1) * 7 := by
    refine hF₂c.trans (le_of_eq ?_)
    simp only [Int.natAbs_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Nat.cast_one]
    ring
  have hpwc : ∀ c, CTermPiecewise (f c) H := by
    intro c
    have hpw := roo_pw_comb F₁ F₂ hF₁0 hF₂0 hF₁ hF₂
      (fun (v : ℕ) (g : ℤ) => (if rooGood a L h v then rooCorr a θ v else 0) *
        eR (θs * ((r * Vval P (fun _ => b) 0 (c : ℕ) + g : ℤ) : ℝ)))
    have hfe : f c = fun t => (fun (v : ℕ) (g : ℤ) => (if rooGood a L h v then rooCorr a θ v else 0) *
        eR (θs * ((r * Vval P (fun _ => b) 0 (c : ℕ) + g : ℤ) : ℝ)))
        (cellIndex a L ((d : ℝ) * t 0))
        (Gres a d j₀ r s 0 (0 + ∑ l : Fin 1, (((fun _ : Fin 1 => (1 : ℤ)) l : ℤ) : ℝ) * t l)) := by
      funext t
      simp only [hf, Fin.sum_univ_one, Int.cast_one, one_mul, zero_add]
      rw [costr_gres_c]
    rw [hfe]
    obtain ⟨F, hFc, hF0, hF⟩ := hpw
    exact ⟨F, hFc.trans (by linarith), hF0, hF⟩
  have hf1 : ∀ c t, ‖f c t‖ ≤ 1 := fun c t => by
    simp only [hf, norm_mul, cchar_norm_eR, mul_one]
    split_ifs
    · rw [roo_corr_norm]
    · simp
  have hWn : ∀ n, ‖W n‖ ≤ 1 := fun n => by
    simp only [hW]; split_ifs
    · rw [norm_mul, cchar_norm_eR, mul_one]; exact cfOrb_signed_norm_le hu n
    · simp
  have hdegP : ∀ κ : ℤ, (rooPoly (alpha a) (rooBeta a P b d) (rooA P) T κ).natDegree ≤
      P.natDegree := fun κ => roo_poly_natDegree _ _ _ _ _
  have hWc : ∀ c (g : ℕ → ℂ), ∑ n ∈ Ic c, (if n ∈ cut.indices N then g n else 0) =
      ∑ n ∈ (Ic c).filter (fun n => n ∈ cut.indices N), g n := fun c g =>
    (Finset.sum_filter _ _).symm
  have hclass : ∀ c ∈ range T, ‖∑ n ∈ Ic c, W n * f c (fun _ => y n)‖ ≤
      2 * (cfOrbCH 1 * (H ^ 6)⁻¹ * ((Ic c).card : ℝ) +
        5 * ((((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (MG + MU))) + MG := by
    intro c hcT
    have hcT' : c < T := mem_range.1 hcT
    have hM : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
        ‖∑ n ∈ Ic c, W n * eR ((rooPoly (alpha a) (rooBeta a P b d) (rooA P) T κ).eval
          (n : ℝ))‖ ≤ MG := by
      intro κ _ _
      set Q := Q₀ + rooPoly (alpha a) (rooBeta a P b d) (rooA P) T κ
      have hQ : Q.natDegree ≤ max kd P.natDegree :=
        (Polynomial.natDegree_add_le _ _).trans (max_le_max hQ₀ (hdegP κ))
      have e1 : ∑ n ∈ Ic c, W n * eR ((rooPoly (alpha a) (rooBeta a P b d) (rooA P) T κ).eval
          (n : ℝ)) = ∑ n ∈ Ic c, (if n ∈ cut.indices N then
            (u.value n : ℂ) * eR (Q.eval (n : ℝ)) else 0) := by
        refine sum_congr rfl fun n _ => ?_
        simp only [hW]
        split_ifs
        · simp only [Q, Polynomial.eval_add, roo_eR_add]; ring
        · simp
      rw [e1, hWc]
      exact hMG c hcT' Q hQ
    have hMc : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
        ‖∑ n ∈ Ic c, conj (W n) * eR ((rooPoly (alpha a) (rooBeta a P b d) (rooA P) T κ).eval
          (n : ℝ))‖ ≤ MG := by
      intro κ _ _
      set Q := -Q₀ + rooPoly (alpha a) (rooBeta a P b d) (rooA P) T κ
      have hQ : Q.natDegree ≤ max kd P.natDegree :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le_max (by rw [Polynomial.natDegree_neg]; exact hQ₀) (hdegP κ))
      have e1 : ∑ n ∈ Ic c, conj (W n) * eR ((rooPoly (alpha a) (rooBeta a P b d) (rooA P) T
          κ).eval (n : ℝ)) = ∑ n ∈ Ic c, (if n ∈ cut.indices N then
            (u.value n : ℂ) * eR (Q.eval (n : ℝ)) else 0) := by
        refine sum_congr rfl fun n _ => ?_
        simp only [hW]
        split_ifs
        · rw [roo_conj_weight]
          simp only [Q, Polynomial.eval_add, Polynomial.eval_neg, roo_eR_add]; ring
        · simp
      rw [e1, hWc]
      exact hMG c hcT' Q hQ
    have hsm := roo_smooth hH (alpha a) (rooBeta a P b d) (rooA P) T (hf1 c) (hpwc c) (Ic c) W hWn
      hMG0 hMU0 hM hMc (fun κ h1 h2 => hMU c hcT' κ h1 h2)
    have hW0 : ‖∑ n ∈ Ic c, W n‖ ≤ MG := by
      rw [show ∑ n ∈ Ic c, W n = ∑ n ∈ Ic c, (if n ∈ cut.indices N then
          (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) else 0) from rfl, hWc]
      exact hMG c hcT' Q₀ (hQ₀.trans (le_max_left _ _))
    have h1 := norm_sub_norm_le (∑ n ∈ Ic c, W n * f c (fun _ => y n))
      (cTermHaar (f c) * ∑ n ∈ Ic c, W n)
    have h2 : ‖cTermHaar (f c) * ∑ n ∈ Ic c, W n‖ ≤ MG := by
      rw [norm_mul]
      calc ‖cTermHaar (f c)‖ * ‖∑ n ∈ Ic c, W n‖ ≤ 1 * MG :=
            mul_le_mul (cfOrb_haar_norm_le (hf1 c)) hW0 (norm_nonneg _) zero_le_one
        _ = MG := one_mul _
    have hsm' : ‖∑ n ∈ Ic c, W n * f c (fun _ => y n) - cTermHaar (f c) * ∑ n ∈ Ic c, W n‖ ≤
        2 * (cfOrbCH 1 * (H ^ 6)⁻¹ * ((Ic c).card : ℝ) +
          5 * ((((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (MG + MU))) := hsm
    linarith
  have hG'b : ‖∑ n ∈ Icc 1 N, G' n‖ ≤ 2 * cfOrbCH 1 * (H ^ 6)⁻¹ * N +
      (T : ℝ) * (10 * (((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (MG + MU) + MG) := by
    rw [hfib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hclass).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hcardI]
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  have h4 := norm_sub_norm_le (∑ n ∈ cut.indices N, (u.value n : ℂ) *
      eR (Q₀.eval (n : ℝ)) * eR (∑ i, θ i * (z a (rooV P b n + i) : ℝ))) (∑ n ∈ Icc 1 N, G' n)
  linarith

end GelfondSarnak.PisotResidues
