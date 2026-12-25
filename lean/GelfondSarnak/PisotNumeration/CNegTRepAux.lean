import GelfondSarnak.PisotNumeration.CNegTCell
import GelfondSarnak.PisotNumeration.CSmp4RepI
import GelfondSarnak.PisotNumeration.CNegSEmpty
import GelfondSarnak.PisotNumeration.CSmp4Asym

/-!
# Case (B) sampling: the Type I polynomial data and two estimates

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), Type I.

* `cnegTPPI`: the polynomial data of a Type I box (as `csmp4PPI`, with free shape constants);
* `cnegT_upN`, `cnegT_lowN`: the upper and lower bounds of the negative frequencies times the
  leading coefficient, for the negative grid count `cnegT_grid_neg` (with `L_c ≍ Y` and the
  deep label `J_-` of `Y^{1/4} ≤ ρ^{J_- W} X^s`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The Type I polynomial data of case (B) (the shape constants are free). -/
def cnegTPPI (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (jstar : Fin S.card) (υ Lstar sB Cd C1 CF : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) (b : ℕ → ℕ) (m₁ : ℕ) (hm : 1 ≤ m₁) (Dst : ℕ)
    (hDst : 1 ≤ Dst) :
    CSmp2Poly (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar sB Cd C1 CF
      hυ hL) where
  a := csmp4A P
  Bp := csmp4Bp P
  Bp_pos := (csmp4Bp_pos P).ne'
  lead_ne := (csmp4_A_pos hlead).ne'
  jj := ccharEnum S
  bsh := b
  mm := fun _ => (m₁ : ℤ)
  mm_ne := fun _ => by exact_mod_cast (show m₁ ≠ 0 by omega)
  Dst := Dst
  Dst_pos := hDst

omit [Fact (IsIntegral ℤ β)] in
/-- The upper bound `R · D · ρ^{(J_0−1)W} · |a_s m^s / B_p| ≤ L_c^{−ζ/4}`. -/
theorem cnegT_upN {R Q M ρH N a m Y ζ Lc : ℝ} {s : ℕ} (hR0 : 0 ≤ R) (hRle : R ≤ 2 * Q ^ 10)
    (hM : 0 ≤ M) (hρH0 : 0 ≤ ρH) (hrhoH : ρH ≤ N ^ (-1 : ℝ)) (ha : 0 ≤ a)
    (hm0 : 0 ≤ m) (hms : m ^ s ≤ N ^ (1 / 1000 : ℝ))
    (hbig4 : 2 * Q ^ 10 * M * N ^ (-1 : ℝ) * (a * N ^ (1 / 1000 : ℝ)) ≤ (2 * Y) ^ (-(ζ / 4)))
    (hLc0 : 0 < Lc) (hLc : Lc ≤ 2 * Y) (hζ : 0 ≤ ζ) :
    R * M * ρH * (a * m ^ s) ≤ Lc ^ (-(ζ / 4)) := by
  have e1 : R * M ≤ 2 * Q ^ 10 * M := mul_le_mul_of_nonneg_right hRle hM
  have e2 : R * M * ρH ≤ 2 * Q ^ 10 * M * N ^ (-1 : ℝ) :=
    mul_le_mul e1 hrhoH hρH0 (le_trans (mul_nonneg hR0 hM) e1)
  have e3 : a * m ^ s ≤ a * N ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hms ha
  have e4 := mul_le_mul e2 e3 (mul_nonneg ha (pow_nonneg hm0 _))
    (le_trans (mul_nonneg (mul_nonneg hR0 hM) hρH0) e2)
  have h2 : (2 * Y) ^ (-(ζ / 4)) ≤ Lc ^ (-(ζ / 4)) :=
    Real.rpow_le_rpow_of_nonpos hLc0 hLc (by linarith)
  exact e4.trans (hbig4.trans h2)

omit [Fact (IsIntegral ℤ β)] in
/-- The lower bound `L_c^{ζ/4 − s} ≤ ρ^{J_- W} Y^{−1/8} · |a_s m^s / B_p|`. -/
theorem cnegT_lowN {Y X m a ρJ ζ Lc : ℝ} {s : ℕ} (hY0 : 0 < Y) (hs1 : 1 ≤ s)
    (hXY : X = m * Y) (hLcY : Y ≤ Lc) (hζ1 : ζ ≤ 1 / 100) (ha : 0 ≤ a)
    (hbig3 : 1 ≤ a * Y ^ (1 / 8 - ζ / 4)) (hJlo : Y ^ (1 / 4 : ℝ) ≤ ρJ * X ^ s) :
    Lc ^ (ζ / 4 - (s : ℝ)) ≤ ρJ * Y ^ (-(1 / 8 : ℝ)) * (a * m ^ s) := by
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have h1 : Lc ^ (ζ / 4 - (s : ℝ)) ≤ Y ^ (ζ / 4 - (s : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hY0 hLcY (by linarith)
  have hm : m ^ s = X ^ s / Y ^ s := by
    rw [hXY, mul_pow]; field_simp
  have hYs : Y ^ (ζ / 4 - (s : ℝ)) = Y ^ (ζ / 4) / Y ^ s := by
    rw [Real.rpow_sub hY0, Real.rpow_natCast]
  have hp : 0 < Y ^ (ζ / 4) := Real.rpow_pos_of_pos hY0 _
  have hb3 : Y ^ (ζ / 4) ≤ a * Y ^ (1 / 8 : ℝ) := by
    have e : Y ^ (1 / 8 : ℝ) = Y ^ (1 / 8 - ζ / 4) * Y ^ (ζ / 4) := by
      rw [← Real.rpow_add hY0]; ring_nf
    rw [e]
    calc Y ^ (ζ / 4) = 1 * Y ^ (ζ / 4) := (one_mul _).symm
      _ ≤ (a * Y ^ (1 / 8 - ζ / 4)) * Y ^ (ζ / 4) := mul_le_mul_of_nonneg_right hbig3 hp.le
      _ = a * (Y ^ (1 / 8 - ζ / 4) * Y ^ (ζ / 4)) := by ring
  have hb5 : Y ^ (1 / 8 : ℝ) = Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_add hY0]; norm_num
  have hYs0 : 0 < Y ^ s := pow_pos hY0 _
  calc Lc ^ (ζ / 4 - (s : ℝ)) ≤ Y ^ (ζ / 4 - (s : ℝ)) := h1
    _ = Y ^ (ζ / 4) / Y ^ s := hYs
    _ ≤ a * Y ^ (1 / 8 : ℝ) / Y ^ s := div_le_div_of_nonneg_right hb3 hYs0.le
    _ = a * (Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 8 : ℝ))) / Y ^ s := by rw [hb5]
    _ ≤ a * ((ρJ * X ^ s) * Y ^ (-(1 / 8 : ℝ))) / Y ^ s :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hJlo (Real.rpow_nonneg hY0.le _)) ha) hYs0.le
    _ = ρJ * Y ^ (-(1 / 8 : ℝ)) * (a * m ^ s) := by rw [hm]; ring

/-- The summand of a Type I box is the action of the data: `f(m₁ y) = G(y)`. -/
theorem cnegT_actI (lam : ℝ → ℤ) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (jstar : Fin S.card)
    {υ Lstar sB Cd C1 CF : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (m₁ : ℕ) (hm₁ : 1 ≤ m₁) (Dst : ℕ)
    (hDst : 1 ≤ Dst) {x₀ : ℝ}
    (hpos : ∀ x, x₀ ≤ x → 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x) (y : ℕ)
    (hy : x₀ ≤ y) :
    cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) =
      cnegSAct lam (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar sB Cd C1 CF
          hυ hL) θ (cnegTPPI P hP1 hlead S jstar υ Lstar sB Cd C1 CF hυ hL b m₁ hm₁ Dst hDst).jj
        Q₀ (fun i => ((cnegTPPI P hP1 hlead S jstar υ Lstar sB Cd C1 CF hυ hL b m₁ hm₁ Dst
          hDst).mm i : ℝ))
        (csmp4V (cnegTPPI P hP1 hlead S jstar υ Lstar sB Cd C1 CF hυ hL b m₁ hm₁ Dst hDst))
        (y : ℝ) := by
  refine (cnegS_act_one rfl lam P hPI S b θ Q₀ _ rfl rfl (fun j => rfl) rfl rfl rfl m₁ y rfl
    (fun j _ => hpos _ ?_)).symm
  have h1 : (y : ℝ) ≤ ((m₁ * y : ℕ) : ℝ) := by
    have : y ≤ m₁ * y := Nat.le_mul_of_pos_left _ hm₁
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  linarith only [hy, h1, h2]

omit [Fact (IsIntegral ℤ β)] in
/-- The entry condition of the deep reading: `2⌊β⌋/(1−ρ) < ρ^{J_- W} v`. -/
theorem cnegT_entry_lt {F Y ρJ X Bp v : ℝ} {s : ℕ} (hentry : 2 * F < Y ^ (1 / 4 : ℝ) / (2 * Bp))
    (hJlo : Y ^ (1 / 4 : ℝ) ≤ ρJ * X ^ s) (hv : X ^ s / (2 * Bp) ≤ v) (hρ : 0 ≤ ρJ)
    (hBp : 0 < Bp) : 2 * F < ρJ * v :=
  calc 2 * F < Y ^ (1 / 4 : ℝ) / (2 * Bp) := hentry
    _ ≤ ρJ * X ^ s / (2 * Bp) := div_le_div_of_nonneg_right hJlo (by positivity)
    _ = ρJ * (X ^ s / (2 * Bp)) := by ring
    _ ≤ ρJ * v := mul_le_mul_of_nonneg_left hv hρ

/-!
# Case (B) sampling, part 3: short boxes

Paper, Proposition `c:arithmetic-sampling`, case (B): boxes whose summation interval is short
(at most `N^{K_0^{11}} + 1` points) are represented with the empty data measure; the whole sum
is the error. These are the analogues of `csmp4_typeI_short` and `csmp4_typeII_short`, with
free shape constants.
-/

section
open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

/-- The short-box error: `|J|/Y ≤ C Y^{-cerr}`. -/
theorem cnegT_short_err {Y N C cerr ζ e : ℝ} (hN : N = Y ^ ζ) (hY1 : 1 ≤ Y) (Jf : Finset ℕ)
    (hcard : (Jf.card : ℝ) ≤ N ^ e + 1) (he : 0 ≤ e) (hζ0 : 0 ≤ ζ) (hζK : ζ * e ≤ 1 / 2)
    (hC : 2 ≤ C) (hcerr : cerr ≤ 1 / 2) : (Jf.card : ℝ) / Y ≤ C * Y ^ (-cerr) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have h1 := csmp4_short hY1 hN hζ0 he hcard hζK
  have h2 : (2 : ℝ) * Y ^ (-cerr) ≤ C * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hY0.le _)
  have h3 : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 hcerr
  linarith only [h1, h2, h3]

/-- Paper: c:arithmetic-sampling, case (B), Type I: short intervals (empty data measure). -/
theorem cnegT_typeI_short (lam : ℝ → ℤ) (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
    (S : Finset ℕ) (k : ℕ) {υ Lstar sB Cd C1 CF : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) (hsB : 0 ≤ sB) (hCd : 0 ≤ Cd) (hC1 : 0 ≤ C1)
    (hCF : 0 ≤ CF) (jstar : Fin S.card) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (m₁ : ℕ) {ε Y N C cerr ζ e : ℝ} (hN : N = Y ^ ζ)
    (hY1 : 1 ≤ Y) (hQ : 0 < csampQ β ε N) (Jf : Finset ℕ)
    (hcard : (Jf.card : ℝ) ≤ N ^ e + 1) (he : 0 ≤ e) (hζ0 : 0 ≤ ζ) (hζK : ζ * e ≤ 1 / 2)
    (hC : 2 ≤ C) (hcerr : cerr ≤ 1 / 2) :
    CNegLocalRep (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar sB Cd C1 CF
        hυ hL) ε N k θ (ccharEnum S) Y
      (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y)) Jf
      (C * Y ^ (-cerr)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hG : ∀ n, ‖(fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y)) n‖ ≤ 1 :=
    fun n => le_of_eq (by simp only [cnegF, eR_eq_e, norm_e])
  have hplh := cnegS_hyp_empty
    (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar sB Cd C1 CF hυ hL) ε N
    (show (0 : ℝ) ≤ 2 by norm_num) hsB hCd hC1 hCF hQ
  exact cnegS_rep_mono (cnegS_rep_empty hplh hY0 hG)
    (cnegT_short_err hN hY1 Jf hcard he hζ0 hζK hC hcerr)

/-- Paper: c:arithmetic-sampling, case (B), Type II: short intervals (empty data measure). -/
theorem cnegT_typeII_short (lam : ℝ → ℤ) (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
    (S : Finset ℕ) (k : ℕ) {υ Lstar sB Cd C1 CF : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) (hsB : 0 ≤ sB) (hCd : 0 ≤ Cd) (hC1 : 0 ≤ C1)
    (hCF : 0 ≤ CF) (jstar : Fin S.card) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (m₁ m₂ : ℕ) {ε Y N C cerr ζ e : ℝ} (hN : N = Y ^ ζ)
    (hY1 : 1 ≤ Y) (hQ : 0 < csampQ β ε N) (Jf : Finset ℕ)
    (hcard : (Jf.card : ℝ) ≤ N ^ e + 1) (he : 0 ≤ e) (hζ0 : 0 ≤ ζ) (hζK : ζ * e ≤ 1 / 2)
    (hC : 2 ≤ C) (hcerr : cerr ≤ 1 / 2) :
    CNegLocalRep (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar sB Cd C1 CF
        hυ hL) ε N k θ (ccharEnum S) Y
      (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) *
        (starRingEnd ℂ) (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * y))) Jf
      (C * Y ^ (-cerr)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hG : ∀ n, ‖(fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) *
      (starRingEnd ℂ) (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * y))) n‖ ≤ 1 :=
    fun n => le_of_eq (by simp only [cnegF, eR_eq_e, norm_mul, Complex.norm_conj, norm_e,
      mul_one])
  have hplh := cnegS_hyp_empty
    (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar sB Cd C1 CF hυ hL) ε N
    (show (0 : ℝ) ≤ 2 by norm_num) hsB hCd hC1 hCF hQ
  exact cnegS_rep_mono (cnegS_rep_empty hplh hY0 hG)
    (cnegT_short_err hN hY1 Jf hcard he hζ0 hζK hC hcerr)

end

end GelfondSarnak.PisotNumeration
