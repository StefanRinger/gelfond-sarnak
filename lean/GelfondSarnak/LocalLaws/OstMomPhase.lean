import GelfondSarnak.LocalLaws.OstMomGap
import GelfondSarnak.LocalLaws.OstMomAsymp
import GelfondSarnak.LocalLaws.OstDyadic
import GelfondSarnak.LocalLaws.OstSample
import GelfondSarnak.PisotNumeration.CAperPhase

/-!
# The moment phases (cllt:o-momphase)

Paper, Appendix `pisot-laws.tex`, proof of Theorem `cllt:o-llt`, (cllt:o-momphase):
"If `(k, λ) ≠ (0, 0)` we have, for every `a ∈ [Bd]`,
`|E e((λ + kα/d)V + an/(Bd))| ≪ exp(−c₃w)`."

The proof follows the paper: `R = 2^{⌊w/(100s)⌋}`, dyadic blocks `[Y, 2Y)` with `Y ≥ X/R`
(`ost_dyadic_minor`), the leading coefficient `η` of the phase has
`|η − num/v| ≥ γ` for `v ≤ R`, where `γ ≫ (KR²)^{−1}` if `k ≠ 0` (by (cllt:o-bad)) and
`γ ≫ 2^{w/2}/(DKq_L)` if `k = 0` (by (cllt:o-gap)); the phase uses the integral polynomial
`G = s!P` (`ost_lead_poly`).

* `ostMomPhase_holds : OstMomPhaseStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Polynomial
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Targets

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### The phase polynomial -/

/-- The phase `θ(G(x)/B + b) + (a'/(Bd))x` as a real polynomial. -/
def ostPhasePoly (G : Polynomial ℤ) (B d : ℕ) (θ : ℝ) (b aa : ℕ) : ℝ[X] :=
  C (θ / B) * G.map (Int.castRingHom ℝ) + C (θ * b) + C ((aa : ℝ) / ((B * d : ℕ) : ℝ)) * X

theorem ostPhasePoly_natDegree (G : Polynomial ℤ) (B d : ℕ) (θ : ℝ) (b aa : ℕ) {s : ℕ}
    (hs : 1 ≤ s) (hG : G.natDegree ≤ s) : (ostPhasePoly G B d θ b aa).natDegree ≤ s := by
  unfold ostPhasePoly
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans hG)
  · rw [natDegree_C]; omega
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans hs)

theorem ostPhasePoly_coeff (G : Polynomial ℤ) (B d : ℕ) (θ : ℝ) (b aa : ℕ) {s : ℕ}
    (hs : 1 ≤ s) :
    (ostPhasePoly G B d θ b aa).coeff s =
      θ / B * (G.coeff s : ℝ) + (if s = 1 then (aa : ℝ) / ((B * d : ℕ) : ℝ) else 0) := by
  unfold ostPhasePoly
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_map, coeff_C, ite_eq_right_iff.mpr (by omega), add_zero,
    coeff_C_mul_X]
  simp

theorem ostPhasePoly_eval (G : Polynomial ℤ) (B d : ℕ) (hB : 0 < B) (θ : ℝ) (b aa : ℕ)
    (P : Polynomial ℚ) (hG : ∀ n : ℕ, (G.eval (n : ℤ) : ℤ) = (B : ℤ) * intEval P n) (n : ℕ) :
    (ostPhasePoly G B d θ b aa).eval (n : ℝ) =
      θ * (ostV P b n : ℝ) + (aa : ℝ) * n / ((B * d : ℕ) : ℝ) := by
  unfold ostPhasePoly ostV
  have hGn : (G.map (Int.castRingHom ℝ)).eval (n : ℝ) = (B : ℝ) * intEval P n := by
    have h := Polynomial.eval_intCast_map (Int.castRingHom ℝ) G (n : ℤ)
    simp only [Int.cast_natCast, eq_intCast] at h
    rw [h, hG n]
    push_cast; ring
  simp only [eval_add, eval_mul, eval_C, eval_X, hGn]
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  push_cast
  field_simp

/-! ### The gap of the leading coefficient -/

/-- `|x − u| ≥ |x|` for an integer `u` when `|x| < 1/2`. -/
theorem ost_abs_sub_int {x : ℝ} (hx : |x| < 1 / 2) (u : ℤ) : |x| ≤ |x - u| := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hu
    have := abs_sub_abs_le_abs_sub (u : ℝ) x
    rw [abs_sub_comm] at this
    linarith

/-- The common identity `Bdv(η − num/v) = (vN₀k)α − u' + vN₀dλ`. -/
theorem ost_eta_identity {B d v : ℕ} (hB : 0 < B) (hd : 0 < d) (hv : 0 < v) (N₀ k num : ℤ)
    (lam α : ℝ) (c : ℤ) :
    ((B * d * v : ℕ) : ℝ) * ((lam + k * α / d) / B * (N₀ : ℝ) + (c : ℝ) / ((B * d : ℕ) : ℝ) -
        (num : ℝ) / v) =
      ((v * N₀ * k : ℤ) : ℝ) * α - ((B * d * num - v * c : ℤ) : ℝ) + v * N₀ * d * lam := by
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  push_cast
  field_simp
  ring

/-- Gap for `k ≠ 0`: `|η − num/v| ≥ 1/(8(A+1)Bd|N₀|KR²)`. -/
theorem ost_gap_kne (hb : Bounded a A) {B d v : ℕ} (hB : 0 < B) (hd : 0 < d) (hv : 1 ≤ v)
    {N₀ k : ℤ} (hN₀ : N₀ ≠ 0) (hk : k ≠ 0) (num c : ℤ) {lam R Kr ε : ℝ}
    (hvR : (v : ℝ) ≤ R) (hkK : |(k : ℝ)| ≤ Kr) (hlam : |lam| ≤ ε)
    (hpert : R * |(N₀ : ℝ)| * d * ε ≤ 1 / (8 * ((A : ℝ) + 1) * R * |(N₀ : ℝ)| * Kr)) :
    1 / (8 * ((A : ℝ) + 1) * B * d * |(N₀ : ℝ)| * Kr * R ^ 2) ≤
      |(lam + k * alpha a / d) / B * (N₀ : ℝ) + (c : ℝ) / ((B * d : ℕ) : ℝ) - (num : ℝ) / v| := by
  have hv0 : 0 < v := hv
  have hvR' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hR1 : 1 ≤ R := hvR'.trans hvR
  have hN1 : (1 : ℝ) ≤ |(N₀ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN₀
  have hK1 : 1 ≤ Kr := by
    have : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) A; linarith
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hid := ost_eta_identity hB hd hv0 N₀ k num lam (alpha a) c
  set η := (lam + k * alpha a / d) / B * (N₀ : ℝ) + (c : ℝ) / ((B * d : ℕ) : ℝ) - (num : ℝ) / v
  have hl : v * N₀ * k ≠ 0 := mul_ne_zero (mul_ne_zero (by exact_mod_cast hv0.ne') hN₀) hk
  have hdioph := cost_dioph hb (v * N₀ * k) hl (B * d * num - v * c)
  have hlabs : |((v * N₀ * k : ℤ) : ℝ)| ≤ R * |(N₀ : ℝ)| * Kr := by
    push_cast
    rw [abs_mul, abs_mul, Nat.abs_cast]
    have : (v : ℝ) * |(N₀ : ℝ)| ≤ R * |(N₀ : ℝ)| := mul_le_mul_of_nonneg_right hvR (abs_nonneg _)
    exact mul_le_mul this hkK (abs_nonneg _) (by positivity)
  have hD1 : 1 / (4 * ((A : ℝ) + 1) * (R * |(N₀ : ℝ)| * Kr)) ≤
      |((v * N₀ * k : ℤ) : ℝ) * alpha a - ((B * d * num - v * c : ℤ) : ℝ)| := by
    refine le_trans ?_ hdioph
    apply one_div_le_one_div_of_le
    · have : 0 < |((v * N₀ * k : ℤ) : ℝ)| := by
        rw [abs_pos]; exact_mod_cast hl
      positivity
    · exact mul_le_mul_of_nonneg_left hlabs (by positivity)
  have hpt : |(v : ℝ) * N₀ * d * lam| ≤ 1 / (8 * ((A : ℝ) + 1) * R * |(N₀ : ℝ)| * Kr) := by
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    refine le_trans ?_ hpert
    have h1 : (v : ℝ) * |(N₀ : ℝ)| * d ≤ R * |(N₀ : ℝ)| * d := by
      have := mul_le_mul_of_nonneg_right hvR (abs_nonneg (N₀ : ℝ))
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact mul_le_mul h1 hlam (abs_nonneg _) (by positivity)
  have hmain : 1 / (8 * ((A : ℝ) + 1) * R * |(N₀ : ℝ)| * Kr) ≤ |((B * d * v : ℕ) : ℝ) * η| := by
    rw [hid]
    have := abs_sub_abs_le_abs_sub
      (((v * N₀ * k : ℤ) : ℝ) * alpha a - ((B * d * num - v * c : ℤ) : ℝ)) (-((v : ℝ) * N₀ * d * lam))
    rw [sub_neg_eq_add, abs_neg] at this
    have e : 1 / (4 * ((A : ℝ) + 1) * (R * |(N₀ : ℝ)| * Kr)) =
        2 * (1 / (8 * ((A : ℝ) + 1) * R * |(N₀ : ℝ)| * Kr)) := by field_simp; ring
    linarith
  rw [abs_mul, Nat.abs_cast] at hmain
  have hBdv : (0 : ℝ) < ((B * d * v : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)] at hmain ⊢
  have hBdv' : ((B * d * v : ℕ) : ℝ) ≤ B * d * R := by
    push_cast
    exact mul_le_mul_of_nonneg_left hvR (by positivity)
  have hη0 := abs_nonneg η
  calc (1 : ℝ) ≤ ((B * d * v : ℕ) : ℝ) * |η| * (8 * ((A : ℝ) + 1) * R * |(N₀ : ℝ)| * Kr) := by
        linarith
    _ ≤ (B * d * R) * |η| * (8 * ((A : ℝ) + 1) * R * |(N₀ : ℝ)| * Kr) := by
        gcongr
    _ = |η| * (8 * ((A : ℝ) + 1) * B * d * |(N₀ : ℝ)| * Kr * R ^ 2) := by ring

theorem ost_eta_identity_zero {B d v : ℕ} (hB : 0 < B) (hd : 0 < d) (hv : 0 < v) (N₀ num : ℤ)
    (lam : ℝ) (c : ℤ) :
    ((B * d * v : ℕ) : ℝ) * (lam / B * (N₀ : ℝ) + (c : ℝ) / ((B * d : ℕ) : ℝ) - (num : ℝ) / v) =
      v * N₀ * d * lam - ((B * d * num - v * c : ℤ) : ℝ) := by
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  push_cast
  field_simp
  ring

/-- Gap for `k = 0`: `|η − num/v| ≥ |λ|/B` when `R|N₀|d|λ| < 1/2`. -/
theorem ost_gap_keq {B d v : ℕ} (hB : 0 < B) (hd : 0 < d) (hv : 1 ≤ v) {N₀ : ℤ}
    (hN₀ : N₀ ≠ 0) (num c : ℤ) {lam R : ℝ} (hvR : (v : ℝ) ≤ R)
    (hsmall : R * |(N₀ : ℝ)| * d * |lam| < 1 / 2) :
    |lam| / B ≤ |lam / B * (N₀ : ℝ) + (c : ℝ) / ((B * d : ℕ) : ℝ) - (num : ℝ) / v| := by
  have hv0 : 0 < v := hv
  have hid := ost_eta_identity_zero hB hd hv0 N₀ num lam c
  set η := lam / B * (N₀ : ℝ) + (c : ℝ) / ((B * d : ℕ) : ℝ) - (num : ℝ) / v
  have hN1 : (1 : ℝ) ≤ |(N₀ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN₀
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hvd : (0 : ℝ) < (v : ℝ) * d := by positivity
  set x : ℝ := (v : ℝ) * N₀ * d * lam with hxdef
  have hxabs : |x| = (v : ℝ) * d * |(N₀ : ℝ)| * |lam| := by
    rw [hxdef, abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]; ring
  have hx : |x| < 1 / 2 := by
    rw [hxabs]
    refine lt_of_le_of_lt ?_ hsmall
    have h1 : (v : ℝ) * d ≤ R * d := mul_le_mul_of_nonneg_right hvR (by positivity)
    have h2 : (v : ℝ) * d * |(N₀ : ℝ)| ≤ R * d * |(N₀ : ℝ)| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg lam)
    linarith [show R * d * |(N₀ : ℝ)| * |lam| = R * |(N₀ : ℝ)| * d * |lam| by ring]
  have h1 := ost_abs_sub_int hx (B * d * num - v * c)
  have h4 : (v : ℝ) * d * |lam| ≤ ((B * d * v : ℕ) : ℝ) * |η| := by
    have := congrArg abs hid
    rw [abs_mul, Nat.abs_cast] at this
    rw [this]
    have h5 : (v : ℝ) * d * |lam| ≤ (v : ℝ) * d * |(N₀ : ℝ)| * |lam| := by
      have := mul_le_mul_of_nonneg_left hN1 hvd.le
      nlinarith [abs_nonneg lam]
    linarith
  push_cast at h4
  rw [div_le_iff₀ hB0]
  have h6 : (v : ℝ) * d * |lam| ≤ (v : ℝ) * d * (|η| * B) := by nlinarith
  exact le_of_mul_le_mul_left h6 hvd

theorem ost_ite_cast (s : ℕ) (B d aa : ℕ) :
    (if s = 1 then (aa : ℝ) / ((B * d : ℕ) : ℝ) else 0) =
      (((if s = 1 then (aa : ℤ) else 0 : ℤ)) : ℝ) / ((B * d : ℕ) : ℝ) := by
  split_ifs <;> simp

/-- The gap triple for `k ≠ 0`. -/
theorem ost_case_kne (hb : Bounded a A) {B d s : ℕ} (hB : 0 < B) (hd : 0 < d) (hs : 1 ≤ s)
    {N₀ k : ℤ} (hN₀ : N₀ ≠ 0) (hk : k ≠ 0) {lam R Kr ε Y0 : ℝ} (aa : ℕ) (hR1 : 1 ≤ R)
    (hkK : |(k : ℝ)| ≤ Kr) (hlam : |lam| ≤ ε)
    (hpert : R * |(N₀ : ℝ)| * d * ε ≤ 1 / (8 * ((A : ℝ) + 1) * R * |(N₀ : ℝ)| * Kr))
    (hY0 : 8 * ((A : ℝ) + 1) * B * d * |(N₀ : ℝ)| * Kr * R ^ 3 < Y0) (hY01 : 1 ≤ Y0) :
    ∃ γ : ℝ, 0 < γ ∧ R ^ (0 + 1) < γ * Y0 ^ s ∧
      ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        γ / (q : ℝ) ^ 0 ≤ |((lam + k * alpha a / d) / B * (N₀ : ℝ) +
          (if s = 1 then (aa : ℝ) / ((B * d : ℕ) : ℝ) else 0)) - (num : ℝ) / q| := by
  have hN1 : (1 : ℝ) ≤ |(N₀ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN₀
  have hK1 : 1 ≤ Kr := by
    have : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) A; linarith
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set γ := 1 / (8 * ((A : ℝ) + 1) * B * d * |(N₀ : ℝ)| * Kr * R ^ 2) with hγ
  have hγ0 : 0 < γ := by positivity
  refine ⟨γ, hγ0, ?_, fun num q hq hqR => ?_⟩
  · rw [zero_add, pow_one]
    have hYs : Y0 ≤ Y0 ^ s := ost_y_le_pow hY01 hs
    have h1 : γ * (8 * ((A : ℝ) + 1) * B * d * |(N₀ : ℝ)| * Kr * R ^ 3) = R := by
      rw [hγ]; field_simp
    have h2 : γ * (8 * ((A : ℝ) + 1) * B * d * |(N₀ : ℝ)| * Kr * R ^ 3) < γ * Y0 :=
      mul_lt_mul_of_pos_left hY0 hγ0
    have h3 : γ * Y0 ≤ γ * Y0 ^ s := mul_le_mul_of_nonneg_left hYs hγ0.le
    linarith
  · rw [pow_zero, div_one, ost_ite_cast]
    exact ost_gap_kne hb hB hd hq hN₀ hk num _ hqR hkK hlam hpert

/-- The gap triple for `k = 0`. -/
theorem ost_case_keq {B d s : ℕ} (hB : 0 < B) (hd : 0 < d) {N₀ : ℤ} (hN₀ : N₀ ≠ 0)
    {lam R g Y0 : ℝ} (aa : ℕ) (hsmall : R * |(N₀ : ℝ)| * d * |lam| < 1 / 2) (hg : g ≤ |lam|)
    (hg0 : 0 < g) (hcond : R < g / B * Y0 ^ s) :
    ∃ γ : ℝ, 0 < γ ∧ R ^ (0 + 1) < γ * Y0 ^ s ∧
      ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        γ / (q : ℝ) ^ 0 ≤ |(lam / B * (N₀ : ℝ) +
          (if s = 1 then (aa : ℝ) / ((B * d : ℕ) : ℝ) else 0)) - (num : ℝ) / q| := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨g / B, by positivity, by rw [zero_add, pow_one]; exact hcond, fun num q hq hqR => ?_⟩
  rw [pow_zero, div_one, ost_ite_cast]
  refine le_trans ?_ (ost_gap_keq hB hd hq hN₀ num _ hqR hsmall)
  exact div_le_div_of_nonneg_right hg hB0.le

/-- The final numerical chain: from the dyadic bound to `C (log X)^{A+2} R^{−c}`. -/
theorem ost_final_bound {X R Y0 c' cs K' card S : ℝ} {Aexp : ℕ} (hX3 : 3 ≤ X) (hR1 : 1 ≤ R)
    (hY0 : Y0 = X / R) (hY0R : R ≤ Y0) (hcard : X ≤ 9 * Real.log X * card) (hcard0 : 0 < card)
    (hcs : cs ≤ c') (hcs4 : cs ≤ 1 / 4) (hK' : 0 < K')
    (hS : S ≤ (Y0 + 1) * (1 + Real.log (2 * X)) + 2 * (1 + Real.log (2 * X)) *
      (K' * X * (1 + Real.log (2 * X)) ^ Aexp * (R ^ (-c') + Y0 ^ (-1 / 4 : ℝ)))) :
    S / card ≤ 9 * (2 + 4 * K') * 3 ^ (Aexp + 1) * Real.log X ^ (Aexp + 2) * R ^ (-cs) := by
  have hX0 : 0 < X := by linarith
  have hR0 : 0 < R := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX3
  set ℓ := Real.log X
  set l2 := 1 + Real.log (2 * X) with hl2
  have hl2le : l2 ≤ 3 * ℓ := by
    have : Real.log (2 * X) = Real.log 2 + ℓ := Real.log_mul (by norm_num) hX0.ne'
    have h2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    rw [hl2, this]; linarith
  have hl21 : 1 ≤ l2 := by
    have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    linarith
  have hY01 : 1 ≤ Y0 := hR1.trans hY0R
  have hY00 : 0 < Y0 := by linarith
  have hRc : R ^ (-c') ≤ R ^ (-cs) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hRq : Y0 ^ (-1 / 4 : ℝ) ≤ R ^ (-cs) := by
    refine (Real.rpow_le_rpow_of_nonpos hR0 hY0R (by norm_num)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hR1' : R ^ (-1 : ℝ) ≤ R ^ (-cs) := Real.rpow_le_rpow_of_exponent_le hR1 (by
    have : cs ≤ 1 := by linarith
    linarith)
  have hRcs0 : 0 < R ^ (-cs) := Real.rpow_pos_of_pos hR0 _
  have hY1 : Y0 + 1 ≤ 2 * X * R ^ (-cs) := by
    have : Y0 + 1 ≤ 2 * Y0 := by linarith
    have h2 : Y0 = X * R ^ (-1 : ℝ) := by rw [hY0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h2] at this
    nlinarith
  have hpow : l2 ^ Aexp ≥ 1 := one_le_pow₀ hl21
  have hS2 : S ≤ X * R ^ (-cs) * l2 ^ (Aexp + 1) * (2 + 4 * K') := by
    refine hS.trans ?_
    have h1 : (Y0 + 1) * l2 ≤ 2 * X * R ^ (-cs) * l2 := mul_le_mul_of_nonneg_right hY1 (by linarith)
    have h2 : R ^ (-c') + Y0 ^ (-1 / 4 : ℝ) ≤ 2 * R ^ (-cs) := by linarith
    have h3 : 2 * l2 * (K' * X * l2 ^ Aexp * (R ^ (-c') + Y0 ^ (-1 / 4 : ℝ))) ≤
        2 * l2 * (K' * X * l2 ^ Aexp * (2 * R ^ (-cs))) := by
      gcongr
    have h4 : 2 * X * R ^ (-cs) * l2 ≤ 2 * X * R ^ (-cs) * l2 ^ (Aexp + 1) := by
      have : l2 ≤ l2 ^ (Aexp + 1) := by
        calc l2 = l2 ^ 1 := (pow_one _).symm
          _ ≤ l2 ^ (Aexp + 1) := pow_le_pow_right₀ hl21 (by omega)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have e : 2 * l2 * (K' * X * l2 ^ Aexp * (2 * R ^ (-cs))) =
        4 * K' * X * R ^ (-cs) * l2 ^ (Aexp + 1) := by ring
    nlinarith
  rw [div_le_iff₀ hcard0]
  have hl2pow : l2 ^ (Aexp + 1) ≤ (3 * ℓ) ^ (Aexp + 1) := pow_le_pow_left₀ (by linarith) hl2le _
  have hSnn : 0 ≤ X * R ^ (-cs) * (2 + 4 * K') := by positivity
  calc S ≤ X * R ^ (-cs) * l2 ^ (Aexp + 1) * (2 + 4 * K') := hS2
    _ ≤ X * R ^ (-cs) * (3 * ℓ) ^ (Aexp + 1) * (2 + 4 * K') := by gcongr
    _ ≤ (9 * ℓ * card) * R ^ (-cs) * (3 * ℓ) ^ (Aexp + 1) * (2 + 4 * K') := by gcongr
    _ = 9 * (2 + 4 * K') * 3 ^ (Aexp + 1) * ℓ ^ (Aexp + 2) * R ^ (-cs) * card := by ring

theorem ost_R_rpow_le {s : ℕ} (hs : 1 ≤ s) (w : ℕ) {cs : ℝ} (hcs0 : 0 ≤ cs) (hcs1 : cs ≤ 1) :
    ((2 : ℝ) ^ (w / (100 * s))) ^ (-cs) ≤
      2 * Real.exp (-(2 * (cs * Real.log 2 / (200 * s))) * w) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  have hn : (w : ℝ) / (100 * s) - 1 ≤ ((w / (100 * s) : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := w) (b := 100 * s) (by positivity)
    have : (w : ℝ) < ((w / (100 * s) : ℕ) : ℝ) * (100 * s) + 100 * s := by exact_mod_cast h
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  calc Real.exp (((w / (100 * s) : ℕ) : ℝ) * Real.log 2 * -cs)
      ≤ Real.exp (Real.log 2 + -(2 * (cs * Real.log 2 / (200 * s))) * w) := by
        apply Real.exp_le_exp.mpr
        have : -(2 * (cs * Real.log 2 / (200 * s))) * w = -(cs * Real.log 2 * (w / (100 * s))) := by
          field_simp; ring
        rw [this]
        have h3 : cs * Real.log 2 * ((w : ℝ) / (100 * s) - 1) ≤
            cs * Real.log 2 * ((w / (100 * s) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        have h4 : cs * Real.log 2 ≤ Real.log 2 := by nlinarith
        nlinarith
    _ = 2 * Real.exp (-(2 * (cs * Real.log 2 / (200 * s))) * w) := by rw [Real.exp_add, h2]

/-- The perturbation bound from the main size condition. -/
theorem ost_mp_pert {A1 Bn dn N C₁' Dr Kr R W2 : ℝ} {s : ℕ} (hA1 : 1 ≤ A1) (hB1 : 1 ≤ Bn)
    (hd1 : 1 ≤ dn) (hN1 : 1 ≤ N) (hC : 1 ≤ C₁') (hD0 : 0 ≤ Dr) (hK1 : 1 ≤ Kr) (hR1 : 1 ≤ R)
    (hW : 0 < W2) (hE2 : 16 * A1 * Bn * dn * N ^ 2 * (C₁' + 1) * Dr * Kr ^ 2 * R ^ (s + 2) < W2) :
    R * N * dn * (2 * Dr * Kr / W2) ≤ 1 / (8 * A1 * R * N * Kr) := by
  rw [le_div_iff₀ (by positivity)]
  have e : R * N * dn * (2 * Dr * Kr / W2) * (8 * A1 * R * N * Kr) =
      16 * A1 * N ^ 2 * dn * Dr * Kr ^ 2 * R ^ 2 / W2 := by
    field_simp; ring
  rw [e, div_le_one hW]
  refine le_trans ?_ hE2.le
  have hR2 : R ^ 2 ≤ R ^ (s + 2) := pow_le_pow_right₀ hR1 (by omega)
  have h1 : 16 * A1 * N ^ 2 * dn ≤ 16 * A1 * Bn * dn * N ^ 2 * (C₁' + 1) := by
    have e2 : 16 * A1 * Bn * dn * N ^ 2 * (C₁' + 1) = (16 * A1 * N ^ 2 * dn) * (Bn * (C₁' + 1)) := by
      ring
    rw [e2]
    have : 1 ≤ Bn * (C₁' + 1) := by nlinarith
    have h0 : 0 ≤ 16 * A1 * N ^ 2 * dn := by positivity
    nlinarith
  have h0 : 0 ≤ Dr * Kr ^ 2 := by positivity
  calc 16 * A1 * N ^ 2 * dn * Dr * Kr ^ 2 * R ^ 2 = (16 * A1 * N ^ 2 * dn) * (Dr * Kr ^ 2) * R ^ 2 := by
        ring
    _ ≤ (16 * A1 * Bn * dn * N ^ 2 * (C₁' + 1)) * (Dr * Kr ^ 2) * R ^ (s + 2) := by gcongr
    _ = _ := by ring

theorem ost_mp_small {A1 dn N Kr R ε : ℝ} (hA1 : 1 ≤ A1) (hN1 : 1 ≤ N)
    (hK1 : 1 ≤ Kr) (hR1 : 1 ≤ R) (hpert : R * N * dn * ε ≤ 1 / (8 * A1 * R * N * Kr)) :
    R * N * dn * ε ≤ 1 / 8 := by
  refine hpert.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : 1 ≤ A1 * R := by nlinarith
  have h2 : 1 ≤ A1 * R * N := by nlinarith
  have h3 : 1 ≤ A1 * R * N * Kr := by nlinarith
  linarith

/-- The `k = 0` gap condition `R < γY₀^s` from the main size condition. -/
theorem ost_mp_cond {A1 Bn dn N C₁ C₁' Dr Kr R W2 X qL : ℝ} {s : ℕ} (hA1 : 1 ≤ A1)
    (hB1 : 1 ≤ Bn) (hd1 : 1 ≤ dn) (hN1 : 1 ≤ N) (hC₁C : C₁ ≤ C₁') (hC₁0 : 0 < C₁)
    (hDr0 : 0 < Dr) (hK1 : 1 ≤ Kr) (hR1 : 1 ≤ R) (hX : 0 < X) (hqL0 : 0 < qL)
    (hqL : qL ≤ C₁ * X ^ s)
    (hE2 : 16 * A1 * Bn * dn * N ^ 2 * (C₁' + 1) * Dr * Kr ^ 2 * R ^ (s + 2) < W2) :
    R < W2 / (8 * A1 * Dr * Kr * qL) / Bn * (X / R) ^ s := by
  have hR0 : 0 < R := by linarith
  have hkey : 8 * A1 * Bn * C₁ * Dr * Kr * R ^ (s + 1) < W2 := by
    refine lt_of_le_of_lt ?_ hE2
    have hRs : R ^ (s + 1) ≤ R ^ (s + 2) := pow_le_pow_right₀ hR1 (by omega)
    have hKK : Kr ≤ Kr ^ 2 := by nlinarith
    have h1 : 8 * A1 * Bn * C₁ ≤ 16 * A1 * Bn * dn * N ^ 2 * (C₁' + 1) := by
      have h2 : C₁ ≤ 2 * dn * N ^ 2 * (C₁' + 1) := by
        have : (1 : ℝ) ≤ 2 * dn * N ^ 2 := by nlinarith
        nlinarith
      have e : 16 * A1 * Bn * dn * N ^ 2 * (C₁' + 1) = (8 * A1 * Bn) * (2 * dn * N ^ 2 * (C₁' + 1)) := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    set M := 16 * A1 * Bn * dn * N ^ 2 * (C₁' + 1) with hM
    have hM0 : 0 ≤ M := by
      have h0 : 0 < C₁' + 1 := by linarith
      have : 0 ≤ 16 * A1 * Bn * dn * N ^ 2 := by positivity
      exact mul_nonneg this h0.le
    have hDKR : 0 ≤ Dr * Kr * R ^ (s + 1) := by positivity
    have h5 : (8 * A1 * Bn * C₁) * (Dr * Kr * R ^ (s + 1)) ≤ M * (Dr * Kr * R ^ (s + 1)) :=
      mul_le_mul_of_nonneg_right h1 hDKR
    have h6 : Dr * Kr * R ^ (s + 1) ≤ Dr * Kr ^ 2 * R ^ (s + 2) := by
      have := mul_le_mul hKK hRs (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left this hDr0.le
      nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 hM0
    calc 8 * A1 * Bn * C₁ * Dr * Kr * R ^ (s + 1)
        = (8 * A1 * Bn * C₁) * (Dr * Kr * R ^ (s + 1)) := by ring
      _ ≤ M * (Dr * Kr ^ 2 * R ^ (s + 2)) := h5.trans h7
      _ = M * Dr * Kr ^ 2 * R ^ (s + 2) := by ring
  rw [div_pow]
  have e : W2 / (8 * A1 * Dr * Kr * qL) / Bn * (X ^ s / R ^ s) =
      W2 * X ^ s / (8 * A1 * Bn * Dr * Kr * qL * R ^ s) := by
    field_simp
  rw [e, lt_div_iff₀ (by positivity)]
  have hXs0 : 0 < X ^ s := by positivity
  have h3 : R * (8 * A1 * Bn * Dr * Kr * qL * R ^ s) ≤
      8 * A1 * Bn * C₁ * Dr * Kr * R ^ (s + 1) * X ^ s := by
    have e2 : R * (8 * A1 * Bn * Dr * Kr * qL * R ^ s) = (8 * A1 * Bn * Dr * Kr * R ^ (s + 1)) * qL := by
      ring
    have e3 : 8 * A1 * Bn * C₁ * Dr * Kr * R ^ (s + 1) * X ^ s =
        (8 * A1 * Bn * Dr * Kr * R ^ (s + 1)) * (C₁ * X ^ s) := by ring
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_left hqL (by positivity)
  have h4 : 8 * A1 * Bn * C₁ * Dr * Kr * R ^ (s + 1) * X ^ s < W2 * X ^ s :=
    mul_lt_mul_of_pos_right hkey hXs0
  linarith

/-- The `k = 0` gap triple. -/
theorem ost_mp_case_zero (hb : Bounded a A) {r L : ℕ} (i : Fin r → ℕ) (kk : Fin r → Fin 2 → ℤ)
    (hi : ∀ l, i l ∈ ostI L) {Kr Dr R ε C₁ C₁' X Y0 : ℝ} {B d s : ℕ} (hB : 0 < B) (hd : 0 < d)
    {N₀ : ℤ} (hN₀ : N₀ ≠ 0) (aa : ℕ) (hkk : ∀ l, ‖kk l‖ ≤ Kr) (hlam0 : ostLam a i kk ≠ 0)
    (hrD : (r : ℝ) ≤ Dr) (hlamε : |ostLam a i kk| ≤ ε) (hK1 : 1 ≤ Kr) (hR1 : 1 ≤ R)
    (hpert : R * |(N₀ : ℝ)| * d * ε ≤ 1 / (8 * ((A : ℝ) + 1) * R * |(N₀ : ℝ)| * Kr))
    (hC₁C : C₁ ≤ C₁') (hX : 0 < X) (hY0 : Y0 = X / R) (hqL : (q a L : ℝ) ≤ C₁ * X ^ s)
    (hE2 : 16 * ((A : ℝ) + 1) * B * d * |(N₀ : ℝ)| ^ 2 * (C₁' + 1) * Dr * Kr ^ 2 * R ^ (s + 2) <
      (2 : ℝ) ^ (ostW L / 2)) :
    ∃ γ : ℝ, 0 < γ ∧ R ^ (0 + 1) < γ * Y0 ^ s ∧
      ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        γ / (q : ℝ) ^ 0 ≤ |(ostLam a i kk / B * (N₀ : ℝ) +
          (if s = 1 then (aa : ℝ) / ((B * d : ℕ) : ℝ) else 0)) - (num : ℝ) / q| := by
  set lam := ostLam a i kk
  set w := ostW L
  set W2 : ℝ := (2 : ℝ) ^ (w / 2)
  have hW20 : 0 < W2 := by positivity
  have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) A; linarith
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN1 : (1 : ℝ) ≤ |(N₀ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN₀
  have hr1 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso; apply hlam0; subst h0; simp [lam, ostLam]
    · exact h0
  have hwL : 2 * w ≤ L := by
    have := Finset.mem_Ico.mp (hi ⟨0, hr1⟩); omega
  have hiL : ∀ l, i l < L - w := fun l => (Finset.mem_Ico.mp (hi l)).2
  have hm := ostLamM_abs_le hb i kk hiL hwL hkk
  have hsm := ost_mp_small hA1 hN1 hK1 hR1 hpert
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hlamε
  have hεsmall : ε < 1 := by
    have h2 : 1 ≤ R * |(N₀ : ℝ)| * d := by
      have := mul_le_mul hR1 hN1 zero_le_one (by linarith)
      nlinarith
    nlinarith
  have hlam1 : |lam| < 1 := lt_of_le_of_lt hlamε hεsmall
  obtain ⟨hm0, hgapl⟩ := ost_gap hb i kk hlam0 hlam1
  have hmpos : 0 < |(ostLamM a i kk : ℝ)| := by rw [abs_pos]; exact_mod_cast hm0
  have hqL0 : (0 : ℝ) < q a L := cost_q_pos_real hb L
  have hDr0 : 0 < Dr := by
    have : (r : ℝ) ≥ 1 := by exact_mod_cast hr1
    linarith
  set g : ℝ := W2 / (8 * ((A : ℝ) + 1) * Dr * Kr * q a L) with hg
  have hg0 : 0 < g := by positivity
  have hgle : g ≤ |lam| := by
    refine le_trans ?_ hgapl
    rw [hg, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm' : |(ostLamM a i kk : ℝ)| * W2 ≤ 2 * r * Kr * q a L := by
      rw [le_div_iff₀ hW20] at hm; exact hm
    have hrK : 2 * (r : ℝ) * Kr * q a L ≤ 2 * Dr * Kr * q a L := by
      have := mul_le_mul_of_nonneg_right hrD (by positivity : (0 : ℝ) ≤ 2 * Kr * q a L)
      nlinarith
    nlinarith
  have hsmall : R * |(N₀ : ℝ)| * d * |lam| < 1 / 2 := by
    have h1 : R * |(N₀ : ℝ)| * d * |lam| ≤ R * |(N₀ : ℝ)| * d * ε :=
      mul_le_mul_of_nonneg_left hlamε (by positivity)
    linarith
  have hC₁0 : 0 < C₁ := by
    have h1 : (1 : ℝ) ≤ q a L := by exact_mod_cast cost_q_pos hb L
    have hXs : 0 < X ^ s := by positivity
    by_contra hneg; push Not at hneg
    nlinarith
  have hcond : R < g / B * Y0 ^ s := by
    rw [hY0, hg]
    exact ost_mp_cond hA1 hB1 hd1 hN1 hC₁C hC₁0 hDr0 hK1 hR1 hX hqL0 hqL hE2
  exact ost_case_keq hB hd hN₀ aa hsmall hgle hg0 hcond

/-- The gap triple in both cases. -/
theorem ost_mp_gap (hb : Bounded a A) {r L s B d : ℕ} (hs : 1 ≤ s) (hB : 0 < B) (hd : 0 < d)
    {N₀ : ℤ} (hN₀ : N₀ ≠ 0) (i : Fin r → ℕ) (kk : Fin r → Fin 2 → ℤ) (hi : ∀ l, i l ∈ ostI L)
    (k : ℤ) (aa : ℕ) {Kr Dr R ε C₁ C₁' X Y0 : ℝ} (hkk : ∀ l, ‖kk l‖ ≤ Kr) (hk : |(k : ℝ)| ≤ Kr)
    (hne : k ≠ 0 ∨ ostLam a i kk ≠ 0) (hrD : (r : ℝ) ≤ Dr) (hlamε : |ostLam a i kk| ≤ ε)
    (hK1 : 1 ≤ Kr) (hR1 : 1 ≤ R)
    (hpert : R * |(N₀ : ℝ)| * d * ε ≤ 1 / (8 * ((A : ℝ) + 1) * R * |(N₀ : ℝ)| * Kr))
    (hC₁C : C₁ ≤ C₁') (hX : 0 < X) (hY0 : Y0 = X / R) (hqL : (q a L : ℝ) ≤ C₁ * X ^ s)
    (hE2 : 16 * ((A : ℝ) + 1) * B * d * |(N₀ : ℝ)| ^ 2 * (C₁' + 1) * Dr * Kr ^ 2 * R ^ (s + 2) <
      (2 : ℝ) ^ (ostW L / 2))
    (hY0big : 8 * ((A : ℝ) + 1) * B * d * |(N₀ : ℝ)| * Kr * R ^ 3 < Y0) (hY01 : 1 ≤ Y0) :
    ∃ γ : ℝ, 0 < γ ∧ R ^ (0 + 1) < γ * Y0 ^ s ∧
      ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        γ / (q : ℝ) ^ 0 ≤ |((ostLam a i kk + k * alpha a / d) / B * (N₀ : ℝ) +
          (if s = 1 then (aa : ℝ) / ((B * d : ℕ) : ℝ) else 0)) - (num : ℝ) / q| := by
  rcases eq_or_ne k 0 with hk0 | hk0
  · have hlam0 : ostLam a i kk ≠ 0 := by
      rcases hne with h | h
      · exact absurd hk0 h
      · exact h
    have hθ : ostLam a i kk + (k : ℝ) * alpha a / d = ostLam a i kk := by rw [hk0]; simp
    rw [hθ]
    exact ost_mp_case_zero hb i kk hi hB hd hN₀ aa hkk hlam0 hrD hlamε hK1 hR1 hpert hC₁C hX hY0
      hqL hE2
  · exact ost_case_kne hb hB hd hs hN₀ hk0 aa hR1 hk hlamε hpert hY0big hY01

/-- The output of `ost_dyadic_minor`. -/
def OstDyBound (D : ℕ) (K c : ℝ) (A : ℕ) : Prop :=
  ∀ {X Y0 R γ : ℝ} (dd : ℕ), 3 ≤ Y0 → Y0 ≤ X → 2 ≤ R → R ≤ Y0 → 0 < γ →
    R ^ (dd + 1) < γ * Y0 ^ D → ∀ Q : ℝ[X], Q.natDegree ≤ D →
    (∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
      γ / (q : ℝ) ^ dd ≤ |Q.coeff D - (num : ℝ) / (q : ℝ)|) →
    ∀ (weight : Targets.ArithmeticWeight) (lower upper : ℕ), (upper : ℝ) ≤ X →
      ‖∑ n ∈ Icc lower upper, (weight.value n : ℂ) * GelfondSarnak.e (Q.eval (n : ℝ))‖ ≤
        (Y0 + 1) * (1 + Real.log (2 * X)) +
          2 * (1 + Real.log (2 * X)) * (K * X * (1 + Real.log (2 * X)) ^ A *
            (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)))

/-- The estimate (cllt:o-momphase) at one scale, once the size conditions hold. -/
theorem ost_mp_final (hb : Bounded a A) {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree)
    (hB : 0 < ostB P) (hd : 0 < dAlpha a A) {G : Polynomial ℤ}
    (hGdeg : G.natDegree ≤ P.natDegree)
    (hGeval : ∀ n : ℕ, (G.eval (n : ℤ) : ℤ) = (P.natDegree.factorial : ℤ) * intEval P n)
    (hN₀ : G.coeff P.natDegree ≠ 0) {K' c' : ℝ} {Aexp : ℕ} (hK' : 0 < K') (hc' : 0 < c')
    (hdy : OstDyBound P.natDegree K' c' Aexp) {prime : Bool} {X c₁ C₁ : ℝ} {b : ℕ}
    (hX3 : 3 ≤ X) (hqL : (q a (ostCut a P.natDegree X) : ℝ) ≤ C₁ * X ^ P.natDegree)
    (hL1 : c₁ * Real.log X ≤ ostCut a P.natDegree X) (hc₁ : 0 < c₁) (hlogX : 1 ≤ Real.log X)
    (hK1 : 1 ≤ (ostKc (ostCut a P.natDegree X) : ℝ))
    (hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (ostW (ostCut a P.natDegree X) / (100 * P.natDegree)))
    (hXbig : 8 * ((A : ℝ) + 1) * (ostB P) * (dAlpha a A) * |((G.coeff P.natDegree : ℤ) : ℝ)| *
      (ostKc (ostCut a P.natDegree X) : ℝ) *
      ((2 : ℝ) ^ (ostW (ostCut a P.natDegree X) / (100 * P.natDegree))) ^ 4 < X)
    (hE2 : 16 * ((A : ℝ) + 1) * (ostB P) * (dAlpha a A) * |((G.coeff P.natDegree : ℤ) : ℝ)| ^ 2 *
      (max C₁ 1 + 1) * (ostDm (ostCut a P.natDegree X) : ℝ) *
      (ostKc (ostCut a P.natDegree X) : ℝ) ^ 2 *
      ((2 : ℝ) ^ (ostW (ostCut a P.natDegree X) / (100 * P.natDegree))) ^ (P.natDegree + 2) <
        (2 : ℝ) ^ (ostW (ostCut a P.natDegree X) / 2))
    (hE7 : ((ostCut a P.natDegree X : ℕ) : ℝ) ^ (Aexp + 2) ≤
      Real.exp (min c' (1 / 4) * Real.log 2 / (200 * P.natDegree) *
        ostW (ostCut a P.natDegree X)))
    (r : ℕ) (hr : r ≤ ostDm (ostCut a P.natDegree X)) (i : Fin r → ℕ)
    (hi : ∀ l, i l ∈ ostI (ostCut a P.natDegree X)) (kk : Fin r → Fin 2 → ℤ)
    (hkk : ∀ l, ‖kk l‖ ≤ (ostKc (ostCut a P.natDegree X) : ℝ)) (k : ℤ)
    (hk : |(k : ℝ)| ≤ ostKc (ostCut a P.natDegree X)) (hne : k ≠ 0 ∨ ostLam a i kk ≠ 0)
    (aa : ℕ) :
    ‖ostMeanC prime X (fun n =>
        eR ((ostLam a i kk + k * alpha a / dAlpha a A) * (ostV P b n : ℝ) +
          (aa : ℝ) * n / (ostB P * dAlpha a A : ℕ)))‖ ≤
      9 * (2 + 4 * K') * 3 ^ (Aexp + 1) * (1 / c₁) ^ (Aexp + 2) * 2 *
        Real.exp (-(min c' (1 / 4) * Real.log 2 / (200 * P.natDegree) *
          ostW (ostCut a P.natDegree X))) := by
  set s := P.natDegree with hsdef
  set L := ostCut a s X with hLdef
  set Bn := ostB P with hBn
  set dn := dAlpha a A with hdn
  set N₀ := G.coeff s with hN₀def
  set w := ostW L with hw
  set Dr : ℝ := (ostDm L : ℝ) with hDr
  set Kr : ℝ := (ostKc L : ℝ) with hKr
  set R : ℝ := (2 : ℝ) ^ (w / (100 * s)) with hR
  set cs : ℝ := min c' (1 / 4) with hcsdef
  have hcs0 : 0 < cs := lt_min hc' (by norm_num)
  have hX0 : 0 < X := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) A; linarith
  have hB1 : (1 : ℝ) ≤ Bn := by exact_mod_cast hB
  have hd1 : (1 : ℝ) ≤ dn := by exact_mod_cast hd
  have hN1 : (1 : ℝ) ≤ |(N₀ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN₀
  have hW20 : (0 : ℝ) < (2 : ℝ) ^ (w / 2) := by positivity
  have hD0 : 0 ≤ Dr := Nat.cast_nonneg _
  set Y0 : ℝ := X / R with hY0
  have hY0big : 8 * ((A : ℝ) + 1) * Bn * dn * |(N₀ : ℝ)| * Kr * R ^ 3 < Y0 := by
    rw [hY0, lt_div_iff₀ hR0]
    calc 8 * ((A : ℝ) + 1) * Bn * dn * |(N₀ : ℝ)| * Kr * R ^ 3 * R =
        8 * ((A : ℝ) + 1) * Bn * dn * |(N₀ : ℝ)| * Kr * R ^ 4 := by ring
      _ < X := hXbig
  have hC8 : 8 ≤ 8 * ((A : ℝ) + 1) * Bn * dn * |(N₀ : ℝ)| * Kr := by
    have h1 : 1 ≤ ((A : ℝ) + 1) * Bn := one_le_mul_of_one_le_of_one_le hA1 hB1
    have h2 : 1 ≤ ((A : ℝ) + 1) * Bn * dn := one_le_mul_of_one_le_of_one_le h1 hd1
    have h3 : 1 ≤ ((A : ℝ) + 1) * Bn * dn * |(N₀ : ℝ)| := one_le_mul_of_one_le_of_one_le h2 hN1
    have h4 : 1 ≤ ((A : ℝ) + 1) * Bn * dn * |(N₀ : ℝ)| * Kr :=
      one_le_mul_of_one_le_of_one_le h3 hK1
    have e : 8 * ((A : ℝ) + 1) * Bn * dn * |(N₀ : ℝ)| * Kr =
        8 * (((A : ℝ) + 1) * Bn * dn * |(N₀ : ℝ)| * Kr) := by ring
    rw [e]; linarith
  have hR3 : R ≤ R ^ 3 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 3 := pow_le_pow_right₀ hR1 (by norm_num)
  have h8R : 8 * R ^ 3 ≤ 8 * ((A : ℝ) + 1) * Bn * dn * |(N₀ : ℝ)| * Kr * R ^ 3 :=
    mul_le_mul_of_nonneg_right hC8 (by positivity)
  have hR30 : 0 ≤ R ^ 3 := by positivity
  have hY0R : R ≤ Y0 := by linarith
  have hY03 : 3 ≤ Y0 := by linarith
  have hY0X : Y0 ≤ X := div_le_self hX0.le hR1
  have hY01 : 1 ≤ Y0 := by linarith
  -- the frequency `λ`
  have hiw : ∀ l, ostW L ≤ i l := fun l => (Finset.mem_Ico.mp (hi l)).1
  have hlam : |ostLam a i kk| ≤ 2 * r * Kr / (2 : ℝ) ^ (w / 2) := ostLam_abs_le hb i kk hiw hkk
  have hrD : (r : ℝ) ≤ Dr := by rw [hDr]; exact_mod_cast hr
  have hlamε : |ostLam a i kk| ≤ 2 * Dr * Kr / (2 : ℝ) ^ (w / 2) := by
    refine hlam.trans ?_
    apply div_le_div_of_nonneg_right _ hW20.le
    have := mul_le_mul_of_nonneg_right hrD (by linarith : (0 : ℝ) ≤ Kr)
    nlinarith
  have hpert := ost_mp_pert (A1 := (A : ℝ) + 1) (Bn := Bn) (dn := dn) (N := |(N₀ : ℝ)|)
    (C₁' := max C₁ 1) (Dr := Dr) (Kr := Kr) (R := R) (W2 := (2 : ℝ) ^ (w / 2)) (s := s)
    hA1 hB1 hd1 hN1 (le_max_right _ _) hD0 hK1 hR1 hW20 hE2
  -- the phase polynomial
  set θ : ℝ := ostLam a i kk + k * alpha a / dn with hθ
  set Q := ostPhasePoly G Bn dn θ b aa with hQ
  have hQdeg : Q.natDegree ≤ s := ostPhasePoly_natDegree G Bn dn θ b aa hP1 hGdeg
  have hQcoeff := ostPhasePoly_coeff G Bn dn θ b aa hP1
  rw [← hN₀def] at hQcoeff
  obtain ⟨γ, hγ, hRγ, hgapγ⟩ := ost_mp_gap hb hP1 hB hd hN₀ i kk hi k aa hkk hk hne hrD hlamε hK1
    hR1 hpert (le_max_left C₁ 1) hX0 hY0 hqL hE2 hY0big hY01
  rw [← hθ, ← hQcoeff] at hgapγ
  have hfl : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX0.le
  have hsum := hdy (X := X) (Y0 := Y0) (R := R) (γ := γ) 0 hY03 hY0X hR2 hY0R hγ hRγ Q hQdeg
    hgapγ (ostWeight prime) 1 ⌊X⌋₊ hfl
  -- the sample mean
  have hcard := ostSample_card_pos prime (by linarith : (2 : ℝ) ≤ X)
  have hcardR : (0 : ℝ) < (ostSample prime X).card := by exact_mod_cast hcard
  have hlow := ost_card_lower prime hX3
  have hmean : ‖ostMeanC prime X (fun n =>
        eR ((ostLam a i kk + k * alpha a / dAlpha a A) * (ostV P b n : ℝ) +
          (aa : ℝ) * n / (ostB P * dAlpha a A : ℕ)))‖ =
      ‖∑ n ∈ Icc 1 ⌊X⌋₊, ((ostWeight prime).value n : ℂ) * GelfondSarnak.e (Q.eval (n : ℝ))‖ /
        (ostSample prime X).card := by
    unfold ostMeanC
    rw [norm_div, Complex.norm_natCast, ← ost_sample_sum prime hX0.le, ostFullCut_indices hX0.le]
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hQ, ostPhasePoly_eval G Bn dn hB θ b aa P hGeval n, eR_eq_e]
  rw [hmean]
  have hfin := ost_final_bound (c' := c') (cs := cs) (K' := K') hX3 hR1 hY0 hY0R hlow hcardR
    (min_le_left _ _) (min_le_right _ _) hK' hsum
  refine hfin.trans ?_
  have hRcs := ost_R_rpow_le hP1 w hcs0.le (by linarith [min_le_right c' (1 / 4)])
  have hlogL : Real.log X ≤ L / c₁ := by rw [le_div_iff₀ hc₁]; linarith
  have hlogpow : Real.log X ^ (Aexp + 2) ≤ (1 / c₁) ^ (Aexp + 2) * (L : ℝ) ^ (Aexp + 2) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    rw [one_div_mul_eq_div]; exact hlogL
  set c₃ : ℝ := cs * Real.log 2 / (200 * s) with hc₃
  have hexp : Real.exp (c₃ * w) * Real.exp (-(2 * c₃) * w) = Real.exp (-(c₃ * w)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hRcs0 : 0 ≤ R ^ (-cs) := (Real.rpow_pos_of_pos hR0 _).le
  calc 9 * (2 + 4 * K') * 3 ^ (Aexp + 1) * Real.log X ^ (Aexp + 2) * R ^ (-cs)
      ≤ 9 * (2 + 4 * K') * 3 ^ (Aexp + 1) * ((1 / c₁) ^ (Aexp + 2) * Real.exp (c₃ * w)) *
          (2 * Real.exp (-(2 * c₃) * w)) := by
        gcongr
        exact hlogpow.trans (mul_le_mul_of_nonneg_left hE7 (by positivity))
    _ = 9 * (2 + 4 * K') * 3 ^ (Aexp + 1) * (1 / c₁) ^ (Aexp + 2) * 2 *
          (Real.exp (c₃ * w) * Real.exp (-(2 * c₃) * w)) := by ring
    _ = _ := by rw [hexp]

/-- Paper: `cllt:o-llt`, proof, (cllt:o-momphase). -/
theorem ostMomPhase_holds : OstMomPhaseStatement := by
  intro a A hb hdens P hPint hP1 hlead C₀ hC₀
  set s := P.natDegree with hsdef
  have hB : 0 < ostB P := Nat.factorial_pos _
  have hd : 0 < dAlpha a A := cost_dAlpha_pos hb
  obtain ⟨G, hGdeg, hGeval, hGlead⟩ := ost_lead_poly P hPint
  have hN₀ : G.coeff s ≠ 0 := by
    intro h0
    have h1 : ((G.coeff s : ℤ) : ℚ) = 0 := by rw [h0]; simp
    rw [hGlead] at h1
    have hf : (0 : ℚ) < (P.natDegree.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
    have := mul_pos hf hlead
    linarith
  obtain ⟨K', c', Aexp, hK', hc', hdy⟩ := ost_dyadic_minor s hP1
  obtain ⟨c₁, C₁, X₁, hc₁, hcut⟩ := ostCutOrder_holds a A hb s hP1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hP1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcs0 : 0 < min c' (1 / 4) := lt_min hc' (by norm_num)
  have hc₃ : 0 < min c' (1 / 4) * Real.log 2 / (200 * s) := by positivity
  have hN1 : (1 : ℝ) ≤ |((G.coeff s : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN₀
  have hC₁'1 : (1 : ℝ) ≤ max C₁ 1 := le_max_right _ _
  obtain ⟨L₀, hL₀3, hev⟩ := ost_mom_eventually s hP1
    (C₂ := 16 * ((A : ℝ) + 1) * (ostB P) * (dAlpha a A) * |((G.coeff s : ℤ) : ℝ)| ^ 2 *
      (max C₁ 1 + 1))
    (C₅ := 8 * ((A : ℝ) + 1) * (ostB P) * (dAlpha a A) * |((G.coeff s : ℤ) : ℝ)|)
    (C₁' := max C₁ 1) (c₃ := min c' (1 / 4) * Real.log 2 / (200 * s)) (Aexp + 2)
    (by positivity) (by positivity) (by positivity) hc₃
  refine ⟨min c' (1 / 4) * Real.log 2 / (200 * s),
    9 * (2 + 4 * K') * 3 ^ (Aexp + 1) * (1 / c₁) ^ (Aexp + 2) * 2,
    max (max X₁ 3) (Real.exp (L₀ / c₁)), hc₃, ?_⟩
  intro prime X hX b _hbX r hr i hi kk hkk k hk hne aa
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX0 : 0 < X := by linarith
  obtain ⟨-, hqL2, hL1, hL2⟩ := hcut X hXX₁
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX3
  have hLL₀ : L₀ ≤ ostCut a s X := by
    have h1 : L₀ / c₁ ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]; exact le_trans (le_max_right _ _) hX
    have h2 : (L₀ : ℝ) ≤ ostCut a s X := by
      rw [div_le_iff₀ hc₁] at h1; linarith
    exact_mod_cast h2
  obtain ⟨hE1, hE2, hE5, hE7⟩ := hev _ hLL₀
  have hK1 : 1 ≤ (ostKc (ostCut a s X) : ℝ) := ost_K_one _
  have he₁1 : 1 ≤ ostW (ostCut a s X) / (100 * s) :=
    (Nat.one_le_div_iff (by positivity)).mpr (by omega)
  have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (ostW (ostCut a s X) / (100 * s)) := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ (ostW (ostCut a s X) / (100 * s)) := pow_le_pow_right₀ (by norm_num) he₁1
    simpa using this
  have hR1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ostW (ostCut a s X) / (100 * s)) := by linarith
  have hR0 : (0 : ℝ) < (2 : ℝ) ^ (ostW (ostCut a s X) / (100 * s)) := by linarith
  have hXexp : Real.exp (ostCut a s X / max C₁ 1) ≤ X := by
    have : ((ostCut a s X : ℕ) : ℝ) / max C₁ 1 ≤ Real.log X := by
      rw [div_le_iff₀ (by linarith)]
      have : C₁ * Real.log X ≤ max C₁ 1 * Real.log X :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      linarith
    calc Real.exp (ostCut a s X / max C₁ 1) ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr this
      _ = X := Real.exp_log hX0
  exact ost_mp_final hb hP1 hB hd hGdeg hGeval hN₀ hK' hc' hdy hX3 hqL2 hL1 hc₁ hlogX hK1 hR2
    (lt_of_lt_of_le hE5 hXexp) hE2 hE7 r hr i hi kk hkk k hk hne aa

end GelfondSarnak.LocalLaws
