import GelfondSarnak.PisotNumeration.CSmp3RootLead
import GelfondSarnak.PisotNumeration.CSmp2Datum

/-!
# The root test in Type I

Paper, proof of Proposition `c:arithmetic-sampling`, paragraph "The root test and the
original offsets": "In Type I the multiplier is at most `N^{1/1000}`; the sum is small in
absolute value and the target dominates, proving the root test."

`csmp3_root_typeI`: for one group (`ng = 1`) and a common leading coefficient `λ` with
`λ_min ≤ |λ| ≤ N^{1/100}`, every datum passes `CSampRootTest` (the expression is
`λΛ` with `N^{−1/4} ≤ |Λ| ≤ N^{−1/6}`, so `N^{−1/2} ≤ |λΛ| ≤ 1/2`).
`csmp3_root_typeI_datum`: the same for the sampled datum `csmp2Datum` with
`|m|^s ≤ N^{1/1000}` and `|a_s| ≤ B_p N^{1/1000}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The root expression of `CUpRootTest` at the scaled coordinates. -/
theorem csmp3_root_expr (c lam₁ lam₂ : ℝ) (b b' s : ℕ) (k ℓ : Fin (dimP β) → ℤ) :
    ((1 : ℕ) : ℝ) ^ s * (cupRow k (fun m => lam₁ * csampPt β c b 1 m) +
      cupRow ℓ (fun m => lam₂ * csampPt β c b' 1 m)) =
      lam₂ * ((-(1 / c) / β ^ b') * xiF β ℓ) + lam₁ * ((-(1 / c) / β ^ b) * xiF β k) := by
  rw [csmp3_cupRow_pt, csmp3_cupRow_pt]
  simp only [Nat.cast_one, one_pow, one_mul]
  ring

/-- `N ≤ β^{(r+1)W}` for the upper labels `r > H`. -/
theorem csmp3_upper_pow (hP : IsPisot β) {ε N : ℝ} (hN : N ≤ β ^ (csampH β ε N * csampW β ε N))
    {r : ℕ} (hr : csampH β ε N < r) : N ≤ β ^ ((r + 1) * csampW β ε N) :=
  hN.trans (pow_le_pow_right₀ hP.2.1.le (Nat.mul_le_mul_right _ (by omega)))

/-- Paper: c:arithmetic-sampling, the root test in Type I. -/
theorem csmp3_root_typeI (hP : IsPisot β) {c : Fld β} (hc : (c : ℝ) ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) {lmin : ℝ} (hl : 0 < lmin) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ sh : CSampLocalShape β, sh.ng = 1 →
      (dimP β : ℝ) * sh.υ ≤ 1 / 100 → ∀ D : CSampLocalDatum sh,
        lmin ≤ |D.lead sh.g₀| → |D.lead sh.g₀| ≤ N ^ (1 / 100 : ℝ) →
        CSampRootTest c sh ε N D := by
  obtain ⟨N₁, hN₁1, hΛ⟩ := csmp3_Lambda_bounds hP hc hε hε1
  obtain ⟨N₂, -, hpow⟩ := csmp3_pow_facts hP hε 0
  have ev := (eventually_ge_atTop (max N₁ N₂)).and <|
    (csamp_ev_mul_le (1 / lmin) (p := -(1 / 2 : ℝ)) (q := -(1 / 4)) (by norm_num)).and
    (csamp_ev_mul_le 2 (p := 1 / 100 + -(1 / 6 : ℝ)) (q := 0) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh hng hdυ D hl1 hl2 => ?_⟩
  obtain ⟨hNm, e1, e2⟩ := hN₀ N hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hNm
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hNm
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, hHW, -⟩ := hpow N hN2
  intro i r hr _ k hk ℓ hℓ0 hℓ
  have hi : i = sh.g₀ := Fin.ext (by have := i.2; have := sh.g₀.2; omega)
  subst hi
  rw [csmp3_root_expr]
  obtain ⟨hlo, hup⟩ := hΛ N hN1 sh.υ sh.υ_pos.le hdυ _ (csmp3_upper_pow hP hHW hr) 1 zero_le_one
    le_rfl k ℓ hk hℓ0 hℓ
  set Λ := (-(1 / (c : ℝ)) / β ^ csampRstar β ε N) * xiF β ℓ +
    1 * ((-(1 / (c : ℝ)) / β ^ ((r + 1) * csampW β ε N)) * xiF β k) with hΛdef
  have heq : D.lead sh.g₀ * ((-(1 / (c : ℝ)) / β ^ csampRstar β ε N) * xiF β ℓ) +
      D.lead sh.g₀ * ((-(1 / (c : ℝ)) / β ^ ((r + 1) * csampW β ε N)) * xiF β k) =
      D.lead sh.g₀ * Λ := by rw [hΛdef]; ring
  rw [heq]
  have habs : |D.lead sh.g₀ * Λ| = |D.lead sh.g₀| * |Λ| := abs_mul _ _
  have hsmall : |D.lead sh.g₀ * Λ| ≤ 1 / 2 := by
    rw [habs]
    have h1 : |D.lead sh.g₀| * |Λ| ≤ N ^ (1 / 100 : ℝ) * N ^ (-(1 / 6 : ℝ)) :=
      mul_le_mul hl2 hup (abs_nonneg _) (by positivity)
    rw [← Real.rpow_add hN0] at h1
    rw [Real.rpow_zero] at e2
    linarith
  rw [GelfondSarnak.TestGeometry.circleNorm_eq_abs_of_abs_le_half hsmall, habs]
  have h1 : lmin * N ^ (-(1 / 4 : ℝ)) ≤ |D.lead sh.g₀| * |Λ| :=
    mul_le_mul hl1 hlo (by positivity) (abs_nonneg _)
  have h2 : N ^ (-(1 / 2 : ℝ)) ≤ lmin * N ^ (-(1 / 4 : ℝ)) := by
    have : 1 / lmin * N ^ (-(1 / 2 : ℝ)) * lmin = N ^ (-(1 / 2 : ℝ)) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right e1 hl.le]
  linarith

/-- Paper: c:arithmetic-sampling, the root test in Type I for the sampled datum: one group,
the multiplier `m` with `|m|^s ≤ N^{1/1000}` and the leading coefficient `a_s/B_p` with
`|a_s| ≤ B_p N^{1/1000}`. -/
theorem csmp3_root_typeI_datum (hP : IsPisot β) {c : Fld β} (hc : (c : ℝ) ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (Bp : ℕ) (hBp : 0 < Bp) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ sh : CSampLocalShape β, sh.ng = 1 →
      (dimP β : ℝ) * sh.υ ≤ 1 / 100 → ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        |((pp.a sh.s : ℤ) : ℝ)| ≤ Bp * N ^ (1 / 1000 : ℝ) →
        |(pp.mm sh.g₀ : ℝ)| ^ sh.s ≤ N ^ (1 / 1000 : ℝ) →
        ∀ (y : ℤ) (u : ℕ) (hu : 1 ≤ u), CSampRootTest c sh ε N (csmp2Datum pp y u hu) := by
  have hB0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  obtain ⟨N₁, hN₁⟩ := csmp3_root_typeI hP hc hε hε1 (lmin := 1 / Bp) (by positivity)
  refine ⟨max N₁ 1, fun N hN sh hng hdυ pp hpB ha hm y u hu => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  refine hN₁ N (le_trans (le_max_left _ _) hN) sh hng hdυ _ ?_ ?_
  · change 1 / (Bp : ℝ) ≤ |(pp.a sh.s : ℝ) / pp.Bp * (pp.mm sh.g₀ : ℝ) ^ sh.s|
    rw [hpB, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have h1 : (1 : ℝ) ≤ |(pp.a sh.s : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs pp.lead_ne
    have h2 : (1 : ℝ) ≤ |(pp.mm sh.g₀ : ℝ)| ^ sh.s := by
      refine one_le_pow₀ ?_
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (pp.mm_ne _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hB0, one_div_mul_cancel hB0.ne']
    nlinarith
  · change |(pp.a sh.s : ℝ) / pp.Bp * (pp.mm sh.g₀ : ℝ) ^ sh.s| ≤ N ^ (1 / 100 : ℝ)
    rw [hpB, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have h1 : |(pp.a sh.s : ℝ)| / Bp ≤ N ^ (1 / 1000 : ℝ) := by
      rw [div_le_iff₀ hB0]; linarith
    calc |(pp.a sh.s : ℝ)| / Bp * |(pp.mm sh.g₀ : ℝ)| ^ sh.s
        ≤ N ^ (1 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ) :=
          mul_le_mul h1 hm (by positivity) (by positivity)
      _ = N ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ N ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

end GelfondSarnak.PisotNumeration
