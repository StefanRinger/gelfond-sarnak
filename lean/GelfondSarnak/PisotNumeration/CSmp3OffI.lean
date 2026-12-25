import GelfondSarnak.PisotNumeration.CSmp3OffGood

/-!
# Test 4 (original offsets), assembly and Type I

Paper, proof of Proposition `c:arithmetic-sampling`, the original offsets: "In Type I its
small absolute size and the norm bound prove this directly. … When `s = 1`, the set `S` is a
singleton and this fourth test is empty."

* `csmp3_offset_test`: domination (`csmp3_offset_dom`) plus the separation condition for
  every `j ≠ j_*` give `CSampOffsetTest` (with `C_dom ≥ 2`, `C_F ≥ 1`,
  `2⌊N²⌋/Y ≤ C₁Q^{−1}`).
* `csmp3_offset_trivial`: a single copy.
* `csmp3_offSep_typeI`: the separation condition from absolute values in Type I
  (`|m|^s, |a_s|/B_p, j ≤ N^{1/1000}`, distinct copies).
* `csmp3_offset_typeI`: test 4 in Type I.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Test 4 is empty for a single copy. -/
theorem csmp3_offset_trivial (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ)
    (data : CSampLocalData sh) (h1 : ∀ j : Fin sh.nS, j = sh.jstar) :
    CSampOffsetTest c sh ε N data := fun j hj => absurd (h1 j) hj

/-- Paper: c:arithmetic-sampling, test 4 from domination and separation. -/
theorem csmp3_offset_test (hP : IsPisot β) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε)
    (hεs : ε ≤ csmp3EpsOff s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (c : Fld β) (sh : CSampLocalShape β), sh.s = s →
      2 ≤ sh.Cdom → 1 ≤ sh.CF → ∀ (pp : CSmp2Poly sh),
      (∀ j, j ≠ sh.jstar → csmp3OffSep (c : ℝ) ε N pp j) →
      ∀ (Jg : Finset ℤ) (U : ℕ) {Y : ℝ} (hY : 0 < Y) (w : ℤ → ℤ → ℝ)
        (hw : ∀ y u, 0 ≤ w y u), (∀ y ∈ Jg, cupRealMean U (w y) ≤ 2) →
      ∀ (A₀ : ℤ) (L : ℕ), N ^ (2 : ℝ) ≤ L → (L : ℝ) ≤ Y →
        (∀ y ∈ Jg, A₀ ≤ y ∧ y < A₀ + L) →
        2 * (⌊N ^ 2⌋₊ : ℝ) / Y ≤ sh.C₁ * csampQ β ε N ^ (-1 : ℝ) →
        CSampOffsetTest c sh ε N (csmp2Data pp Jg U Y hY.le w hw) := by
  obtain ⟨N₀, hgood⟩ := csmp3_offLaw_good hP hs hε hεs
  refine ⟨N₀, fun N hN c sh hsh hCdom hCF pp hsep Jg U Y hY w hw hwm A₀ L hL hLY hJ hC₁ =>
    fun j hj => ⟨csmp3OffLaw c ε N pp j A₀ L, hgood N hN c sh hsh hCF pp j (hsep j hj) A₀ L hL,
      fun S hS => ?_⟩⟩
  refine (csmp3_offset_dom c ε N pp Jg U hY w hw hwm A₀ L hLY hJ j S hS).trans ?_
  have h0 : 0 ≤ (csmp3OffLaw c ε N pp j A₀ L S).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- Paper: c:arithmetic-sampling, test 4 in Type I: the separation condition from absolute
values. -/
theorem csmp3_offSep_typeI (hP : IsPisot β) (hd : 2 ≤ dimP β) {c : ℝ} (hc : c ≠ 0) {s : ℕ}
    (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (Bp : ℕ) (hBp : 0 < Bp) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β), sh.s = s →
      ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        |((pp.a sh.s : ℤ) : ℝ)| ≤ Bp * N ^ (1 / 1000 : ℝ) →
        |(pp.mm sh.g₀ : ℝ)| ^ sh.s ≤ N ^ (1 / 1000 : ℝ) →
        (∀ j, (pp.jj j : ℝ) ≤ N ^ (1 / 1000 : ℝ)) → Function.Injective pp.jj →
        ∀ j, j ≠ sh.jstar → csmp3OffSep c ε N pp j := by
  have hB0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  obtain ⟨N₁, hN₁1, hΛ⟩ := csmp3_Lambda_bounds hP hc hε hε1
  obtain ⟨N₂, -, hpow⟩ := csmp3_pow_facts hP hε 0
  have hη0 := csep_etaStar_pos hP hd
  have hdη := csep_d_etaStar_le hP hd
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hb := csmp3BOff_le (s := s) (by omega)
  have ev := (eventually_ge_atTop (max N₁ N₂)).and <|
    (csamp_ev_mul_le Bp (p := -(1 / 2 : ℝ)) (q := -(1 / 4)) (by norm_num)).and
    (csamp_ev_mul_le (2 * (s - 1).factorial * s) (p := 1 / 100 + 3 / 1000 + -(1 / 6 : ℝ))
      (q := 0) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh hsh pp hpB ha hm hjj hinj j hj => ?_⟩
  obtain ⟨hNm, e1, e2⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNm
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  obtain ⟨-, -, hHW, -, -, hQ1, hQN, -⟩ := hpow N (le_trans (le_max_right _ _) hNm)
  intro k hk hkQ q hq1 hq
  -- size of `θ_k`
  have hkb : ∀ m, |(k m : ℝ)| ≤ N ^ (ε * csampEtaStar β) := fun m =>
    (calg_abs_le_norm k m).trans (hkQ.trans (by
      rw [Real.rpow_mul hN0.le]
      exact Real.rpow_le_rpow (by linarith) hQN hη0.le))
  obtain ⟨hlo, hup⟩ := hΛ N hNN₁ (ε * csampEtaStar β) (by positivity)
    (by nlinarith) _ hHW 0 le_rfl zero_le_one k k hkb hk hkb
  simp only [zero_mul, add_zero] at hlo hup
  set θ := (-(1 / c) / β ^ csampRstar β ε N) * xiF β k with hθ
  -- the remaining factor
  set F := (pp.a sh.s : ℝ) / pp.Bp * sh.s * (pp.mm sh.g₀ : ℝ) ^ (sh.s - 1) *
    ((pp.jj j : ℝ) - pp.jj sh.jstar) with hF
  have hcoef : csmp3OffCoef c ε N pp j k = θ * F := rfl
  have ha1 : (1 : ℝ) ≤ |(pp.a sh.s : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs pp.lead_ne
  have hm1 : (1 : ℝ) ≤ |(pp.mm sh.g₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (pp.mm_ne _)
  have hj1 : (1 : ℝ) ≤ |(pp.jj j : ℝ) - pp.jj sh.jstar| := by
    have hne : pp.jj j ≠ pp.jj sh.jstar := fun h => hj (hinj h)
    have : ((pp.jj j : ℤ) - pp.jj sh.jstar) ≠ 0 := by omega
    have h2 := Int.one_le_abs this
    have : |((pp.jj j : ℤ) - pp.jj sh.jstar : ℤ)| = |((pp.jj j : ℝ) - pp.jj sh.jstar)| := by
      push_cast; rfl
    rw [← this]; exact_mod_cast h2
  have hjN : |(pp.jj j : ℝ) - pp.jj sh.jstar| ≤ N ^ (1 / 1000 : ℝ) := by
    rw [abs_le]
    have h1 := hjj j; have h2 := hjj sh.jstar
    have h3 : (0 : ℝ) ≤ pp.jj j := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ pp.jj sh.jstar := Nat.cast_nonneg _
    constructor <;> linarith
  have hmpow : |(pp.mm sh.g₀ : ℝ)| ^ (sh.s - 1) ≤ N ^ (1 / 1000 : ℝ) :=
    (pow_le_pow_right₀ hm1 (Nat.sub_le _ _)).trans hm
  have hmpow1 : (1 : ℝ) ≤ |(pp.mm sh.g₀ : ℝ)| ^ (sh.s - 1) := one_le_pow₀ hm1
  have hFabs : |F| = |(pp.a sh.s : ℝ)| / Bp * s * |(pp.mm sh.g₀ : ℝ)| ^ (sh.s - 1) *
      |(pp.jj j : ℝ) - pp.jj sh.jstar| := by
    rw [hF, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, hpB, Nat.abs_cast, Nat.abs_cast, hsh]
  have hFlo : 1 / (Bp : ℝ) ≤ |F| := by
    rw [hFabs]
    have : 1 / (Bp : ℝ) ≤ |(pp.a sh.s : ℝ)| / Bp := by
      rw [div_le_div_iff_of_pos_right hB0]; exact ha1
    calc 1 / (Bp : ℝ) ≤ |(pp.a sh.s : ℝ)| / Bp * 1 * 1 * 1 := by simpa using this
      _ ≤ _ := by gcongr
  have hFup : |F| ≤ s * N ^ (3 / 1000 : ℝ) := by
    rw [hFabs]
    have h1 : |(pp.a sh.s : ℝ)| / Bp ≤ N ^ (1 / 1000 : ℝ) := by
      rw [div_le_iff₀ hB0]; linarith
    calc |(pp.a sh.s : ℝ)| / Bp * s * |(pp.mm sh.g₀ : ℝ)| ^ (sh.s - 1) *
          |(pp.jj j : ℝ) - pp.jj sh.jstar|
        ≤ N ^ (1 / 1000 : ℝ) * s * N ^ (1 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ) := by gcongr
      _ = s * N ^ (3 / 1000 : ℝ) := by
          rw [show (3 / 1000 : ℝ) = 1 / 1000 + 1 / 1000 + 1 / 1000 by norm_num, ← hNa, ← hNa]
          ring
  have hθF : |θ * F| = |θ| * |F| := abs_mul _ _
  have hsh' : ((sh.s - 1 - 1 : ℕ) : ℝ) ≤ 1 / (csmp3BOff s) * (1 / 100) := by
    have hb0 := csmp3BOff_pos (s := s) (by omega)
    rw [hsh]
    have : ((s - 1 - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : s - 1 - 1 ≤ s)
    unfold csmp3BOff at hb0 ⊢
    have hk := csmp3Kappa_le (s := s) (by omega)
    have hk0 := csmp3Kappa_pos (s := s) (by omega)
    rw [one_div_div]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    nlinarith
  refine csmp3_sep_of_abs (s' := sh.s - 1) (b := csmp3BOff sh.s) ?_ ?_ q hq1 hq
  · rw [hcoef, hθF]
    have : N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) * (1 / Bp) := by
      rw [mul_one_div, le_div_iff₀ hB0]; linarith
    calc N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) * (1 / Bp) := this
      _ ≤ |θ| * |F| := mul_le_mul hlo hFlo (by positivity) (abs_nonneg _)
  · rw [hcoef, hθF, hsh]
    have hexp : N ^ (csmp3BOff s * ((s - 1 - 1 : ℕ) : ℝ)) ≤ N ^ (1 / 100 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      have hb0 := csmp3BOff_pos (s := s) (by omega)
      rw [hsh] at hsh'
      have := mul_le_mul_of_nonneg_left hsh' hb0.le
      rw [← mul_assoc, mul_one_div_cancel hb0.ne', one_mul] at this
      exact this
    calc ((s - 1).factorial : ℝ) * N ^ (csmp3BOff s * ((s - 1 - 1 : ℕ) : ℝ)) * (|θ| * |F|)
        ≤ ((s - 1).factorial : ℝ) * N ^ (1 / 100 : ℝ) *
            (N ^ (-(1 / 6 : ℝ)) * (s * N ^ (3 / 1000 : ℝ))) := by
          have hA : |θ| * |F| ≤ N ^ (-(1 / 6 : ℝ)) * (s * N ^ (3 / 1000 : ℝ)) :=
            mul_le_mul hup hFup (abs_nonneg _) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hA
            (by positivity) (by positivity)
      _ = (2 * (s - 1).factorial * s) * N ^ (1 / 100 + 3 / 1000 + -(1 / 6 : ℝ)) / 2 := by
          rw [← hNa, ← hNa]; ring
      _ ≤ 1 / 2 := by
          rw [Real.rpow_zero] at e2
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          calc 2 * ((s - 1).factorial : ℝ) * s * N ^ (1 / 100 + 3 / 1000 + -(1 / 6 : ℝ))
              ≤ 1 := e2
            _ = 1 / 2 * 2 := by norm_num

/-- Paper: c:arithmetic-sampling, test 4 in Type I. -/
theorem csmp3_offset_typeI (hP : IsPisot β) (hd : 2 ≤ dimP β) {c : Fld β} (hc : (c : ℝ) ≠ 0)
    {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ csmp3EpsOff s) (Bp : ℕ)
    (hBp : 0 < Bp) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β), sh.s = s →
      2 ≤ sh.Cdom → 1 ≤ sh.CF → ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        |((pp.a sh.s : ℤ) : ℝ)| ≤ Bp * N ^ (1 / 1000 : ℝ) →
        |(pp.mm sh.g₀ : ℝ)| ^ sh.s ≤ N ^ (1 / 1000 : ℝ) →
        (∀ j, (pp.jj j : ℝ) ≤ N ^ (1 / 1000 : ℝ)) → Function.Injective pp.jj →
      ∀ (Jg : Finset ℤ) (U : ℕ) {Y : ℝ} (hY : 0 < Y) (w : ℤ → ℤ → ℝ)
        (hw : ∀ y u, 0 ≤ w y u), (∀ y ∈ Jg, cupRealMean U (w y) ≤ 2) →
      ∀ (A₀ : ℤ) (L : ℕ), N ^ (2 : ℝ) ≤ L → (L : ℝ) ≤ Y →
        (∀ y ∈ Jg, A₀ ≤ y ∧ y < A₀ + L) →
        2 * (⌊N ^ 2⌋₊ : ℝ) / Y ≤ sh.C₁ * csampQ β ε N ^ (-1 : ℝ) →
        CSampOffsetTest c sh ε N (csmp2Data pp Jg U Y hY.le w hw) := by
  have hε1 : ε ≤ 1 / 100 := by
    have h1 := csmp3Kappa_le (s := s) (by omega)
    have h2 := csmp3Kappa_pos (s := s) (by omega)
    unfold csmp3EpsOff at hεs
    have : csmp3Kappa s / (40 * s * 2 ^ s) ≤ csmp3Kappa s := by
      refine div_le_self h2.le ?_
      have : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
      have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  obtain ⟨N₁, h1⟩ := csmp3_offset_test hP hs hε hεs
  obtain ⟨N₂, h2⟩ := csmp3_offSep_typeI hP hd hc hs hε hε1 Bp hBp
  refine ⟨max N₁ N₂, fun N hN sh hsh hCdom hCF pp hpB ha hm hjj hinj Jg U Y hY w hw hwm A₀ L
    hL hLY hJ hC₁ => ?_⟩
  exact h1 N (le_trans (le_max_left _ _) hN) c sh hsh hCdom hCF pp
    (h2 N (le_trans (le_max_right _ _) hN) sh hsh pp hpB ha hm hjj hinj) Jg U hY w hw hwm A₀ L
    hL hLY hJ hC₁

end GelfondSarnak.PisotNumeration
