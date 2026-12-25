import GelfondSarnak.AutomaticOrbits.AperiodicStatements
import GelfondSarnak.PisotNumeration.CAperKatai

/-!
# The centred terms, by Kátai's criterion

Paper: proof of `b:aperiodic-orbit` ("Every term with one `C_{A_*}` and other ordinary automatic
outputs is of the form of Proposition `b:fixed-dilation-correlation`. Multiply this term by `1_I`
and normalize it by a fixed constant to have modulus at most one. For a pair `p > p'` the new
interval restriction in Lemma `a:katai` is the intersection of `[1, X/p]`, `I/p` and `I/p'`, an
interval. Thus by Proposition `b:fixed-dilation-correlation` at `θ = 0`, the sum of this term
against `u` is `o(X)` uniformly in the shifts, interval and orbit point. This step works for every
bounded multiplicative function.").

* `aper_fdProduct_norm_le`: `|𝓑(n)| ≤ 2`.
* `aper_dilation_interval`: the intersection of the dilated intervals is an interval.
* `aperBalanced_of : FixedDilationCorrelationStatement → AperBalancedStatement`, with
  `PisotNumeration.caper_katai` (Lemma `a:katai`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped ComplexConjugate

/-- `|𝓑(n)| ≤ 2` for output rows of modulus at most one. -/
theorem aper_fdProduct_norm_le {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a) {S : Fin t → Type}
    [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] {M : ∀ a, Automaton (q a) (S a)}
    (F : ∀ a, ResetFrame (M a)) (sel : Fin t) (structured : Fin t → Bool)
    (o : ∀ a, S a → ℂ) (ho : ∀ a s, ‖o a s‖ ≤ 1) (P : Polynomial ℚ) (b : Fin t → ℤ) (n : ℕ) :
    ‖fdProduct hq F sel structured o P b n‖ ≤ 2 := by
  have hA : ∀ a (y : ℕ), ‖(M a).lsdOutput (hq a) (o a) y‖ ≤ 1 := fun a y => ho a _
  have hV : ∀ a (y : ℕ), ‖autStructuredMean (F a) (hq a) (o a) y‖ ≤ 1 :=
    fun a y => (F a).norm_paddedWordMean_le (hq a) _ (o a) 1 (ho a) _
  unfold fdProduct
  split_ifs
  · rw [norm_mul]
    have h1 : ‖autBalanced (F sel) (hq sel) (o sel) (intEval P n + b sel).toNat‖ ≤ 2 := by
      unfold autBalanced
      refine (norm_sub_le _ _).trans ?_
      linarith [hA sel (intEval P n + b sel).toNat, hV sel (intEval P n + b sel).toNat]
    have h2 : ‖∏ a ∈ Finset.univ.erase sel,
        (if structured a then autStructuredMean (F a) (hq a) (o a) (intEval P n + b a).toNat
          else (M a).lsdOutput (hq a) (o a) (intEval P n + b a).toNat)‖ ≤ 1 := by
      refine (Finset.norm_prod_le _ _).trans ?_
      apply Finset.prod_le_one₀ (fun a _ => norm_nonneg _)
      intro a _
      split_ifs
      · exact hV a _
      · exact hA a _
    calc _ ≤ 2 * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  · simp

/-- `⌈a/p⌉ ≤ m ↔ a ≤ pm`. -/
theorem aper_ceil_div_le_iff (a p m : ℕ) (hp : 0 < p) : (a + p - 1) / p ≤ m ↔ a ≤ p * m := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul, mul_comm m p]
  omega

/-- The intersection of `[1, K]` with `I/p` and `I/p'` (`p' < p`), `I = [m₁, m₂]`, is an
interval. -/
theorem aper_dilation_interval {p p' K m₁ m₂ : ℕ} (hp' : 0 < p') (hpp : p' < p) :
    (Finset.Icc 1 K).filter (fun m => (m₁ ≤ p * m ∧ p * m ≤ m₂) ∧ (m₁ ≤ p' * m ∧ p' * m ≤ m₂)) =
      Finset.Icc (max 1 ((m₁ + p' - 1) / p')) (min K (m₂ / p)) := by
  have hp : 0 < p := by omega
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff]
  rw [aper_ceil_div_le_iff _ _ _ hp', Nat.le_div_iff_mul_le hp, mul_comm m p]
  have h1 : p' * m ≤ p * m := Nat.mul_le_mul_right m hpp.le
  constructor
  · rintro ⟨⟨h1m, hmK⟩, ⟨-, hpm⟩, ⟨hm₁, -⟩⟩
    exact ⟨⟨h1m, hm₁⟩, hmK, hpm⟩
  · rintro ⟨⟨h1m, hm₁⟩, hmK, hpm⟩
    exact ⟨⟨h1m, hmK⟩, ⟨by omega, hpm⟩, ⟨hm₁, by omega⟩⟩

/-- `C N^{1−η} ≤ ε N` for large `N`. -/
theorem aper_eventually_rpow_le {η : ℝ} (hη : 0 < η) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (1 - η) ≤ ε * N := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-η)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (|C| + 1) by positivity))
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsplit : (N : ℝ) ^ (1 - η) = N * (N : ℝ) ^ (-η) := by
    rw [show 1 - η = 1 + -η by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [hsplit]
  have hpow0 : 0 ≤ (N : ℝ) ^ (-η) := Real.rpow_nonneg hNpos.le _
  calc C * (N * (N : ℝ) ^ (-η)) ≤ |C| * (N * (N : ℝ) ^ (-η)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ = N * (|C| * (N : ℝ) ^ (-η)) := by ring
    _ ≤ N * ε := by
        apply mul_le_mul_of_nonneg_left _ hNpos.le
        have h1 : |C| * (N : ℝ) ^ (-η) ≤ (|C| + 1) * (N : ℝ) ^ (-η) :=
          mul_le_mul_of_nonneg_right (by linarith) hpow0
        have h2 : (|C| + 1) * (N : ℝ) ^ (-η) ≤ (|C| + 1) * (ε / (|C| + 1)) :=
          mul_le_mul_of_nonneg_left hN.le (by positivity)
        have h3 : (|C| + 1) * (ε / (|C| + 1)) = ε := by field_simp
        linarith
    _ = ε * N := by ring

/-- The normalized interval-restricted sequence of Lemma `a:katai` for the centred term `𝓑`,
indexed by the shifts and the interval `[m₁, m₂]`, and zero unless the shifts are `≤ N^{B₁}`. -/
def aperKSeq {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a) {S : Fin t → Type}
    [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] {M : ∀ a, Automaton (q a) (S a)}
    (F : ∀ a, ResetFrame (M a)) (sel : Fin t) (structured : Fin t → Bool)
    (o : ∀ a, S a → ℂ) (P : Polynomial ℚ) (B₁ : ℝ) (N : ℕ) (i : (Fin t → ℤ) × ℕ × ℕ)
    (n : ℕ) : ℂ :=
  if (∀ a, |((i.1 a : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁) ∧ i.2.1 ≤ n ∧ n ≤ i.2.2 then
    fdProduct hq F sel structured o P i.1 n / 2 else 0

section KSeq

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a) {S : Fin t → Type}
    [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] {M : ∀ a, Automaton (q a) (S a)}
    (F : ∀ a, ResetFrame (M a)) (sel : Fin t) (structured : Fin t → Bool)
    (o : ∀ a, S a → ℂ) (P : Polynomial ℚ) (B₁ : ℝ)

theorem aperKSeq_of_guard {N : ℕ} {b : Fin t → ℤ} {m₁ m₂ : ℕ}
    (hg : ∀ a, |((b a : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁) (n : ℕ) :
    aperKSeq hq F sel structured o P B₁ N (b, m₁, m₂) n =
      if m₁ ≤ n ∧ n ≤ m₂ then fdProduct hq F sel structured o P b n / 2 else 0 := by
  unfold aperKSeq
  by_cases h : m₁ ≤ n ∧ n ≤ m₂
  · rw [if_pos ⟨hg, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h]

theorem aperKSeq_of_not_guard {N : ℕ} {b : Fin t → ℤ} {m₁ m₂ : ℕ}
    (hg : ¬ ∀ a, |((b a : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁) (n : ℕ) :
    aperKSeq hq F sel structured o P B₁ N (b, m₁, m₂) n = 0 := by
  unfold aperKSeq
  rw [if_neg (fun h' => hg h'.1)]

theorem aperKSeq_norm_le (ho : ∀ a s, ‖o a s‖ ≤ 1) (N : ℕ) (i : (Fin t → ℤ) × ℕ × ℕ) (n : ℕ) :
    ‖aperKSeq hq F sel structured o P B₁ N i n‖ ≤ 1 := by
  unfold aperKSeq
  split_ifs
  · rw [norm_div, Complex.norm_ofNat]
    have := aper_fdProduct_norm_le hq F sel structured o ho P i.1 n
    linarith
  · simp

/-- The pair products of `aperKSeq` on `[1, N/p]` for `p' < p`. -/
theorem aperKSeq_pair_eq {N : ℕ} {b : Fin t → ℤ} {m₁ m₂ : ℕ}
    (hg : ∀ a, |((b a : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁) {p p' : ℕ} (hp' : 0 < p') (hpp : p' < p) :
    ∑ m ∈ Finset.Icc 1 (N / p), aperKSeq hq F sel structured o P B₁ N (b, m₁, m₂) (p * m) *
        conj (aperKSeq hq F sel structured o P B₁ N (b, m₁, m₂) (p' * m)) =
      (∑ m ∈ Finset.Icc (max 1 ((m₁ + p' - 1) / p')) (min (N / p) (m₂ / p)),
        fdProduct hq F sel structured o P b (p * m) *
          conj (fdProduct hq F sel structured o P b (p' * m))) / 4 := by
  rw [← aper_dilation_interval hp' hpp, Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aperKSeq_of_guard hq F sel structured o P B₁ hg, aperKSeq_of_guard hq F sel structured o P B₁ hg]
  by_cases h1 : m₁ ≤ p * m ∧ p * m ≤ m₂ <;> by_cases h2 : m₁ ≤ p' * m ∧ p' * m ≤ m₂
  · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, map_div₀, map_ofNat]
    ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

end KSeq

/-- Paper: proof of `b:aperiodic-orbit`, the centred terms, from Proposition
`b:fixed-dilation-correlation` (first part, `θ = 0`) and Lemma `a:katai`
(`PisotNumeration.caper_katai`). -/
theorem aperBalanced_of (hFD : FixedDilationCorrelationStatement) : AperBalancedStatement := by
  intro t q hq hind S _ _ M F sel structured o ho hzero P hP hdeg hlc u hu hub B₀ hB₀ ε hε
  obtain ⟨p₀, hp₀⟩ := hFD.1 t q hq hind S M F sel P hP hdeg hlc (B₀ + 1) (by linarith)
  set B₁ : ℝ := B₀ + 1 with hB₁
  set bK := aperKSeq hq F sel structured o P B₁ with hbK
  have hbK1 : ∀ N i n, n ∈ Finset.Icc 1 N → ‖bK N i n‖ ≤ 1 :=
    fun N i n _ => aperKSeq_norm_le hq F sel structured o P B₁ ho N i n
  -- the pair estimates for `p' < p`
  have hkey : ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p → ∀ ε' : ℝ, 0 < ε' →
      ∀ᶠ N : ℕ in atTop, ∀ i : (Fin t → ℤ) × ℕ × ℕ,
        ‖∑ m ∈ Finset.Icc 1 (N / max p p'), bK N i (p * m) * conj (bK N i (p' * m))‖ ≤
          ε' * N := by
    intro p p' hp hp' hp₀p' hpp ε' hε'
    obtain ⟨η, C, hη, hbound⟩ := hp₀ p p' hp hp' hp₀p' hpp
    filter_upwards [aper_eventually_rpow_le hη (C / 4) ε' hε', eventually_ge_atTop 2]
      with N hN hN2 i
    obtain ⟨b, m₁, m₂⟩ := i
    rw [max_eq_left hpp.le]
    by_cases hg : ∀ a, |((b a : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁
    · rw [hbK, aperKSeq_pair_eq hq F sel structured o P B₁ hg hp'.pos hpp]
      have hL : 1 ≤ max 1 ((m₁ + p' - 1) / p') := le_max_left _ _
      have hU : ((min (N / p) (m₂ / p) : ℕ) : ℝ) ≤ (N : ℝ) := by
        have : min (N / p) (m₂ / p) ≤ N := (min_le_left _ _).trans (Nat.div_le_self _ _)
        exact_mod_cast this
      have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have h := hbound N hN2' b hg o ho hzero structured 0 _ _ hL hU
      simp only [zero_mul, eR, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
      rw [norm_div, Complex.norm_ofNat]
      calc _ ≤ C * (N : ℝ) ^ (1 - η) / 4 := div_le_div_of_nonneg_right h (by norm_num)
        _ = C / 4 * (N : ℝ) ^ (1 - η) := by ring
        _ ≤ ε' * N := hN
    · rw [hbK]
      simp only [aperKSeq_of_not_guard hq F sel structured o P B₁ hg, zero_mul,
        Finset.sum_const_zero, norm_zero]
      positivity
  have hpair : ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p → p₀ < p' → p ≠ p' →
      ∀ ε' : ℝ, 0 < ε' → ∀ᶠ N : ℕ in atTop, ∀ i : (Fin t → ℤ) × ℕ × ℕ,
        ‖∑ m ∈ Finset.Icc 1 (N / max p p'), bK N i (p * m) * conj (bK N i (p' * m))‖ ≤
          ε' * N := by
    intro p p' hp hp' hp₀p hp₀p' hne ε' hε'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hkey p' p hp' hp hp₀p hlt ε' hε'] with N hN i
      have h := hN i
      rw [max_comm] at h
      have hconj : ∑ m ∈ Finset.Icc 1 (N / max p p'), bK N i (p * m) * conj (bK N i (p' * m)) =
          conj (∑ m ∈ Finset.Icc 1 (N / max p p'),
            bK N i (p' * m) * conj (bK N i (p * m))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [hconj, Complex.norm_conj]
      exact h
    · exact hkey p p' hp hp' hp₀p' hgt ε' hε'
  have hkatai := caper_katai bK hbK1 p₀ hpair hu hub (ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hkatai
  refine ⟨max ((N₀ : ℝ) + 1) (max 2 ((2 : ℝ) ^ B₁)), fun X hX b hb m₁ m₂ hm₁ hm₂ => ?_⟩
  have hXN : (N₀ : ℝ) + 1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXB : (2 : ℝ) ^ B₁ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX0 : 0 < X := by linarith
  set N := ⌊X⌋₊ with hNdef
  have hNN₀ : N₀ ≤ N := Nat.le_floor (by linarith)
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hNhalf : X / 2 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one X
    linarith
  have hm₂N : m₂ ≤ N := Nat.le_floor hm₂
  -- the guard holds at `N`
  have hg : ∀ a, |((b a : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁ := by
    intro a
    refine (hb a).trans ?_
    have h1 : X ^ B₀ * (X / (2 : ℝ) ^ B₁) = (X / 2) ^ B₁ := by
      rw [Real.div_rpow hX0.le (by norm_num), hB₁, Real.rpow_add hX0, Real.rpow_one]
      ring
    have h2 : 1 ≤ X / (2 : ℝ) ^ B₁ := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc X ^ B₀ ≤ X ^ B₀ * (X / (2 : ℝ) ^ B₁) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hX0.le _) h2
      _ = (X / 2) ^ B₁ := h1
      _ ≤ (N : ℝ) ^ B₁ := Real.rpow_le_rpow (by positivity) hNhalf (by positivity)
  have hsum : ∑ n ∈ Finset.Icc m₁ m₂, u n * fdProduct hq F sel structured o P b n =
      2 * ∑ n ∈ Finset.Icc 1 N, u n * bK N (b, m₁, m₂) n := by
    have hrw : ∀ n, u n * bK N (b, m₁, m₂) n =
        if m₁ ≤ n ∧ n ≤ m₂ then u n * fdProduct hq F sel structured o P b n / 2 else 0 := by
      intro n
      rw [hbK, aperKSeq_of_guard hq F sel structured o P B₁ hg]
      split_ifs <;> ring
    simp_rw [hrw]
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : (Finset.Icc 1 N).filter (fun n => m₁ ≤ n ∧ n ≤ m₂) = Finset.Icc m₁ m₂ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsum, norm_mul, Complex.norm_ofNat]
  have h := hN₀ N hNN₀ (b, m₁, m₂)
  calc 2 * ‖∑ n ∈ Finset.Icc 1 N, u n * bK N (b, m₁, m₂) n‖ ≤ 2 * (ε / 4 * N) := by linarith
    _ ≤ 2 * (ε / 4 * X) := by nlinarith
    _ ≤ ε * X := by nlinarith

end GelfondSarnak.AutomaticOrbits
