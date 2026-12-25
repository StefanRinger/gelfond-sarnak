import GelfondSarnak.AutomaticOrbits.StrongMulRate
import GelfondSarnak.AutomaticOrbits.AperiodicBalanced
import GelfondSarnak.AutomaticOrbits.StrongMulAssembly
import GelfondSarnak.PisotNumeration.CAperPhase
import GelfondSarnak.Arithmetic.ProgressionTransfer

/-!
# `StrongMulShiftAperStatement` (`b:aperiodic-orbit` (b) at genuine shifts)

Paper: proof of `b:aperiodic-orbit`, `appendices/integer-fixed.tex` ("For a single
strongly `q`-multiplicative function repeat the monomial reduction of Theorem `b:z1-one-a`. If any
digit contracts, its unweighted absolute bound already suffices. In the unimodular case fix the
low cutoff `l` first. … The inactive piece is a finite sum on progressions of fixed modulus and is
handled by aperiodicity. The active piece, after cutting at the single high carry boundary on the
increasing tail, is a bounded constant times an active digit character at a shift of size
`O_P(X^s)`, restricted to an interval and a fixed progression. … Its indicator expands in linear
phases with coefficient mass one. Apply Proposition `b:fixed-dilation-correlation`, then
Lemma `a:katai`. … First let `X` tend to infinity, then `l`."). No GRH.

* `smaKSeq`, `sma_katai`: an active digit character at shifts `|b| ≤ X^{B₀}`, restricted to an
  interval and twisted by `e(θn)`, against a bounded multiplicative `u`: `o(X)` uniformly in
  `b`, `θ` and the interval (second part of `b:fixed-dilation-correlation` and
  `PisotNumeration.caper_katai`). The twist is part of the index of Lemma `a:katai`; the pair
  correlation then carries the twist `θ(p − p')`.
* `sma_active`: progressions by `Arithmetic.progression_sum_bound` (coefficient mass one), and
  the cut at `q^W` (`smr_split_int`).
* `sma_inactive`: inactive characters by `PisotNumeration.caper_aperiodic_phase_progression`.
* `strongMulShiftAper_of : FixedDilationCorrelationStatement → StrongMulShiftAperStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped ComplexConjugate

theorem sma_digitCharZ_norm_le (q : ℕ) (W : ℕ → ℝ) (y : ℤ) : ‖digitCharZ q W y‖ ≤ 1 := by
  unfold digitCharZ
  split_ifs
  · rw [norm_digitCharacter]
  · rw [norm_zero]; exact zero_le_one

/-- The interval-restricted twisted digit character of Lemma `a:katai`, indexed by the shift,
the interval and the twist, and zero unless the shift is `≤ N^{B₁}`. Origin: modelled on the
`aperKSeq` (`AutomaticOrbits/AperiodicBalanced.lean`), with the twist `e(θn)` added. -/
def smaKSeq (q : ℕ) (W : ℕ → ℝ) (P : Polynomial ℚ) (B₁ : ℝ) (N : ℕ) (i : ℤ × ℕ × ℕ × ℝ)
    (n : ℕ) : ℂ :=
  if |((i.1 : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁ ∧ i.2.1 ≤ n ∧ n ≤ i.2.2.1 then
    digitCharZ q W (intEval P n + i.1) * e (i.2.2.2 * n)
  else 0

section KSeq

variable (q : ℕ) (W : ℕ → ℝ) (P : Polynomial ℚ) (B₁ : ℝ)

theorem smaKSeq_of_guard {N : ℕ} {b : ℤ} {m₁ m₂ : ℕ} {θ : ℝ}
    (hg : |((b : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁) (n : ℕ) :
    smaKSeq q W P B₁ N (b, m₁, m₂, θ) n =
      if m₁ ≤ n ∧ n ≤ m₂ then digitCharZ q W (intEval P n + b) * e (θ * n) else 0 := by
  unfold smaKSeq
  by_cases h : m₁ ≤ n ∧ n ≤ m₂
  · simp only [hg, h, and_self, ↓reduceIte]
  · simp only [h, and_false, ↓reduceIte]

theorem smaKSeq_of_not_guard {N : ℕ} {b : ℤ} {m₁ m₂ : ℕ} {θ : ℝ}
    (hg : ¬ |((b : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁) (n : ℕ) :
    smaKSeq q W P B₁ N (b, m₁, m₂, θ) n = 0 := by
  unfold smaKSeq
  simp only [hg, false_and, ↓reduceIte]

theorem smaKSeq_norm_le (N : ℕ) (i : ℤ × ℕ × ℕ × ℝ) (n : ℕ) :
    ‖smaKSeq q W P B₁ N i n‖ ≤ 1 := by
  unfold smaKSeq
  split_ifs
  · rw [norm_mul, norm_e, mul_one]; exact sma_digitCharZ_norm_le q W _
  · rw [norm_zero]; exact zero_le_one

/-- `e(θpm) conj(e(θp'm)) = e(θ(p − p')m)`. -/
theorem sma_phase_pair (θ : ℝ) (p p' m : ℕ) :
    e (θ * ((p * m : ℕ) : ℝ)) * conj (e (θ * ((p' * m : ℕ) : ℝ))) =
      eR (θ * ((p : ℝ) - p') * (m : ℝ)) := by
  rw [← e_neg, ← e_add, eR_eq_e]
  congr 1
  push_cast
  ring

/-- The pair products of `smaKSeq` on `[1, N/p]` for `p' < p`. -/
theorem smaKSeq_pair_eq {N : ℕ} {b : ℤ} {m₁ m₂ : ℕ} {θ : ℝ}
    (hg : |((b : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁) {p p' : ℕ} (hp' : 0 < p') (hpp : p' < p) :
    ∑ m ∈ Finset.Icc 1 (N / p), smaKSeq q W P B₁ N (b, m₁, m₂, θ) (p * m) *
        conj (smaKSeq q W P B₁ N (b, m₁, m₂, θ) (p' * m)) =
      ∑ m ∈ Finset.Icc (max 1 ((m₁ + p' - 1) / p')) (min (N / p) (m₂ / p)),
        digitCharZ q W (intEval P (p * m) + b) *
          conj (digitCharZ q W (intEval P (p' * m) + b)) * eR (θ * ((p : ℝ) - p') * (m : ℝ)) := by
  rw [← aper_dilation_interval hp' hpp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smaKSeq_of_guard q W P B₁ hg, smaKSeq_of_guard q W P B₁ hg]
  by_cases h1 : m₁ ≤ p * m ∧ p * m ≤ m₂ <;> by_cases h2 : m₁ ≤ p' * m ∧ p' * m ≤ m₂
  · simp only [h1, h2, and_self, ↓reduceIte, map_mul]
    rw [← sma_phase_pair θ p p' m]
    ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

end KSeq

/-- Paper: proof of `b:aperiodic-orbit` (b), the active piece ("Apply
Proposition `b:fixed-dilation-correlation`, then Lemma `a:katai`"): for an active digit
character, the twisted sums `∑_{n ∈ [m₁, m₂]} u(n) χ_W(P(n) + b) e(θn)` are `o(X)` uniformly in
`|b| ≤ X^{B₀}`, `θ ∈ ℝ` and `[m₁, m₂] ⊂ [1, X]`, for every bounded multiplicative `u`.
Origin: the structure of the proof (pair estimates, symmetry in `p, p'`, guard on the shift)
is adapted from `aperBalanced_of` (`AutomaticOrbits/AperiodicBalanced.lean`). -/
theorem sma_katai (hF : FixedDilationCorrelationStatement) {q : ℕ} (hq : 2 ≤ q) {W : ℕ → ℝ}
    (hW0 : W 0 = 0) (hact : 0 < carryDefect q W) {P : Polynomial ℚ} (hP : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {u : ℕ → ℂ}
    (hu : Morphic.CoprimeMultiplicative u) (hub : Morphic.BoundedSeq u) {B₀ : ℝ} (hB₀ : 0 < B₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ → ∀ θ : ℝ,
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * digitCharZ q W (intEval P n + b) * e (θ * n)‖ ≤
          ε * X := by
  obtain ⟨p₀, hp₀⟩ := hF.2 q hq W hW0 hact P hP hdeg hlc (B₀ + 1) (by linarith)
  set B₁ : ℝ := B₀ + 1 with hB₁
  set bK := smaKSeq q W P B₁ with hbK
  have hbK1 : ∀ N i n, n ∈ Finset.Icc 1 N → ‖bK N i n‖ ≤ 1 :=
    fun N i n _ => smaKSeq_norm_le q W P B₁ N i n
  have hkey : ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p → ∀ ε' : ℝ, 0 < ε' →
      ∀ᶠ N : ℕ in atTop, ∀ i : ℤ × ℕ × ℕ × ℝ,
        ‖∑ m ∈ Finset.Icc 1 (N / max p p'), bK N i (p * m) * conj (bK N i (p' * m))‖ ≤
          ε' * N := by
    intro p p' hp hp' hp₀p' hpp ε' hε'
    obtain ⟨η, C, hη, hbound⟩ := hp₀ p p' hp hp' hp₀p' hpp
    filter_upwards [aper_eventually_rpow_le hη C ε' hε', eventually_ge_atTop 2]
      with N hN hN2 i
    obtain ⟨b, m₁, m₂, θ⟩ := i
    rw [max_eq_left hpp.le]
    by_cases hg : |((b : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁
    · rw [hbK, smaKSeq_pair_eq q W P B₁ hg hp'.pos hpp]
      have hL : 1 ≤ max 1 ((m₁ + p' - 1) / p') := le_max_left _ _
      have hU : ((min (N / p) (m₂ / p) : ℕ) : ℝ) ≤ (N : ℝ) := by
        have : min (N / p) (m₂ / p) ≤ N := (min_le_left _ _).trans (Nat.div_le_self _ _)
        exact_mod_cast this
      have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      exact (hbound N hN2' b hg (θ * ((p : ℝ) - p')) _ _ hL hU).trans hN
    · rw [hbK]
      simp only [smaKSeq_of_not_guard q W P B₁ hg, zero_mul, Finset.sum_const_zero, norm_zero]
      positivity
  have hpair : ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p → p₀ < p' → p ≠ p' →
      ∀ ε' : ℝ, 0 < ε' → ∀ᶠ N : ℕ in atTop, ∀ i : ℤ × ℕ × ℕ × ℝ,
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
  have hkatai := caper_katai bK hbK1 p₀ hpair hu hub (ε / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hkatai
  refine ⟨max ((N₀ : ℝ) + 1) (max 2 ((2 : ℝ) ^ B₁)),
    fun X hX b hb θ m₁ m₂ hm₁ hm₂ => ?_⟩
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
  have hg : |((b : ℤ) : ℝ)| ≤ (N : ℝ) ^ B₁ := by
    refine hb.trans ?_
    have h1 : X ^ B₀ * (X / (2 : ℝ) ^ B₁) = (X / 2) ^ B₁ := by
      rw [Real.div_rpow hX0.le (by norm_num), hB₁, Real.rpow_add hX0, Real.rpow_one]
      ring
    have h2 : 1 ≤ X / (2 : ℝ) ^ B₁ := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc X ^ B₀ ≤ X ^ B₀ * (X / (2 : ℝ) ^ B₁) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hX0.le _) h2
      _ = (X / 2) ^ B₁ := h1
      _ ≤ (N : ℝ) ^ B₁ := Real.rpow_le_rpow (by positivity) hNhalf (by positivity)
  have hsum : ∑ n ∈ Finset.Icc m₁ m₂, u n * digitCharZ q W (intEval P n + b) * e (θ * n) =
      ∑ n ∈ Finset.Icc 1 N, u n * bK N (b, m₁, m₂, θ) n := by
    have hrw : ∀ n, u n * bK N (b, m₁, m₂, θ) n =
        if m₁ ≤ n ∧ n ≤ m₂ then u n * digitCharZ q W (intEval P n + b) * e (θ * n) else 0 := by
      intro n
      rw [hbK, smaKSeq_of_guard q W P B₁ hg]
      split_ifs <;> ring
    simp_rw [hrw]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 N).filter (fun n => m₁ ≤ n ∧ n ≤ m₂) = Finset.Icc m₁ m₂ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt]
  rw [hsum]
  have h := hN₀ N hNN₀ (b, m₁, m₂, θ)
  calc ‖∑ n ∈ Finset.Icc 1 N, u n * bK N (b, m₁, m₂, θ) n‖ ≤ ε / 2 * N := h
    _ ≤ ε / 2 * X := by nlinarith
    _ ≤ ε * X := by nlinarith

/-- Paper: proof of `b:aperiodic-orbit` (b), the active piece on progressions ("restricted to
an interval and a fixed progression … Its indicator expands in linear phases with coefficient
mass one"), after the cut at `q^W` (`smr_split_int`). -/
theorem sma_active (hF : FixedDilationCorrelationStatement) {q : ℕ} (hq : 2 ≤ q) {W : ℕ → ℝ}
    (hW0 : W 0 = 0) (hact : 0 < carryDefect q W) {P : Polynomial ℚ} (hP : IntegerValued P)
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (hdeg : 1 ≤ P.natDegree) {u : ℕ → ℂ}
    (hu : Morphic.CoprimeMultiplicative u) (hub : Morphic.BoundedSeq u) :
    SmAperProg (digitCharacter q W) P u := by
  intro R hR ε hε
  have hlc := cfprm_leadingCoeff_pos hdeg hPn
  obtain ⟨CP, hCP0, hCP⟩ := smp_growth P
  obtain ⟨Bc, hBc⟩ := pow_unbounded_of_one_lt ((q : ℝ) * (CP + 1)) (by norm_num : (1 : ℝ) < 2)
  set s := P.natDegree with hs
  set B₀ : ℝ := ((s + Bc : ℕ) : ℝ) with hB₀
  have hB₀pos : 0 < B₀ := by rw [hB₀]; exact_mod_cast (show 0 < s + Bc by omega)
  obtain ⟨X₁, hX₁⟩ := sma_katai hF hq hW0 hact hP hdeg hlc hu hub hB₀pos (ε := ε / 3)
    (by positivity)
  have hχsm := smd_digitCharacter_sqm hq hW0
  refine ⟨max X₁ 2, fun X hX m ρ m₁ m₂ hm₁ hm₂ => ?_⟩
  have hXX₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX : 2 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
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
  -- the progression sums of the shifted digit character
  have hZ : ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ →
      ‖∑ n ∈ F, u n * digitCharZ q W (intEval P n + b)‖ ≤ ε / 3 * X := by
    intro b hb
    have hRne : NeZero R := ⟨hR.ne'⟩
    rw [hF, smp_filter_zmod _ hρ]
    exact Arithmetic.progression_sum_bound (Finset.Icc m₁ m₂)
      (fun n => u n * digitCharZ q W (intEval P n + b)) (ε / 3 * X) (by positivity)
      (fun θ => hX₁ X hXX₁ b hb θ m₁ m₂ hm₁ hm₂) R (ρ : ZMod R)
  -- the decomposition
  set χ := digitCharacter q W with hχ
  have hdec : ∑ n ∈ F, u n * χ (m + (intEval P n).toNat) =
      χ (m / Q) * ∑ n ∈ F, u n * digitCharZ q W (intEval P n + b₀) +
        (χ (m / Q + 1) - χ (m / Q) * χ 1) * ∑ n ∈ F, u n * digitCharZ q W (intEval P n + b₁) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h0, hlt⟩ := hyQ n hn
    rw [smr_split_int hq hχsm Wd m (intEval P n) h0 hlt, ← hb₀, ← hb₁]
    have hb0nn : 0 ≤ intEval P n + b₀ := by rw [hb₀]; omega
    unfold digitCharZ
    simp only [hb0nn, ↓reduceIte]
    split_ifs <;> ring
  rw [hdec]
  have hχ1 : ∀ y, ‖χ y‖ = 1 := fun y => norm_digitCharacter q W y
  calc _ ≤ ‖χ (m / Q) * ∑ n ∈ F, u n * digitCharZ q W (intEval P n + b₀)‖ +
        ‖(χ (m / Q + 1) - χ (m / Q) * χ 1) * ∑ n ∈ F, u n * digitCharZ q W (intEval P n + b₁)‖ :=
        norm_add_le _ _
    _ ≤ 1 * (ε / 3 * X) + 2 * (ε / 3 * X) := by
        apply add_le_add
        · rw [norm_mul, hχ1]; exact mul_le_mul_of_nonneg_left (hZ b₀ hb₀X) zero_le_one
        · rw [norm_mul]
          have h2 : ‖χ (m / Q + 1) - χ (m / Q) * χ 1‖ ≤ 2 := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, hχ1, hχ1, hχ1]; norm_num
          exact mul_le_mul h2 (hZ b₁ hb₁X) (norm_nonneg _) (by norm_num)
    _ = ε * X := by ring

/-- Paper: proof of `b:aperiodic-orbit` (b), the inactive piece ("a finite sum on progressions
of fixed modulus and is handled by aperiodicity"): `χ_W(y) = e(βy)`, and the polynomial phase
`e(βP(n) + βm)` on a fixed progression is `o(X)` against aperiodic `u`, uniformly in the constant
term `βm` (`PisotNumeration.caper_aperiodic_phase_progression`). -/
theorem sma_inactive {q : ℕ} (hq : 2 ≤ q) {W : ℕ → ℝ} (hW : W 0 = 0)
    (hD : carryDefect q W = 0) {P : Polynomial ℚ} (hP : IntegerValued P)
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) {u : ℕ → ℂ}
    (hu : Morphic.CoprimeMultiplicative u) (hap : Morphic.ProgressionAperiodic u) :
    SmAperProg (digitCharacter q W) P u := by
  intro R hR ε hε
  obtain ⟨hlin, -⟩ := (carryDefect_eq_zero_iff_linear_character hq W hW).mp hD
  set Q : Polynomial ℝ := Polynomial.C (W 1) * P.map (Rat.castHom ℝ) with hQ
  have hall : ∀ᶠ N : ℕ in atTop, ∀ ρ ∈ Finset.range R, ∀ (c : ℝ) (a b : ℕ), 1 ≤ a → b ≤ N →
      ‖∑ n ∈ (Finset.Icc a b).filter (fun n : ℕ => (n : ℤ) ≡ (ρ : ℤ) [ZMOD (R : ℤ)]),
          u n * eR (Q.eval (n : ℝ) + c)‖ ≤ ε * N := by
    rw [Filter.eventually_all_finset]
    intro ρ _
    exact caper_aperiodic_phase_progression hu hap Q R hR (ρ : ℤ) ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hall
  refine ⟨(N₀ : ℝ) + 1, fun X hX m ρ m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX0 : 0 ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hNN₀ : N₀ ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
  have hm₂N : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
  have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  by_cases hρ : ρ < R
  swap
  · have hempty : (Finset.Icc m₁ m₂).filter (fun n => n % R = ρ) = ∅ :=
      Finset.filter_false_of_mem fun n _ => by have := Nat.mod_lt n hR; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  have hpt : ∀ n ∈ (Finset.Icc m₁ m₂).filter (fun n : ℕ => (n : ℤ) ≡ (ρ : ℤ) [ZMOD (R : ℤ)]),
      u n * digitCharacter q W (m + (intEval P n).toNat) =
        u n * eR (Q.eval (n : ℝ) + W 1 * m) := by
    intro n hn
    have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hnn := smk_intEval_nonneg hPn hn1
    rw [hlin, eR_eq_e]
    have hcast : (((m + (intEval P n).toNat : ℕ) : ℝ)) = m + ((P.eval (n : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [← smr_intEval_cast hP n]
      congr 1
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hQe : Q.eval (n : ℝ) = W 1 * ((P.eval (n : ℚ) : ℚ) : ℝ) := by
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast_map]
      rfl
    rw [hcast, hQe]
    congr 2
    ring
  rw [smp_filter_modEq _ hρ, Finset.sum_congr rfl hpt]
  calc _ ≤ ε * ⌊X⌋₊ := hN₀ ⌊X⌋₊ hNN₀ ρ (Finset.mem_range.mpr hρ) (W 1 * m) m₁ m₂ hm₁ hm₂N
    _ ≤ ε * X := mul_le_mul_of_nonneg_left hNX hε.le

/-- Paper: proof of `b:aperiodic-orbit` (b) at the genuine shifts
(`StrongMulShiftAperStatement`), from Proposition `b:fixed-dilation-correlation` (second part)
and Lemma `a:katai`, without GRH. -/
theorem strongMulShiftAper_of (hF : FixedDilationCorrelationStatement) :
    StrongMulShiftAperStatement := by
  intro q hq g hg hsm P hP hPn u hu hap h k ε hε
  have hub : Morphic.BoundedSeq u := hap.1
  obtain ⟨Cu₀, hCu₀⟩ := hub
  set Cu := max Cu₀ 1 with hCudef
  have hCu : 1 ≤ Cu := le_max_right _ _
  have hu1 : ∀ n, ‖u n‖ ≤ Cu := fun n => (hCu₀ n).trans (le_max_left _ _)
  by_cases hA : k = 0 ∨ P.natDegree = 0
  · have hev := caper_aperiodic_phase hu hap 0 ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine ⟨N₀ + 1, fun X hX m m₁ m₂ hm₁ hm₂ => ?_⟩
    have hX0 : 0 ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) N₀]
    have hN : N₀ ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
    have hm₂' : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
    have hs := hN₀ ⌊X⌋₊ hN m₁ m₂ hm₁ hm₂'
    simp only [Polynomial.eval_zero, eR, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at hs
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
    have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
    calc _ ≤ ε * ⌊X⌋₊ * 1 := mul_le_mul hs hV1 (norm_nonneg _) (by positivity)
      _ ≤ ε * X := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hNX hε.le
  push Not at hA
  obtain ⟨hk, hdeg0⟩ := hA
  have hdeg : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg0
  by_cases hcon : ∃ d, d < q ∧ ‖g d‖ < 1
  · obtain ⟨d₀, hd₀, hlt⟩ := hcon
    obtain ⟨η, C, hη, hb⟩ := smk_contract hq hg hsm hd₀ hlt hP hPn hdeg k hk
    obtain ⟨X₀, hX₀1, hX₀⟩ := sm_rpow_eventually hη (Cu * C) hε
    refine ⟨max X₀ 2, fun X hX m m₁ m₂ hm₁ hm₂ => ?_⟩
    have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
    have hXX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
    have hsum := hb X hX2 m m₁ m₂ hm₁ hm₂
    calc _ ≤ ∑ n ∈ Finset.Icc m₁ m₂, ‖u n * smObs (MvPolynomial.monomial k 1)
          (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc m₁ m₂, Cu * ‖smObs (MvPolynomial.monomial k 1)
          (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ :=
          Finset.sum_le_sum fun n _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hu1 n) (norm_nonneg _)
      _ = Cu * ∑ n ∈ Finset.Icc m₁ m₂, ‖smObs (MvPolynomial.monomial k 1)
          (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ := by rw [Finset.mul_sum]
      _ ≤ Cu * (C * X ^ (1 - η)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Cu * C * X ^ (1 - η) := by ring
      _ ≤ ε * X := hX₀ X hXX₀
  · push Not at hcon
    have hdig : ∀ d, d < q → ‖g d‖ = 1 :=
      fun d hd => le_antisymm (smd_norm_le_one hsm hq hg d) (hcon d hd)
    have hunit := smd_norm_eq_one hsm hq hdig
    have hGsm := smd_phi_sqm k hsm
    have hGunit : ∀ n, ‖smdPhi k (g n)‖ = 1 := fun n => smd_phi_norm k (hunit n)
    obtain ⟨W, hW0, hGW⟩ := smd_eq_digitCharacter hGsm hq hGunit
    have hprog : SmAperProg (fun n => smdPhi k (g n)) P u := by
      have hfun : (fun n => smdPhi k (g n)) = digitCharacter q W := funext hGW
      rw [hfun]
      rcases (carryDefect_nonneg q W).eq_or_lt with h0 | hpos
      · exact sma_inactive hq hW0 h0.symm hP hPn hu hap
      · exact sma_active hF hq hW0 hpos hP hPn hdeg hu hap.1
    exact smc_aper_of_prog hq hg hsm hunit hP hPn hdeg k hap.1 hprog ε hε

end GelfondSarnak.AutomaticOrbits
