import GelfondSarnak.AutomaticOrbits.HighCount
import GelfondSarnak.AutomaticOrbits.PrimeLevel
import GelfondSarnak.AutomaticOrbits.OrbitCoreGRH
import GelfondSarnak.Automata.TwoEndsCoefficients
import GelfondSarnak.Automata.FixedNaturalOutputs
import GelfondSarnak.Automata.HighPrefixDigits

/-!
# The two-ends approximation along shifted polynomial values

Paper, Appendix `integer-automata.tex`, proof of Theorem `thm:automatic-orbit` (§`b:orbit-points`):

"For a fixed indicator machine `A` the two-ends approximation of `b:aut-decomposition` gives,
for `y = P(n) + b`, `V_A(y) = c(y mod D q^l, ⌊y/q^{W−l}⌋)` unless the low word of length `l`
or the high word of length `l` of `y` misses the reset word.  The low failures are
`O(XV^{−δ} + V)` by `b:z1-pull`, the high failures `O(XV^{−δ} + X(V/X)^{1/s} + V)` by
`b:z1-high`.  Since `P` is eventually increasing, the high index is constant on
`O(q^l)` intervals of `n`, and `y mod Dq^l` is periodic in `n`."

Here `W = max(2l, ⌊log_q Y⌋ + 1)` with `Y ≍ X^s` a bound for the values, the modulus is
`R(l) = d D q^l` (`d` the period constant of `P`, `D` the increment order of the frame), the
intervals are the level sets of the high index on `[N₀, X]`, and the coefficients are the
actual fibre coefficients `ResetFrame.twoEndsCoefficient`.

Main result: `twoEndsShift_holds : TwoEndsShiftStatement`.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration Polynomial

namespace TwoEndsShift

/-- An upper bound `p(x) ≤ C X^s` on `[0, X]`. -/
theorem poly_eval_le (p : Polynomial ℝ) (hdeg : 1 ≤ p.natDegree) (hlc : 0 < p.leadingCoeff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X x : ℝ, 1 ≤ X → 0 ≤ x → x ≤ X → p.eval x ≤ C * X ^ p.natDegree := by
  obtain ⟨Ca, hCa, happ⟩ := polynomial_leading_approximation p hdeg
  refine ⟨p.leadingCoeff + Ca, by positivity, fun X x hX hx hxX => ?_⟩
  have h := happ X x hX hx hxX
  have hXs : 0 < X ^ p.natDegree := by positivity
  have h1 : (x / X) ^ p.natDegree ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 hxX)
  have h2 : Ca / X ≤ Ca := div_le_self hCa.le hX
  have h3 : p.eval x / X ^ p.natDegree ≤ p.leadingCoeff + Ca := by
    have := (abs_le.1 h).2
    nlinarith [mul_le_mul_of_nonneg_left h1 hlc.le]
  rwa [div_le_iff₀ hXs] at h3

/-- The ambient window length: `2l ≤ W`, `M₀ < q^W` and `q^W ≤ q^{2l} + q(M₀+1)`. -/
theorem exists_window (q : ℕ) (hq : 2 ≤ q) (l M₀ : ℕ) :
    ∃ W : ℕ, 2 * l ≤ W ∧ M₀ < q ^ W ∧
      (q : ℝ) ^ W ≤ (q : ℝ) ^ (2 * l) + q * ((M₀ : ℝ) + 1) := by
  refine ⟨max (2 * l) (Nat.log q M₀ + 1), le_max_left _ _, ?_, ?_⟩
  · calc M₀ < q ^ (Nat.log q M₀ + 1) := Nat.lt_pow_succ_log_self (by omega) M₀
      _ ≤ q ^ max (2 * l) (Nat.log q M₀ + 1) :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  · have hlog : q ^ Nat.log q M₀ ≤ M₀ + 1 := by
      by_cases h : M₀ = 0
      · simp [h]
      · exact (Nat.pow_log_le_self q h).trans (Nat.le_succ _)
    have hlogR : (q : ℝ) ^ Nat.log q M₀ ≤ (M₀ : ℝ) + 1 := by exact_mod_cast hlog
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hM : (0 : ℝ) ≤ (M₀ : ℝ) + 1 := by positivity
    rcases max_choice (2 * l) (Nat.log q M₀ + 1) with h | h
    · rw [h]
      have : 0 ≤ (q : ℝ) * ((M₀ : ℝ) + 1) := mul_nonneg hq0 hM
      linarith
    · rw [h, pow_succ]
      have h1 : (q : ℝ) ^ Nat.log q M₀ * q ≤ ((M₀ : ℝ) + 1) * q :=
        mul_le_mul_of_nonneg_right hlogR hq0
      have h2 : 0 ≤ (q : ℝ) ^ (2 * l) := by positivity
      linarith

/-- The level interval of the value `e` of `hi` on `[N₀, N]` (empty interval `(1, 0)` if the
level set is empty). -/
noncomputable def levelInterval (hi : ℕ → ℕ) (N₀ N e : ℕ) : ℕ × ℕ :=
  if h : ((Finset.Icc N₀ N).filter (fun n => hi n = e)).Nonempty then
    (((Finset.Icc N₀ N).filter (fun n => hi n = e)).min' h,
      ((Finset.Icc N₀ N).filter (fun n => hi n = e)).max' h)
  else (1, 0)

theorem levelInterval_sub (hi : ℕ → ℕ) (N₀ N e n : ℕ)
    (h : (levelInterval hi N₀ N e).1 ≤ n ∧ n ≤ (levelInterval hi N₀ N e).2) :
    N₀ ≤ n ∧ n ≤ N := by
  unfold levelInterval at h
  split_ifs at h with hne
  · have h1 := Finset.min'_mem _ hne
    have h2 := Finset.max'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
    omega
  · simp only at h
    omega

theorem levelInterval_iff (hi : ℕ → ℕ) (N₀ N : ℕ)
    (hmono : ∀ n n', N₀ ≤ n → n ≤ n' → n' ≤ N → hi n ≤ hi n') (e n : ℕ)
    (hn₀ : N₀ ≤ n) (hnN : n ≤ N) :
    ((levelInterval hi N₀ N e).1 ≤ n ∧ n ≤ (levelInterval hi N₀ N e).2) ↔ hi n = e := by
  constructor
  · intro h
    unfold levelInterval at h
    split_ifs at h with hne
    · dsimp only at h
      have h1 := Finset.min'_mem _ hne
      have h2 := Finset.max'_mem _ hne
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
      have a1 := hmono _ n h1.1.1 h.1 hnN
      have a2 := hmono n _ hn₀ h.2 h2.1.2
      omega
    · simp only at h
      omega
  · intro h
    have hmem : n ∈ (Finset.Icc N₀ N).filter (fun n => hi n = e) :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn₀, hnN⟩, h⟩
    have hne : ((Finset.Icc N₀ N).filter (fun n => hi n = e)).Nonempty := ⟨n, hmem⟩
    unfold levelInterval
    rw [dif_pos hne]
    exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩

/-- On `[N₀, N]` exactly the interval of the value `hi(n)` contains `n`. -/
theorem level_sum_eq (hi : ℕ → ℕ) (N₀ N m : ℕ)
    (hmono : ∀ n n', N₀ ≤ n → n ≤ n' → n' ≤ N → hi n ≤ hi n') (g : Fin m → ℂ) (n : ℕ)
    (hn₀ : N₀ ≤ n) (hnN : n ≤ N) (hlt : hi n < m) :
    ∑ e : Fin m, (if (levelInterval hi N₀ N e.val).1 ≤ n ∧ n ≤ (levelInterval hi N₀ N e.val).2
      then g e else 0) = g ⟨hi n, hlt⟩ := by
  rw [Finset.sum_eq_single ⟨hi n, hlt⟩]
  · rw [if_pos ((levelInterval_iff hi N₀ N hmono _ n hn₀ hnN).2 rfl)]
  · intro e _ hne
    rw [if_neg]
    intro h
    apply hne
    have := (levelInterval_iff hi N₀ N hmono _ n hn₀ hnN).1 h
    exact Fin.ext this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Outside `[N₀, N]` no interval contains `n`. -/
theorem level_sum_eq_zero (hi : ℕ → ℕ) (N₀ N m : ℕ) (g : Fin m → ℂ) (n : ℕ)
    (hn : ¬ (N₀ ≤ n ∧ n ≤ N)) :
    ∑ e : Fin m, (if (levelInterval hi N₀ N e.val).1 ≤ n ∧ n ≤ (levelInterval hi N₀ N e.val).2
      then g e else 0) = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [if_neg]
  intro h
  exact hn (levelInterval_sub hi N₀ N e.val n h)

/-- The residues whose low word of length `l` misses the reset word: Lemma `thm:automatic-prime`. -/
theorem highBad_card {q : ℕ} (hq : 2 ≤ q) {r : ℕ} (hr : 0 < r) (z : DigitBlock q r) (l : ℕ) :
    (((Finset.range (q ^ l)).filter
        (fun e : ℕ => lowResetResidue (by omega : 0 < q) z l (e : ZMod (q ^ l)))).card : ℝ) ≤
      Real.exp (((q : ℝ) ^ r)⁻¹) * ((q : ℝ) ^ l) ^ (-resetSavingExponent q r) * (q : ℝ) ^ l := by
  have : NeZero (q ^ l) := ⟨pow_ne_zero _ (by omega)⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqL : (0 : ℝ) < (q : ℝ) ^ l := pow_pos hqR l
  have h1 := lowResetResidue_fraction_le (by omega : 0 < q) z l
  have h2 := resetProbability_power_bound hq hr l
  rw [div_le_iff₀ hqL] at h1
  have hc : ((Finset.range (q ^ l)).filter
      (fun e : ℕ => lowResetResidue (by omega : 0 < q) z l (e : ZMod (q ^ l)))).card ≤
      Nat.card {y : ZMod (q ^ l) // lowResetResidue (by omega : 0 < q) z l y} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card_of_injOn (fun e : ℕ => (e : ZMod (q ^ l)))
    · intro e he
      have he' := Finset.mem_coe.1 he
      rw [Finset.mem_filter] at he'
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, he'.2⟩)
    · intro e he e' he' hee
      have h1 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1
      have h2 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 he')).1
      have := congrArg ZMod.val hee
      simp only at this
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
  calc _ ≤ (Nat.card {y : ZMod (q ^ l) // lowResetResidue (by omega : 0 < q) z l y} : ℝ) := by
        exact_mod_cast hc
    _ ≤ resetProbability q r l * (q : ℝ) ^ l := h1
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hqL.le

/-- `(q^l)^{−β} ≤ q^{−δl}` for `δ ≤ β`. -/
theorem pow_rpow_neg_le_rpow {q : ℕ} (hq : (1 : ℝ) ≤ q) (l : ℕ) {δ β : ℝ} (hδβ : δ ≤ β) :
    ((q : ℝ) ^ l) ^ (-β) ≤ (q : ℝ) ^ (-(δ * l)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hq
  have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith

/-- The high-failure term: `X(|E|/q^l + q^l/X)^{1/s} ≤ t^{1/s} X q^{−δl} + X(q^l/X)^{1/s}`
when `|E| ≤ t (q^l)^{−ρ} q^l` and `δ ≤ ρ/s`. -/
theorem high_term_le {q : ℕ} (hqR1 : (1 : ℝ) ≤ q) (l s : ℕ) (hs : 1 ≤ s) {X tt ρ δ e : ℝ}
    (hX0 : 0 < X) (htt0 : 0 ≤ tt) (hδ : δ ≤ ρ / s) (he0 : 0 ≤ e)
    (hEc : e ≤ tt * ((q : ℝ) ^ l) ^ (-ρ) * (q : ℝ) ^ l) :
    X * (e / (q : ℝ) ^ l + (q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) ≤
      tt ^ ((s : ℝ)⁻¹) * (X * (q : ℝ) ^ (-(δ * l))) + X * ((q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) := by
  have hql : (0 : ℝ) < (q : ℝ) ^ l := pow_pos (by linarith) l
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hsinv0 : 0 ≤ (s : ℝ)⁻¹ := inv_nonneg.2 hsR.le
  have hsinv1 : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
  have hqX : 0 ≤ (q : ℝ) ^ l / X := div_nonneg hql.le hX0.le
  have h1 : e / (q : ℝ) ^ l ≤ tt * ((q : ℝ) ^ l) ^ (-ρ) := by
    rw [div_le_iff₀ hql]
    exact hEc
  have h2 : 0 ≤ e / (q : ℝ) ^ l := div_nonneg he0 hql.le
  have h3 : 0 ≤ tt * ((q : ℝ) ^ l) ^ (-ρ) := mul_nonneg htt0 (Real.rpow_nonneg hql.le _)
  have h4 := pow_rpow_neg_le_rpow hqR1 l hδ
  have hts0 : 0 ≤ tt ^ ((s : ℝ)⁻¹) := Real.rpow_nonneg htt0 _
  have hZ : (e / (q : ℝ) ^ l + (q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) ≤
      tt ^ ((s : ℝ)⁻¹) * (q : ℝ) ^ (-(δ * l)) + ((q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) := by
    calc (e / (q : ℝ) ^ l + (q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹)
        ≤ (tt * ((q : ℝ) ^ l) ^ (-ρ) + (q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) :=
          Real.rpow_le_rpow (add_nonneg h2 hqX) (by linarith) hsinv0
      _ ≤ (tt * ((q : ℝ) ^ l) ^ (-ρ)) ^ ((s : ℝ)⁻¹) + ((q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) :=
          Real.rpow_add_le_add_rpow h3 hqX hsinv0 hsinv1
      _ = tt ^ ((s : ℝ)⁻¹) * ((q : ℝ) ^ l) ^ (-(ρ / s)) + ((q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) := by
          rw [Real.mul_rpow htt0 (Real.rpow_nonneg hql.le _), ← Real.rpow_mul hql.le,
            show -ρ * (s : ℝ)⁻¹ = -(ρ / s) by ring]
      _ ≤ tt ^ ((s : ℝ)⁻¹) * (q : ℝ) ^ (-(δ * l)) + ((q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) := by
          have := mul_le_mul_of_nonneg_left h4 hts0
          linarith
  have := mul_le_mul_of_nonneg_left hZ hX0.le
  have e1 : X * (tt ^ ((s : ℝ)⁻¹) * (q : ℝ) ^ (-(δ * l)) + ((q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹)) =
      tt ^ ((s : ℝ)⁻¹) * (X * (q : ℝ) ^ (-(δ * l))) + X * ((q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) := by
    ring
  linarith

/-- At a good input the fibre coefficient is the structured output `V_A(P(n) + b)`:
the two-ends law of `b:aut-decomposition`. -/
theorem coefficient_eq_structured {q : ℕ} (hq : 2 ≤ q) {S : Type} [Fintype S] [DecidableEq S]
    {M : Automaton q S} (F : ResetFrame M) (o : S → ℂ)
    (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) (P : Polynomial ℚ) (d : ℕ)
    (hdper : ∀ (m : ℕ) (b : ℤ) (n : ℕ), 1 ≤ n →
      ((intEval P (n + d * m) + b : ℤ) : ZMod m) = ((intEval P n + b : ℤ) : ZMod m))
    (b : ℤ) (W l : ℕ) (hlW : l + l ≤ W) (hR1 : 1 ≤ d * (F.incrementOrder hq * q ^ l))
    (n : ℕ) (hn1 : 1 ≤ n) (h0 : 0 ≤ intEval P n + b) (hyW : (intEval P n + b).toNat < q ^ W)
    (hlow : ¬ lowResetResidue (by omega : 0 < q) F.resetDigits l
      ((intEval P n + b : ℤ) : ZMod (q ^ l)))
    (hlt : (intEval P n + b).toNat / q ^ (W - l) < q ^ l)
    (hhigh : ¬ lowResetResidue (by omega : 0 < q) F.resetDigits l
      (((intEval P n + b).toNat / q ^ (W - l) : ℕ) : ZMod (q ^ l))) :
    F.twoEndsCoefficient hq (PrimeLevel.rangeOut o) (fun a => (a : ℂ)) W l l
        (((intEval P ((n : ZMod (d * (F.incrementOrder hq * q ^ l))).val +
          d * (F.incrementOrder hq * q ^ l)) + b : ℤ) : ZMod (F.incrementOrder hq * q ^ l)))
        ⟨(intEval P n + b).toNat / q ^ (W - l), hlt⟩ =
      autStructuredMean F hq o (intEval P n + b).toNat := by
  have hzero' : ∀ s', PrimeLevel.rangeOut o (M.step ⟨0, by omega⟩ s') =
      PrimeLevel.rangeOut o s' := fun s' => Subtype.ext (hzero s')
  have hycast : ∀ m : ℕ, (((intEval P n + b).toNat : ℕ) : ZMod m) =
      ((intEval P n + b : ℤ) : ZMod m) := fun m => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have hres : (((intEval P n + b).toNat : ℕ) : ZMod (F.incrementOrder hq * q ^ l)) =
      (((intEval P ((n : ZMod (d * (F.incrementOrder hq * q ^ l))).val +
          d * (F.incrementOrder hq * q ^ l)) + b : ℤ) : ZMod (F.incrementOrder hq * q ^ l))) := by
    have : NeZero (d * (F.incrementOrder hq * q ^ l)) := ⟨by omega⟩
    rw [hycast, ZMod.val_natCast]
    exact OrbitCoreG.periodic_rep
      (h := fun n => ((intEval P n + b : ℤ) : ZMod (F.incrementOrder hq * q ^ l))) hR1
      (fun n hn => hdper (F.incrementOrder hq * q ^ l) b n hn) n hn1
  have hwit : F.TwoEndsWitness hq W l l
      (((intEval P ((n : ZMod (d * (F.incrementOrder hq * q ^ l))).val +
          d * (F.incrementOrder hq * q ^ l)) + b : ℤ) : ZMod (F.incrementOrder hq * q ^ l)))
      ⟨(intEval P n + b).toNat / q ^ (W - l), hlt⟩ (intEval P n + b).toNat := by
    refine ⟨hyW, hres, rfl, ?_, hhigh⟩
    rw [hycast]
    exact hlow
  rw [F.twoEndsCoefficient_eq_of_witness hq (PrimeLevel.rangeOut o) (fun a => (a : ℂ)) W l l hlW
    _ _ _ hwit, F.paddedWordLaw_fixedLSDWord hq (PrimeLevel.rangeOut o) hzero' W _ hyW,
    PrimeLevel.autStructuredMean_eq hq F o]
  rfl

/-- The final count of the three exceptional sets. -/
theorem count_combine {a1 a2 a3 N₀ cL KH KH' ts K Xu G ql XZ : ℝ}
    (h1 : a1 ≤ N₀) (h2 : a2 ≤ cL * Xu + 2 * ql) (h3 : a3 ≤ KH * (XZ + ql))
    (hXZ : XZ ≤ ts * Xu + G) (hXZ0 : 0 ≤ XZ) (hKH : KH ≤ KH') (hKH'0 : 0 ≤ KH')
    (hXu : 0 ≤ Xu) (hG : 0 ≤ G) (hql : 1 ≤ ql) (hN₀ : 0 ≤ N₀)
    (hK1 : cL + KH' * ts ≤ K) (hK2 : KH' ≤ K) (hK3 : N₀ + 2 + KH' ≤ K) :
    a1 + a2 + a3 ≤ K * (Xu + G + ql) := by
  have k0 : KH * (XZ + ql) ≤ KH' * (XZ + ql) :=
    mul_le_mul_of_nonneg_right hKH (by linarith)
  have k0' : KH' * (XZ + ql) ≤ KH' * (ts * Xu + G + ql) :=
    mul_le_mul_of_nonneg_left (by linarith) hKH'0
  have k1 : (cL + KH' * ts) * Xu ≤ K * Xu := mul_le_mul_of_nonneg_right hK1 hXu
  have k2 : KH' * G ≤ K * G := mul_le_mul_of_nonneg_right hK2 hG
  have k3 : (N₀ + 2 + KH') * ql ≤ K * ql := mul_le_mul_of_nonneg_right hK3 (by linarith)
  have k4 : N₀ ≤ N₀ * ql := le_mul_of_one_le_right hN₀ hql
  nlinarith

end TwoEndsShift

open TwoEndsShift

/-- Paper: the two-ends approximation of `b:aut-decomposition` along the values
`P(n) + b`, with the exceptional sets of `b:z1-pull` and `b:z1-high` (proof of
Theorem `thm:automatic-orbit`). -/
theorem twoEndsShift_holds : TwoEndsShiftStatement := by
  intro q hq S _ _ M F P hP hdeg hlc Cb hCb
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  set Dinc := F.incrementOrder hq with hDinc
  have hD : 0 < Dinc := F.incrementOrder_pos hq
  obtain ⟨d, hd, hdper⟩ := PrimeLevel.polynomial_residue_periodic P hP
  obtain ⟨sL, cL, hsL, hcL, hlowb⟩ := PrimeLevel.lowReset_count_bound hq F P hP hdeg
  set Pr := P.map (algebraMap ℚ ℝ) with hPr
  have hdegr : Pr.natDegree = P.natDegree := natDegree_map _
  have hlcr0 : 0 < Pr.leadingCoeff := by
    rw [hPr, leadingCoeff_map, eq_ratCast]
    exact_mod_cast hlc
  have hdeg' : 1 ≤ Pr.natDegree := by rw [hdegr]; exact hdeg
  obtain ⟨c₀, hc₀⟩ := real_polynomial_eventually_strictMono Pr hdeg' hlcr0
  obtain ⟨Ca, hCa, hev⟩ := poly_eval_le Pr hdeg' hlcr0
  set s := P.natDegree with hs
  set c₁ : ℝ := 1 + q * (Ca + Cb + 1) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨KH, hKH⟩ := zOneHigh_holds q hq P hP hdeg hlc Cb c₁ hCb hc₁0
  set N₀ : ℕ := ⌈c₀⌉₊ + 1 with hN₀
  have hr : 0 < F.word.length := List.length_pos_of_ne_nil F.word_nonempty
  set ρ := resetSavingExponent q F.word.length with hρdef
  have hρ : 0 < ρ := resetSavingExponent_pos hq hr
  set tt : ℝ := Real.exp (((q : ℝ) ^ F.word.length)⁻¹) with htt
  have htt0 : 0 ≤ tt := (Real.exp_pos _).le
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set δ : ℝ := min sL (ρ / s) with hδdef
  have hδ : 0 < δ := lt_min hsL (div_pos hρ hsR)
  set KH' : ℝ := max KH 0 with hKH'
  have hKH'0 : 0 ≤ KH' := le_max_right _ _
  set ts : ℝ := tt ^ ((s : ℝ)⁻¹) with hts
  have hts0 : 0 ≤ ts := Real.rpow_nonneg htt0 _
  set K : ℝ := d * Dinc + 3 + N₀ + KH' + cL + KH' * ts with hKdef
  have hdD : (0 : ℝ) ≤ d * Dinc := by positivity
  have hN₀0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hKts : 0 ≤ KH' * ts := mul_nonneg hKH'0 hts0
  have hK1 : 1 ≤ K := by simp only [hKdef]; linarith
  have hK1' : cL + KH' * ts ≤ K := by simp only [hKdef]; linarith
  have hK2' : KH' ≤ K := by simp only [hKdef]; linarith
  have hK3' : (N₀ : ℝ) + 2 + KH' ≤ K := by simp only [hKdef]; linarith
  have hKdD : (d : ℝ) * Dinc ≤ K := by simp only [hKdef]; linarith
  refine ⟨fun l => d * (Dinc * q ^ l), δ, K, hδ, fun l => ⟨?_, ?_⟩, ?_⟩
  · exact Nat.mul_pos hd (Nat.mul_pos hD (pow_pos hq0 l))
  · push_cast
    have hql : (0 : ℝ) ≤ (q : ℝ) ^ l := by positivity
    calc (d : ℝ) * ((Dinc : ℝ) * (q : ℝ) ^ l) = (d * Dinc) * (q : ℝ) ^ l := by ring
      _ ≤ K * (q : ℝ) ^ l := mul_le_mul_of_nonneg_right hKdD hql
  intro X hX l hl b hb0 hb o ho hzero
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set N : ℕ := ⌊X⌋₊ with hNdef
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  set R : ℕ := d * (Dinc * q ^ l) with hRdef
  have hR1 : 1 ≤ R := Nat.mul_pos hd (Nat.mul_pos hD (pow_pos hq0 l))
  have : NeZero R := ⟨by omega⟩
  -- the values and the window
  set M₀ : ℕ := ⌊(Ca + Cb) * X ^ s⌋₊ with hM₀
  have hyM : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → (intEval P n + b).toNat ≤ M₀ := by
    intro n hn hnX
    by_cases h0 : 0 ≤ intEval P n + b
    · apply Nat.le_floor
      have e : (((intEval P n + b).toNat : ℕ) : ℝ) = Pr.eval (n : ℝ) + b := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, Int.cast_add,
          HighCount.intEval_cast_real hP n]
      rw [e]
      have := hev X n hX1 (Nat.cast_nonneg _) hnX
      rw [hdegr] at this
      have hb' : (b : ℝ) ≤ Cb * X ^ s := hb
      linarith
    · rw [Int.toNat_eq_zero.2 (by omega)]
      exact Nat.zero_le _
  obtain ⟨W, hW2, hWM, hWle⟩ := exists_window q hq l M₀
  have hWc : (q : ℝ) ^ W ≤ c₁ * X ^ s := by
    have h1 : (q : ℝ) ^ (2 * l) ≤ X ^ s := hl.trans (le_self_pow₀ hX1 (by omega))
    have h2 : (M₀ : ℝ) ≤ (Ca + Cb) * X ^ s := Nat.floor_le (by positivity)
    have h3 : (1 : ℝ) ≤ X ^ s := one_le_pow₀ hX1
    have h4 : (q : ℝ) * ((M₀ : ℝ) + 1) ≤ (q : ℝ) * ((Ca + Cb + 1) * X ^ s) :=
      mul_le_mul_of_nonneg_left (by linarith) hqR.le
    have e : c₁ * X ^ s = X ^ s + (q : ℝ) * ((Ca + Cb + 1) * X ^ s) := by
      simp only [hc₁]; ring
    rw [e]
    linarith
  have hyW : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → (intEval P n + b).toNat < q ^ W :=
    fun n hn hnX => (hyM n hn hnX).trans_lt hWM
  have hWint : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → intEval P n + b < (q : ℤ) ^ W := by
    intro n hn hnX
    have h1 := Int.self_le_toNat (intEval P n + b)
    have h2 : (((intEval P n + b).toNat : ℕ) : ℤ) < ((q ^ W : ℕ) : ℤ) := by
      exact_mod_cast hyW n hn hnX
    push_cast at h2
    linarith
  -- the high index is monotone from `N₀` on
  set hi : ℕ → ℕ := fun n => (intEval P n + b).toNat / q ^ (W - l) with hhidef
  have hmono : ∀ n n', N₀ ≤ n → n ≤ n' → n' ≤ N → hi n ≤ hi n' := by
    intro n n' hn hnn' _
    apply Nat.div_le_div_right
    apply Int.toNat_le_toNat
    have hc : c₀ ≤ (n : ℝ) :=
      (Nat.le_ceil c₀).trans (by exact_mod_cast (show ⌈c₀⌉₊ ≤ n by omega))
    have hc' : c₀ ≤ (n' : ℝ) :=
      (Nat.le_ceil c₀).trans (by exact_mod_cast (show ⌈c₀⌉₊ ≤ n' by omega))
    have h := hc₀.monotoneOn hc hc' (by exact_mod_cast hnn')
    have e1 := HighCount.intEval_cast_real hP n
    have e2 := HighCount.intEval_cast_real hP n'
    have : (intEval P n : ℝ) ≤ intEval P n' := by rw [e1, e2]; exact h
    have : intEval P n ≤ intEval P n' := by exact_mod_cast this
    linarith
  -- intervals and coefficients
  set J : Fin (q ^ l) → ℕ × ℕ := fun e => levelInterval hi N₀ N e.val with hJdef
  set resid : ZMod R → ZMod (Dinc * q ^ l) :=
    fun r => ((intEval P (r.val + R) + b : ℤ) : ZMod (Dinc * q ^ l)) with hresid
  set c : Fin (q ^ l) → ZMod R → ℂ := fun e r =>
    F.twoEndsCoefficient hq (PrimeLevel.rangeOut o) (fun a => (a : ℂ)) W l l (resid r) e
    with hcdef
  have htest : ∀ a : ↥(Set.range o), ‖(a : ℂ)‖ ≤ 1 := by
    rintro ⟨v, s', rfl⟩
    exact ho s'
  have hzero' : ∀ s', PrimeLevel.rangeOut o (M.step ⟨0, by omega⟩ s') =
      PrimeLevel.rangeOut o s' := fun s' => Subtype.ext (hzero s')
  refine ⟨q ^ l, J, c, ?_, ?_, ?_, ?_⟩
  · push_cast
    have hql : (0 : ℝ) ≤ (q : ℝ) ^ l := by positivity
    calc (q : ℝ) ^ l = 1 * (q : ℝ) ^ l := (one_mul _).symm
      _ ≤ K * (q : ℝ) ^ l := mul_le_mul_of_nonneg_right hK1 hql
  · intro i r'
    exact F.norm_twoEndsCoefficient_le_one hq _ _ htest W l l _ _
  · intro n
    by_cases hn : N₀ ≤ n ∧ n ≤ N
    · have hn1 : 1 ≤ n := by omega
      have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 hn.2).trans hNX
      have hlt : hi n < q ^ l := high_quotient_lt hq0 W l _ (by omega) (hyW n hn1 hnX)
      have := level_sum_eq hi N₀ N (q ^ l) hmono (fun e => c e (n : ZMod R)) n hn.1 hn.2 hlt
      simp only [hJdef]
      rw [this]
      exact F.norm_twoEndsCoefficient_le_one hq _ _ htest W l l _ _
    · have := level_sum_eq_zero hi N₀ N (q ^ l) (fun e => c e (n : ZMod R)) n hn
      simp only [hJdef]
      rw [this, norm_zero]
      exact zero_le_one
  · obtain ⟨E, hEdef⟩ : ∃ E : Finset ℕ, E = (Finset.range (q ^ l)).filter
        (fun e : ℕ => lowResetResidue (by omega : 0 < q) F.resetDigits l (e : ZMod (q ^ l))) :=
      ⟨_, rfl⟩
    obtain ⟨A1, hA1⟩ : ∃ A1 : Finset ℕ, A1 = (Finset.Icc 1 N).filter (fun n => n < N₀) :=
      ⟨_, rfl⟩
    obtain ⟨A2, hA2⟩ : ∃ A2 : Finset ℕ, A2 = (Finset.Icc 1 N).filter
        (fun n => lowResetResidue (by omega : 0 < q)
          F.resetDigits l ((intEval P n + b : ℤ) : ZMod (q ^ l))) := ⟨_, rfl⟩
    obtain ⟨A3, hA3⟩ : ∃ A3 : Finset ℕ, A3 = (Finset.Icc 1 N).filter (fun n => 0 ≤ intEval P n + b ∧
        (intEval P n + b).toNat / q ^ (W - l) ∈ E) := ⟨_, rfl⟩
    have hsub : ((Finset.Icc 1 N).filter fun n => 0 ≤ intEval P n + b ∧
        autStructuredMean F hq o (intEval P n + b).toNat ≠
          ∑ i, (if (J i).1 ≤ n ∧ n ≤ (J i).2 then c i (n : ZMod R) else 0)) ⊆
        A1 ∪ A2 ∪ A3 := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnI, h0, hne⟩ := hn
      by_contra hnot
      simp only [hA1, hA2, hA3, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
      obtain ⟨⟨hn1', hlow'⟩, hhigh'⟩ := hnot
      have hn1 := (Finset.mem_Icc.1 hnI).1
      have hnN := (Finset.mem_Icc.1 hnI).2
      have hn₀ : N₀ ≤ n := by have := hn1' hnI; omega
      have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 hnN).trans hNX
      have hlt : hi n < q ^ l := high_quotient_lt hq0 W l _ (by omega) (hyW n hn1 hnX)
      apply hne
      have hsum := level_sum_eq hi N₀ N (q ^ l) hmono (fun e => c e (n : ZMod R)) n hn₀ hnN hlt
      simp only [hJdef]
      rw [hsum]
      simp only [hcdef, hresid]
      exact (coefficient_eq_structured hq F o hzero P d hdper b W l (by omega) hR1 n hn1 h0
        (hyW n hn1 hnX) (hlow' hnI) hlt (fun hav => hhigh' hnI h0
          (by rw [hEdef]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hav⟩))).symm
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le (A1 ∪ A2) A3).trans
      (Nat.add_le_add_right (Finset.card_union_le A1 A2) _))
    have hA1c : (A1.card : ℝ) ≤ N₀ := by
      have : A1.card ≤ N₀ := by
        calc A1.card ≤ (Finset.range N₀).card := Finset.card_le_card (fun n hn => by
              rw [hA1, Finset.mem_filter] at hn
              exact Finset.mem_range.2 hn.2)
          _ = N₀ := Finset.card_range _
      exact_mod_cast this
    have hA2c : (A2.card : ℝ) ≤ cL * N * ((q : ℝ) ^ l) ^ (-sL) + 2 * (q : ℝ) ^ l := by
      rw [hA2]
      exact hlowb l N b
    have hA3c : (A3.card : ℝ) ≤ KH * (X * ((E.card : ℝ) / (q : ℝ) ^ l + (q : ℝ) ^ l / X) ^
        ((s : ℝ)⁻¹) + (q : ℝ) ^ l) := by
      rw [hA3]
      exact hKH X hX1 b hb0 hb W hWint hWc l (by omega) E (by rw [hEdef]; exact Finset.filter_subset _ _)
    have hEc : (E.card : ℝ) ≤ tt * ((q : ℝ) ^ l) ^ (-ρ) * (q : ℝ) ^ l := by
      rw [hEdef]
      exact highBad_card hq hr F.resetDigits l
    have hql : (0 : ℝ) < (q : ℝ) ^ l := pow_pos hqR l
    have hql1 : (1 : ℝ) ≤ (q : ℝ) ^ l := one_le_pow₀ hqR1
    have hu0 : 0 ≤ X * (q : ℝ) ^ (-(δ * l)) := mul_nonneg hX0.le (Real.rpow_nonneg hqR.le _)
    have hG0 : 0 ≤ X * ((q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) :=
      mul_nonneg hX0.le (Real.rpow_nonneg (div_nonneg hql.le hX0.le) _)
    have hlowu : cL * N * ((q : ℝ) ^ l) ^ (-sL) ≤ cL * (X * (q : ℝ) ^ (-(δ * l))) := by
      have h1 : ((q : ℝ) ^ l) ^ (-sL) ≤ (q : ℝ) ^ (-(δ * l)) :=
        pow_rpow_neg_le_rpow hqR1 l (min_le_left _ _)
      have h2 : 0 ≤ ((q : ℝ) ^ l) ^ (-sL) := Real.rpow_nonneg hql.le _
      have h3 : cL * N ≤ cL * X := mul_le_mul_of_nonneg_left hNX hcL
      calc cL * N * ((q : ℝ) ^ l) ^ (-sL) ≤ cL * X * ((q : ℝ) ^ l) ^ (-sL) :=
            mul_le_mul_of_nonneg_right h3 h2
        _ ≤ cL * X * (q : ℝ) ^ (-(δ * l)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hcL hX0.le)
        _ = cL * (X * (q : ℝ) ^ (-(δ * l))) := by ring
    have hXZ := high_term_le hqR1 l s (by omega) hX0 htt0 (min_le_right sL (ρ / s))
      (Nat.cast_nonneg E.card) hEc
    have hXZ0 : 0 ≤ X * ((E.card : ℝ) / (q : ℝ) ^ l + (q : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) :=
      mul_nonneg hX0.le (Real.rpow_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) hql.le)
        (div_nonneg hql.le hX0.le)) _)
    have hA2c' : (A2.card : ℝ) ≤ cL * (X * (q : ℝ) ^ (-(δ * l))) + 2 * (q : ℝ) ^ l := by
      linarith
    have hfin := count_combine hA1c hA2c' hA3c hXZ hXZ0
      (le_max_left KH 0) hKH'0 hu0 hG0 hql1 hN₀0 hK1' hK2' hK3'
    have hcardR : (((Finset.Icc 1 N).filter fun n => 0 ≤ intEval P n + b ∧
        autStructuredMean F hq o (intEval P n + b).toNat ≠
          ∑ i, (if (J i).1 ≤ n ∧ n ≤ (J i).2 then c i (n : ZMod R) else 0)).card : ℝ) ≤
        (A1.card : ℝ) + A2.card + A3.card := by exact_mod_cast hcard
    exact hcardR.trans hfin

end GelfondSarnak.AutomaticOrbits
