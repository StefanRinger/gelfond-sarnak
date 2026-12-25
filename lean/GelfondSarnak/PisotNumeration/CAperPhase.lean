import GelfondSarnak.PisotNumeration.CAperKatai
import GelfondSarnak.PisotNumeration.CAperRat
import GelfondSarnak.PisotNumeration.Interface
import Mathlib.Algebra.Field.GeomSum

/-!
# Fixed polynomial phases (Paper, `ccost:aperiodic-phase`)

Paper, `ccost:aperiodic-phase` (appendices/shared-cost-tools.tex): for a fixed bounded
progression-aperiodic multiplicative `u` and a fixed real polynomial `Q`,
`sup_{I ⊆ [1,X]} |∑_{n ∈ I} u(n) e(Q(n))| = o(X)`; the constant term of `Q` may vary, and a
fixed progression may be imposed.

The proof follows the paper:
* a fixed progression is expanded into rational linear characters (`caperP_indicator`);
* if all positive-degree coefficients of `Q` are rational, the phase is periodic and the
  progression means of `u` vanish (`caperR_rational`);
* otherwise, with `j` the highest irrational degree, the pair correlations of
  `b(n) = 1_I(n) e(Q(n))` are Weyl sums of `Q(pm) − Q(p'm)`, whose `j`-th coefficient
  `Q_j (p^j − p'^j)` is irrational and whose higher coefficients are rational, so they are
  uniformly `o(X)` (`caperH_negl_high`), and `a:katai` (`caper_katai`) applies
  (`caperP_irrational`).

"Progression-aperiodic" is `Morphic.ProgressionAperiodic` (Paper, `master:D`): bounded,
with `N⁻¹ ∑_{1 ≤ n ≤ N, n ≡ a (q)} u(n) → 0` for every fixed `q ≥ 1` and `a ∈ ℤ`;
"multiplicative" is `Morphic.CoprimeMultiplicative`. Intervals `I ⊆ [1, X]` are `[a, b]` with
integer endpoints `1 ≤ a`, `b ≤ N` (as in `Morphic.UniformLinearOrthogonality`), and the
character is `eR` of the Theorem C interface.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open Filter Topology Finset Polynomial GelfondSarnak.Morphic
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The character `eR` is the character `e`. -/
theorem eR_eq_e (t : ℝ) : eR t = e t := by
  rw [eR, e_eq_exp]
  congr 1
  push_cast
  ring

/-! ### The irrational case, through `a:katai` -/

/-- A real number that is not irrational is rational. -/
theorem caperP_rat_of_not_irrational {x : ℝ} (h : ¬ Irrational x) : ∃ q : ℚ, x = q := by
  unfold Irrational at h
  push Not at h
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq.symm⟩

/-- The pair phase `Q(pm) − Q(p'm) = ∑_i Q_i (p^i − p'^i) m^i`. -/
theorem caperP_pair_eval (Q : ℝ[X]) (p p' m : ℕ) :
    Q.eval (((p * m : ℕ) : ℝ)) - Q.eval (((p' * m : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range (Q.natDegree + 1),
        Q.coeff i * ((p : ℝ) ^ i - (p' : ℝ) ^ i) * (m : ℝ) ^ i := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- Paper: proof of ccost:aperiodic-phase, irrational case. If `j ≥ 1` is the highest
degree with an irrational coefficient of `Q`, then for every bounded multiplicative `u`
(no aperiodicity needed), `sup_{[a,b] ⊆ [1,N]} |∑_{n∈[a,b]} u(n) e(Q(n))| = o(N)`. -/
theorem caperP_irrational {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) (hub : BoundedSeq u)
    (Q : ℝ[X]) {j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ Q.natDegree) (hirr : Irrational (Q.coeff j))
    (hrat : ∀ i, j < i → i ≤ Q.natDegree → ∃ q : ℚ, Q.coeff i = q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → b ≤ N →
      ‖∑ n ∈ Finset.Icc a b, u n * e (Q.eval (n : ℝ))‖ ≤ ε * N := by
  intro ε hε
  set bb : ℕ → ℕ × ℕ → ℕ → ℂ := fun _ ab n =>
    if ab.1 ≤ n ∧ n ≤ ab.2 then e (Q.eval (n : ℝ)) else 0 with hbb
  have hb1 : ∀ N ab n, n ∈ Finset.Icc 1 N → ‖bb N ab n‖ ≤ 1 := by
    intro N ab n _
    simp only [hbb]
    split_ifs
    · rw [norm_e]
    · rw [norm_zero]; exact zero_le_one
  have hpair : ∀ p p' : ℕ, p.Prime → p'.Prime → 0 < p → 0 < p' → p ≠ p' →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ ab : ℕ × ℕ,
        ‖∑ m ∈ Finset.Icc 1 (N / max p p'), bb N ab (p * m) * conj (bb N ab (p' * m))‖ ≤
          ε * N := by
    intro p p' _ _ hp hp' hne ε hε
    set c : ℕ → ℝ := fun i => Q.coeff i * ((p : ℝ) ^ i - (p' : ℝ) ^ i) with hc
    have hcirr : Irrational (c j) := by
      have hpj : (p : ℤ) ^ j - (p' : ℤ) ^ j ≠ 0 := by
        intro h0
        have h1 : ((p ^ j : ℕ) : ℤ) = ((p' ^ j : ℕ) : ℤ) := by push_cast; linarith
        exact hne (Nat.pow_left_injective (by omega) (Nat.cast_inj.mp h1))
      have := hirr.mul_intCast hpj
      simpa [hc] using this
    have hcrat : ∀ i, j < i → i ≤ Q.natDegree → ∃ q : ℚ, c i = q := by
      intro i hi1 hi2
      obtain ⟨q, hq⟩ := hrat i hi1 hi2
      exact ⟨q * ((p : ℚ) ^ i - (p' : ℚ) ^ i), by simp [hc, hq]⟩
    obtain ⟨C, hC⟩ := caperH_negl_high c hj hjd hcirr hcrat (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop ⌈2 * C / ε⌉₊] with N hN ab
    have hN' : 2 * C / ε ≤ N := Nat.ceil_le.mp hN
    set J := (Finset.Icc 1 (N / max p p')).filter
      (fun m => (ab.1 ≤ p * m ∧ p * m ≤ ab.2) ∧ (ab.1 ≤ p' * m ∧ p' * m ≤ ab.2)) with hJ
    have hsum : ∑ m ∈ Finset.Icc 1 (N / max p p'), bb N ab (p * m) * conj (bb N ab (p' * m)) =
        ∑ m ∈ J, e (∑ i ∈ Finset.range (Q.natDegree + 1), c i * (m : ℝ) ^ i) := by
      rw [hJ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hphase : e (Q.eval (((p * m : ℕ) : ℝ))) * conj (e (Q.eval (((p' * m : ℕ) : ℝ)))) =
          e (∑ i ∈ Finset.range (Q.natDegree + 1), c i * (m : ℝ) ^ i) := by
        rw [← e_neg, ← e_add, ← sub_eq_add_neg, caperP_pair_eval]
      by_cases h1 : ab.1 ≤ p * m ∧ p * m ≤ ab.2 <;>
        by_cases h2 : ab.1 ≤ p' * m ∧ p' * m ≤ ab.2 <;>
        simp only [hbb, h1, h2, ↓reduceIte, and_self, and_false, false_and, map_zero, mul_zero,
          zero_mul, hphase]
    rw [hsum]
    have hconv : (J : Set ℕ).OrdConnected := by
      refine ⟨fun x hx z hz m hm => ?_⟩
      simp only [hJ, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hz ⊢
      obtain ⟨hm1, hm2⟩ := hm
      have a1 := Nat.mul_le_mul_left p hm1
      have a2 := Nat.mul_le_mul_left p hm2
      have a3 := Nat.mul_le_mul_left p' hm1
      have a4 := Nat.mul_le_mul_left p' hm2
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hle : ∀ m ∈ J, m ≤ N := by
      intro m hm
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      exact this.trans (Nat.div_le_self _ _)
    refine (hC J hconv N hle).trans ?_
    rw [div_le_iff₀ hε] at hN'
    linarith
  have hK := caper_katai bb hb1 0 hpair hu hub ε hε
  filter_upwards [hK] with N hN a b ha hb
  have h := hN (a, b)
  have hs : ∑ n ∈ Finset.Icc 1 N, u n * bb N (a, b) n = ∑ n ∈ Finset.Icc a b, u n * e (Q.eval (n : ℝ)) := by
    have hI : Finset.Icc a b = (Finset.Icc 1 N).filter (fun n => a ≤ n ∧ n ≤ b) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hI, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hbb]
    split_ifs <;> simp
  rwa [hs] at h

/-- Paper: ccost:aperiodic-phase (interval form, the phase `e`). For a fixed bounded
progression-aperiodic multiplicative `u` and a fixed real polynomial `Q`,
`sup_{[a,b] ⊆ [1,N]} |∑_{n ∈ [a,b]} u(n) e(Q(n))| = o(N)`. -/
theorem caperP_interval {u : ℕ → ℂ} (hu : CoprimeMultiplicative u)
    (hap : ProgressionAperiodic u) (Q : ℝ[X]) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → b ≤ N →
      ‖∑ n ∈ Finset.Icc a b, u n * e (Q.eval (n : ℝ))‖ ≤ ε * N := by
  classical
  set S := (Finset.Icc 1 Q.natDegree).filter (fun i => Irrational (Q.coeff i)) with hS
  rcases Finset.eq_empty_or_nonempty S with hSe | hSne
  · refine caperR_rational hap Q fun i hi1 hi2 => ?_
    have : i ∉ S := by rw [hSe]; exact Finset.notMem_empty i
    have hni : ¬ Irrational (Q.coeff i) := fun h =>
      this (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi2⟩, h⟩)
    exact caperP_rat_of_not_irrational hni
  · set j := S.max' hSne with hj
    have hjS := Finset.mem_filter.mp (S.max'_mem hSne)
    obtain ⟨hj1, hjd⟩ := Finset.mem_Icc.mp hjS.1
    refine caperP_irrational hu hap.1 Q hj1 hjd hjS.2 fun i hi1 hi2 => ?_
    have hni : ¬ Irrational (Q.coeff i) := fun h =>
      (not_le.mpr hi1) (S.le_max' i (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hi2⟩, h⟩))
    exact caperP_rat_of_not_irrational hni

/-! ### Fixed progressions and varying constant terms -/

/-- Rational linear characters detect a progression:
`1_{q ∣ x} = q⁻¹ ∑_{t < q} e(t x / q)`. -/
theorem caperP_indicator {q : ℕ} (hq : 0 < q) (x : ℤ) :
    (if (q : ℤ) ∣ x then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * ∑ t ∈ Finset.range q, e ((t : ℝ) * ((x : ℝ) / q)) := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp_rw [e_nat_mul]
  by_cases h : (q : ℤ) ∣ x
  · obtain ⟨w, hw⟩ := h
    have : e ((x : ℝ) / q) = 1 := by
      rw [hw]; push_cast
      rw [mul_div_cancel_left₀ _ hqr, e_intCast]
    have h' : (q : ℤ) ∣ x := ⟨w, hw⟩
    simp only [h', ↓reduceIte, this]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ hqc).symm
  · simp only [h, ↓reduceIte]
    have hne : e ((x : ℝ) / q) ≠ 1 := by
      intro h1
      obtain ⟨z, hz⟩ := (e_eq_one_iff _).mp h1
      apply h
      refine ⟨z, ?_⟩
      have : (x : ℝ) = q * z := by rw [← hz]; field_simp
      exact_mod_cast this
    have hpow : e ((x : ℝ) / q) ^ q = 1 := by
      rw [← e_nat_mul, mul_div_cancel₀ _ hqr, e_intCast]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]

/-- Paper: ccost:aperiodic-phase (fixed progression, varying constant term, the phase `e`). -/
theorem caperP_progression {u : ℕ → ℂ} (hu : CoprimeMultiplicative u)
    (hap : ProgressionAperiodic u) (Q : ℝ[X]) (q : ℕ) (hq : 1 ≤ q) (r : ℤ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (c : ℝ) (a b : ℕ), 1 ≤ a → b ≤ N →
      ‖∑ n ∈ (Finset.Icc a b).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD (q : ℤ)]),
          u n * e (Q.eval (n : ℝ) + c)‖ ≤ ε * N := by
  intro ε hε
  have hq0 : 0 < q := hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  set Qt : ℕ → ℝ[X] := fun t => Q - C ((t : ℝ) / q) * X with hQt
  have hall : ∀ t ∈ Finset.range q, ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → b ≤ N →
      ‖∑ n ∈ Finset.Icc a b, u n * e ((Qt t).eval (n : ℝ))‖ ≤ ε * N :=
    fun t _ => caperP_interval hu hap (Qt t) ε hε
  rw [← Filter.eventually_all_finset] at hall
  filter_upwards [hall] with N hN c a b ha hb
  have hexp : ∀ n : ℕ, (if (n : ℤ) ≡ r [ZMOD (q : ℤ)] then u n * e (Q.eval (n : ℝ) + c) else 0) =
      (q : ℂ)⁻¹ * ∑ t ∈ Finset.range q,
        e (c + (t : ℝ) * ((r : ℝ) / q)) * (u n * e ((Qt t).eval (n : ℝ))) := by
    intro n
    have hind := caperP_indicator hq0 (r - n)
    have e1 : (if (n : ℤ) ≡ r [ZMOD (q : ℤ)] then u n * e (Q.eval (n : ℝ) + c) else 0) =
        (if (q : ℤ) ∣ (r - n) then (1 : ℂ) else 0) * (u n * e (Q.eval (n : ℝ) + c)) := by
      by_cases h : (n : ℤ) ≡ r [ZMOD (q : ℤ)]
      · simp only [h, Int.modEq_iff_dvd.mp h, ↓reduceIte, one_mul]
      · have h' : ¬ (q : ℤ) ∣ (r - n) := fun h'' => h (Int.modEq_iff_dvd.mpr h'')
        simp only [h, h', ↓reduceIte, zero_mul]
    rw [e1, hind, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have : e ((t : ℝ) * (((r - n : ℤ) : ℝ) / q)) * e (Q.eval (n : ℝ) + c) =
        e (c + (t : ℝ) * ((r : ℝ) / q)) * e ((Qt t).eval (n : ℝ)) := by
      rw [← e_add, ← e_add]
      congr 1
      simp only [hQt, eval_sub, eval_mul, eval_C, eval_X]
      push_cast
      ring
    calc e ((t : ℝ) * (((r - n : ℤ) : ℝ) / q)) * (u n * e (Q.eval (n : ℝ) + c))
        = u n * (e ((t : ℝ) * (((r - n : ℤ) : ℝ) / q)) * e (Q.eval (n : ℝ) + c)) := by ring
      _ = _ := by rw [this]; ring
  rw [Finset.sum_filter, Finset.sum_congr rfl fun n _ => hexp n, ← Finset.mul_sum,
    Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hqr]
  calc ‖∑ t ∈ Finset.range q, e (c + (t : ℝ) * ((r : ℝ) / q)) *
        ∑ n ∈ Finset.Icc a b, u n * e ((Qt t).eval (n : ℝ))‖
      ≤ ∑ t ∈ Finset.range q, ‖e (c + (t : ℝ) * ((r : ℝ) / q)) *
        ∑ n ∈ Finset.Icc a b, u n * e ((Qt t).eval (n : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ Finset.range q, ε * N := Finset.sum_le_sum fun t ht => by
        rw [norm_mul, norm_e, one_mul]
        exact hN t ht a b ha hb
    _ = q * (ε * N) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The statements of `ccost:aperiodic-phase` -/

/-- Paper: ccost:aperiodic-phase. For a fixed bounded progression-aperiodic multiplicative
`u` (`master:D`) and a fixed real polynomial `Q`,
`sup_{I ⊆ [1,N]} |∑_{n ∈ I} u(n) e(Q(n))| = o(N)`, intervals `I = [a, b]` with integer
endpoints. -/
theorem caper_aperiodic_phase {u : ℕ → ℂ} (hu : CoprimeMultiplicative u)
    (hap : ProgressionAperiodic u) (Q : ℝ[X]) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → b ≤ N →
      ‖∑ n ∈ Finset.Icc a b, u n * eR (Q.eval (n : ℝ))‖ ≤ ε * N := by
  simp_rw [eR_eq_e]
  exact caperP_interval hu hap Q

/-- Paper: ccost:aperiodic-phase, with its two riders: "the constant term of `Q` may vary,
and a fixed progression may be imposed". For a fixed progression `n ≡ r (mod q)`, uniformly in
the interval `[a, b] ⊆ [1, N]` and in the constant term `c ∈ ℝ`,
`|∑_{n ∈ [a,b], n ≡ r (q)} u(n) e(Q(n) + c)| = o(N)`. -/
theorem caper_aperiodic_phase_progression {u : ℕ → ℂ} (hu : CoprimeMultiplicative u)
    (hap : ProgressionAperiodic u) (Q : ℝ[X]) (q : ℕ) (hq : 1 ≤ q) (r : ℤ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (c : ℝ) (a b : ℕ), 1 ≤ a → b ≤ N →
      ‖∑ n ∈ (Finset.Icc a b).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD (q : ℤ)]),
          u n * eR (Q.eval (n : ℝ) + c)‖ ≤ ε * N := by
  simp_rw [eR_eq_e]
  exact caperP_progression hu hap Q q hq r

/-- `ccost:aperiodic-phase` in the cut convention of the Theorem C interface: real scale
`X`, the positive integers `n ≤ ⌊X⌋` in a real interval `[lower, upper]` and in the fixed
progression `n ≡ r (mod q)` (`Targets.ProgressionCut.indices`), uniformly in the interval and
in the constant term `c`. -/
theorem caper_aperiodic_phase_cut {u : ℕ → ℂ} (hu : CoprimeMultiplicative u)
    (hap : ProgressionAperiodic u) (Q : ℝ[X]) (q : ℕ) (hq : 1 ≤ q) (r : ℤ) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (cut : GelfondSarnak.Targets.ProgressionCut),
      cut.modulus = q → cut.residue = r → ∀ c : ℝ,
        ‖∑ n ∈ cut.indices ⌊X⌋₊, u n * eR (Q.eval (n : ℝ) + c)‖ ≤ ε * X := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (caper_aperiodic_phase_progression hu hap Q q hq r ε hε)
  refine ⟨N₀ + 1, fun X hX cut hmod hres c => ?_⟩
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  set N := ⌊X⌋₊ with hNdef
  have hN : N₀ ≤ N := by
    rw [hNdef]; exact Nat.le_floor (by linarith)
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0
  set a := max 1 ⌈cut.lower⌉₊ with ha
  set b := min N ⌊cut.upper⌋₊ with hb
  have hI : cut.indices N = (Finset.Icc a b).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD (q : ℤ)]) := by
    ext n
    simp only [GelfondSarnak.Targets.ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc,
      hmod, hres, ha, hb]
    constructor
    · rintro ⟨⟨h1, h2⟩, hl, hu', hm⟩
      refine ⟨⟨max_le h1 (Nat.ceil_le.mpr hl), le_min h2 ?_⟩, hm⟩
      exact Nat.le_floor hu'
    · rintro ⟨⟨h1, h2⟩, hm⟩
      have h1' := le_of_max_le_left h1
      have h1'' := le_of_max_le_right h1
      have h2' := le_of_le_min_left h2
      have h2'' := le_of_le_min_right h2
      refine ⟨⟨h1', h2'⟩, Nat.ceil_le.mp h1'', ?_, hm⟩
      have hpos : (1 : ℝ) ≤ n := by exact_mod_cast h1'
      have hfl : 1 ≤ ⌊cut.upper⌋₊ := le_trans h1' h2''
      have hup : 0 ≤ cut.upper := by
        by_contra hneg
        rw [Nat.floor_eq_zero.mpr (by linarith)] at hfl
        omega
      exact (Nat.le_floor_iff hup).mp h2''
  rw [hI]
  refine (hN₀ N hN c a b (le_max_left _ _) (min_le_left _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left hNX hε.le

end

end GelfondSarnak.PisotNumeration
