import GelfondSarnak.AutomaticOrbits.AperiodicStatements
import GelfondSarnak.PisotNumeration.CAperPhase
import GelfondSarnak.PisotNumeration.CAperWeyl

/-!
# The product of orbit means, by two ends and aperiodicity

Paper: proof of `b:aperiodic-orbit` ("For the product of orbit means apply the two-ends
approximation from §`b:two-ends` with fixed `l` in all bases. The normalized error has upper
limit `O(‖u‖_∞ e^{−δl})` for some fixed `δ > 0` by the two pullback estimates. The approximate
function is constant on boundedly many progression intervals with fixed moduli depending on `l`,
independently of the shifts and scale. Each contributes `o_l(X)` by aperiodicity: the uniform
estimate on prefixes follows by splitting at `εX` and taking `ε ↓ 0`, and intervals by
subtraction. Taking `X` to infinity first, then `l` to infinity").

* `aper_periodic_sum`: `∑_{n ∈ [α, β]} u(n) h(n) = o(N)` uniformly in `[α, β] ⊂ [1, N]` and in
  functions `h` of modulus `≤ 1` that are periodic modulo a fixed `R` (aperiodicity,
  `PisotNumeration.caper_aperiodic_phase_progression`).
* `aper_combination_sum`: a product over the bases of combinations of interval indicators with
  periodic coefficients.
* `aperStructured_of : TwoEndsShiftStatement → AperStructuredStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- Paper: proof of `b:aperiodic-orbit` ("Each contributes `o_l(X)` by aperiodicity"):
periodic functions of a fixed period against an aperiodic multiplicative `u`, uniformly in the
interval and in the periodic function. -/
theorem aper_periodic_sum {u : ℕ → ℂ} (hu : Morphic.CoprimeMultiplicative u)
    (hap : Morphic.ProgressionAperiodic u) {R : ℕ} (hR : 1 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ → ℂ, (∀ n, ‖h n‖ ≤ 1) → (∀ n, h n = h (n % R)) →
      ∀ α β : ℕ, 1 ≤ α → β ≤ N →
        ‖∑ n ∈ Finset.Icc α β, u n * h n‖ ≤ R * (ε * N) := by
  have hall : ∀ r : Fin R, ∀ᶠ N : ℕ in atTop, ∀ α β : ℕ, 1 ≤ α → β ≤ N →
      ‖∑ n ∈ (Finset.Icc α β).filter (fun n : ℕ => (n : ℤ) ≡ ((r : ℕ) : ℤ) [ZMOD (R : ℤ)]),
          u n‖ ≤ ε * N := by
    intro r
    filter_upwards [caper_aperiodic_phase_progression hu hap 0 R hR ((r : ℕ) : ℤ) ε hε]
      with N hN α β hα hβ
    have h := hN 0 α β hα hβ
    simp only [Polynomial.eval_zero, add_zero, eR, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one] at h
    exact h
  rw [← Filter.eventually_all] at hall
  filter_upwards [hall] with N hN h hh hper α β hα hβ
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc α β) (t := Finset.range R)
    (g := fun n => n % R) (fun n _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun n => u n * h n)
  rw [← hfib]
  have hinner : ∀ r ∈ Finset.range R, ∑ n ∈ (Finset.Icc α β).filter (fun n => n % R = r),
      u n * h n = h r * ∑ n ∈ (Finset.Icc α β).filter
        (fun n : ℕ => (n : ℤ) ≡ (r : ℤ) [ZMOD (R : ℤ)]), u n := by
    intro r hr
    have hr' : r < R := Finset.mem_range.mp hr
    rw [Finset.mul_sum]
    have hfilt : (Finset.Icc α β).filter (fun n : ℕ => (n : ℤ) ≡ (r : ℤ) [ZMOD (R : ℤ)]) =
        (Finset.Icc α β).filter (fun n => n % R = r) := by
      apply Finset.filter_congr
      intro n _
      rw [Int.natCast_modEq_iff]
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt hr']
    rw [hfilt]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnr : n % R = r := (Finset.mem_filter.mp hn).2
    rw [hper n, hnr]
    ring
  rw [Finset.sum_congr rfl hinner]
  calc _ ≤ ∑ r ∈ Finset.range R, ‖h r * ∑ n ∈ (Finset.Icc α β).filter
        (fun n : ℕ => (n : ℤ) ≡ (r : ℤ) [ZMOD (R : ℤ)]), u n‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range R, ε * N := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [norm_mul]
        have h1 := hN ⟨r, Finset.mem_range.mp hr⟩ α β hα hβ
        calc _ ≤ 1 * (ε * N) := mul_le_mul (hh r) h1 (norm_nonneg _) zero_le_one
          _ = ε * N := one_mul _
    _ = R * (ε * N) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Paper: proof of `b:aperiodic-orbit` ("The approximate function is constant on boundedly
many progression intervals with fixed moduli depending on `l`"): a product over the bases of
combinations of `m_a` interval indicators with coefficients depending on `n mod R_a`. -/
theorem aper_combination_sum {t : ℕ} (R : Fin t → ℕ) (hR : ∀ a, 1 ≤ R a) (m : Fin t → ℕ)
    (J : ∀ a, Fin (m a) → ℕ × ℕ) (c : ∀ a, Fin (m a) → ZMod (R a) → ℂ)
    (hc : ∀ a i r, ‖c a i r‖ ≤ 1) (u : ℕ → ℂ) {N : ℕ} {Bε : ℝ}
    (hper : ∀ h : ℕ → ℂ, (∀ n, ‖h n‖ ≤ 1) → (∀ n, h n = h (n % ∏ a, R a)) →
      ∀ α β : ℕ, 1 ≤ α → β ≤ N → ‖∑ n ∈ Finset.Icc α β, u n * h n‖ ≤ Bε)
    (hBε : 0 ≤ Bε) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : m₂ ≤ N) :
    ‖∑ n ∈ Finset.Icc m₁ m₂, u n * ∏ a, ∑ i,
        (if (J a i).1 ≤ n ∧ n ≤ (J a i).2 then c a i (n : ZMod (R a)) else 0)‖ ≤
      (∏ a, (m a : ℝ)) * Bε := by
  set RR := ∏ a, R a with hRR
  have hdvd : ∀ a, R a ∣ RR := fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  have hexp : ∀ n, ∏ a, ∑ i,
      (if (J a i).1 ≤ n ∧ n ≤ (J a i).2 then c a i (n : ZMod (R a)) else 0) =
      ∑ x : ∀ a, Fin (m a), ∏ a,
        (if (J a (x a)).1 ≤ n ∧ n ≤ (J a (x a)).2 then c a (x a) (n : ZMod (R a)) else 0) :=
    fun n => Fintype.prod_sum _
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ x : ∀ a, Fin (m a), ‖∑ n ∈ Finset.Icc m₁ m₂, u n * ∏ a,
      (if (J a (x a)).1 ≤ n ∧ n ≤ (J a (x a)).2 then c a (x a) (n : ZMod (R a)) else 0)‖ ≤ Bε := by
    intro x
    set T := (Finset.Icc m₁ m₂).filter (fun n => ∀ a, (J a (x a)).1 ≤ n ∧ n ≤ (J a (x a)).2)
      with hT
    set h : ℕ → ℂ := fun n => ∏ a, c a (x a) (n : ZMod (R a)) with hh
    have hprod : ∀ n, ∏ a,
        (if (J a (x a)).1 ≤ n ∧ n ≤ (J a (x a)).2 then c a (x a) (n : ZMod (R a)) else 0) =
        if (∀ a, (J a (x a)).1 ≤ n ∧ n ≤ (J a (x a)).2) then h n else 0 := by
      intro n
      split_ifs with hall
      · exact Finset.prod_congr rfl fun a _ => if_pos (hall a)
      · push Not at hall
        obtain ⟨a, ha⟩ := hall
        apply Finset.prod_eq_zero (Finset.mem_univ a)
        rw [if_neg]
        intro h'
        exact absurd h'.2 (not_le.mpr (ha h'.1))
    simp_rw [hprod, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · rw [← hT, hTe, Finset.sum_empty, norm_zero]; exact hBε
    have hOC : (T : Set ℕ).OrdConnected := by
      constructor
      intro y hy z hz w hw
      simp only [hT, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc] at hy hz ⊢
      refine ⟨⟨hy.1.1.trans hw.1, hw.2.trans hz.1.2⟩, fun a => ?_⟩
      exact ⟨(hy.2 a).1.trans hw.1, hw.2.trans (hz.2 a).2⟩
    rw [← hT, caperW_eq_Icc hOC hTne]
    have hmin : 1 ≤ T.min' hTne := by
      have := (Finset.mem_filter.mp (T.min'_mem hTne)).1
      exact hm₁.trans (Finset.mem_Icc.mp this).1
    have hmax : T.max' hTne ≤ N := by
      have := (Finset.mem_filter.mp (T.max'_mem hTne)).1
      exact (Finset.mem_Icc.mp this).2.trans hm₂
    refine hper h (fun n => ?_) (fun n => ?_) _ _ hmin hmax
    · exact (Finset.norm_prod_le _ _).trans
        (Finset.prod_le_one₀ (fun a _ => norm_nonneg _) (fun a _ => hc a _ _))
    · simp only [hh]
      refine Finset.prod_congr rfl fun a _ => ?_
      congr 1
      rw [ZMod.natCast_eq_natCast_iff']
      exact (Nat.mod_mod_of_dvd n (hdvd a)).symm
  calc _ ≤ ∑ x : ∀ a, Fin (m a), Bε := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun x _ => hterm x)
    _ = (∏ a, (m a : ℝ)) * Bε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
        simp

/-- Paper: proof of `b:aperiodic-orbit`, the product of orbit means, from the two-ends
approximation of §`b:two-ends` (`TwoEndsShiftStatement`) at a fixed level `l` in every base and
aperiodicity (`aper_periodic_sum`). -/
theorem aperStructured_of (hTE : TwoEndsShiftStatement) : AperStructuredStatement := by
  intro t q hq S _ _ M F o ho hzero P hP hdeg hlc hPn' u hu hap Cb hCb ε hε
  obtain ⟨Cu, hCu⟩ := hap.1
  set Bu := max Cu 1 with hBu
  have hBu0 : 0 < Bu := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hu' : ∀ n, ‖u n‖ ≤ Bu := fun n => (hCu n).trans (le_max_left _ _)
  have hTE' := fun a => hTE (q a) (hq a) (S a) (M a) (F a) P hP hdeg hlc Cb hCb
  choose R δ K hδ hRK hmain using hTE'
  set s := P.natDegree with hs
  have hs1 : 1 ≤ s := hdeg
  set κ := ε / (16 * Bu) with hκ
  have hκ0 : 0 < κ := by positivity
  have hq1 : ∀ a, (1 : ℝ) < q a := fun a => by
    exact_mod_cast (show 1 < q a by have := hq a; omega)
  -- the level `l`
  have hlim : Tendsto (fun l : ℕ => ∑ a, |K a| * (q a : ℝ) ^ (-(δ a * l))) atTop (𝓝 0) := by
    have h : Tendsto (fun l : ℕ => ∑ a, |K a| * (q a : ℝ) ^ (-(δ a * l))) atTop
        (𝓝 (∑ _a : Fin t, |K _a| * 0)) := by
      apply tendsto_finset_sum
      intro a _
      apply Tendsto.const_mul
      have hbase : (q a : ℝ) ^ (-δ a) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (hq1 a) (by linarith [hδ a])
      have hbase0 : 0 ≤ (q a : ℝ) ^ (-δ a) := Real.rpow_nonneg (by positivity) _
      have heq : ∀ l : ℕ, (q a : ℝ) ^ (-(δ a * l)) = ((q a : ℝ) ^ (-δ a)) ^ l := by
        intro l
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        ring_nf
      simp_rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hbase0 hbase
    simpa using h
  obtain ⟨l, hl⟩ := (hlim.eventually (ge_mem_nhds hκ0)).exists
  -- the fixed moduli and the number of interval pieces
  set Rt := ∏ a, R a l with hRt
  have hRt1 : 1 ≤ Rt := Finset.one_le_prod' fun a _ => (hRK a l).1
  have hRt0 : (0 : ℝ) < Rt := by exact_mod_cast hRt1
  set Tl := ∏ a, (|K a| * (q a : ℝ) ^ l) with hTl
  have hTl0 : 0 ≤ Tl := Finset.prod_nonneg fun a _ => by positivity
  set ε₁ := ε / (4 * (Tl + 1) * Rt) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (aper_periodic_sum hu hap hRt1 hε₁0)
  -- the remaining exceptional terms at fixed `l`
  have hφ : Tendsto (fun X : ℝ => ∑ a, |K a| * (((q a : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) +
      (q a : ℝ) ^ l / X)) atTop (𝓝 0) := by
    have h : Tendsto (fun X : ℝ => ∑ a, |K a| * (((q a : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) +
        (q a : ℝ) ^ l / X)) atTop (𝓝 (∑ _a : Fin t, |K _a| * ((0 : ℝ) ^ ((s : ℝ)⁻¹) + 0))) := by
      apply tendsto_finset_sum
      intro a _
      apply Tendsto.const_mul
      have h0 : Tendsto (fun X : ℝ => (q a : ℝ) ^ l / X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      exact (h0.rpow_const (Or.inr (by positivity))).add h0
    have hz : (0 : ℝ) ^ ((s : ℝ)⁻¹) = 0 :=
      Real.zero_rpow (inv_ne_zero (by exact_mod_cast (show s ≠ 0 by omega)))
    simpa [hz] using h
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hφ.eventually (ge_mem_nhds hκ0))
  refine ⟨max (max 2 X₁) (max (N₀ : ℝ) (∑ a, (q a : ℝ) ^ (2 * l))),
    fun X hX b hb m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXX₁ : X₁ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXN₀ : (N₀ : ℝ) ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXq : ∑ a, (q a : ℝ) ^ (2 * l) ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX0 : 0 < X := by linarith
  have hql : ∀ a, (q a : ℝ) ^ (2 * l) ≤ X := fun a =>
    (Finset.single_le_sum (fun a _ => by positivity) (Finset.mem_univ a)).trans hXq
  set N := ⌊X⌋₊ with hNdef
  have hNN₀ : N₀ ≤ N := Nat.le_floor hXN₀
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hm₂N : m₂ ≤ N := Nat.le_floor hm₂
  -- the two-ends data at this scale
  have hdat := fun a => hmain a X hX2 l (hql a) ((b a : ℕ) : ℤ) (Int.natCast_nonneg _)
    (by rw [Int.cast_natCast]; exact hb a) (o a) (ho a) (hzero a)
  choose mm JJ cc hmm hcc hone hexc using hdat
  set A : Fin t → ℕ → ℂ := fun a n => ∑ i,
    (if (JJ a i).1 ≤ n ∧ n ≤ (JJ a i).2 then cc a i (n : ZMod (R a l)) else 0) with hA
  set V : Fin t → ℕ → ℂ := fun a n =>
    autStructuredMean (F a) (hq a) (o a) ((intEval P n).toNat + b a) with hV
  set E : Fin t → Finset ℕ := fun a => (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    0 ≤ intEval P n + ((b a : ℕ) : ℤ) ∧
      autStructuredMean (F a) (hq a) (o a) (intEval P n + ((b a : ℕ) : ℤ)).toNat ≠
        ∑ i, (if (JJ a i).1 ≤ n ∧ n ≤ (JJ a i).2 then cc a i (n : ZMod (R a l)) else 0)
    with hE
  have hVb : ∀ a n, ‖V a n‖ ≤ 1 := fun a n =>
    (F a).norm_paddedWordMean_le (hq a) _ (o a) 1 (ho a) _
  have hdiff : ∀ n ∈ Finset.Icc m₁ m₂, ‖u n * (∏ a, V a n - ∏ a, A a n)‖ ≤
      2 * Bu * ∑ a, (if n ∈ E a then (1 : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2.trans hm₂N
    have hnn : 0 ≤ intEval P n := Int.floor_nonneg.mpr (hPn' n hn1)
    by_cases hall : ∀ a, n ∉ E a
    · have heq : ∀ a, V a n = A a n := by
        intro a
        by_contra hne
        apply hall a
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, by omega, ?_⟩
        have harg : (intEval P n + ((b a : ℕ) : ℤ)).toNat = (intEval P n).toNat + b a := by
          omega
        rw [harg]
        exact hne
      rw [Finset.prod_congr rfl fun a _ => heq a, sub_self, mul_zero, norm_zero]
      positivity
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      have h1 : (1 : ℝ) ≤ ∑ a, (if n ∈ E a then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = if n ∈ E a then (1 : ℝ) else 0 := by rw [if_pos ha]
          _ ≤ _ := Finset.single_le_sum (f := fun a => if n ∈ E a then (1 : ℝ) else 0)
              (fun a _ => by positivity) (Finset.mem_univ a)
      have h2 : ‖∏ a, V a n - ∏ a, A a n‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        have hpV : ‖∏ a, V a n‖ ≤ 1 := (Finset.norm_prod_le _ _).trans
          (Finset.prod_le_one₀ (fun a _ => norm_nonneg _) (fun a _ => hVb a n))
        have hpA : ‖∏ a, A a n‖ ≤ 1 := (Finset.norm_prod_le _ _).trans
          (Finset.prod_le_one₀ (fun a _ => norm_nonneg _) (fun a _ => hone a n))
        linarith
      rw [norm_mul]
      calc ‖u n‖ * ‖∏ a, V a n - ∏ a, A a n‖ ≤ Bu * 2 :=
            mul_le_mul (hu' n) h2 (norm_nonneg _) hBu0.le
        _ = 2 * Bu * 1 := by ring
        _ ≤ 2 * Bu * ∑ a, (if n ∈ E a then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the exceptional sum
  have hexcsum : ‖∑ n ∈ Finset.Icc m₁ m₂, u n * (∏ a, V a n - ∏ a, A a n)‖ ≤ ε / 4 * X := by
    have hcnt : ∀ a, ∑ n ∈ Finset.Icc m₁ m₂, (if n ∈ E a then (1 : ℝ) else 0) ≤
        |K a| * (X * (q a : ℝ) ^ (-(δ a * l)) + X * ((q a : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) +
          (q a : ℝ) ^ l) := by
      intro a
      rw [Finset.sum_boole]
      have hsub : (((Finset.Icc m₁ m₂).filter fun n => n ∈ E a).card : ℝ) ≤ ((E a).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
      have hK := hexc a
      have hnonneg : 0 ≤ X * (q a : ℝ) ^ (-(δ a * l)) + X * ((q a : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) +
          (q a : ℝ) ^ l := by positivity
      calc _ ≤ ((E a).card : ℝ) := hsub
        _ ≤ K a * (X * (q a : ℝ) ^ (-(δ a * l)) + X * ((q a : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) +
              (q a : ℝ) ^ l) := hK
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) hnonneg
    have hsplitK : ∑ a, |K a| * (X * (q a : ℝ) ^ (-(δ a * l)) +
          X * ((q a : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) + (q a : ℝ) ^ l) =
        X * ∑ a, |K a| * (q a : ℝ) ^ (-(δ a * l)) +
          X * ∑ a, |K a| * (((q a : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) + (q a : ℝ) ^ l / X) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp
      ring
    have hφX := hX₁ X hXX₁
    calc _ ≤ ∑ n ∈ Finset.Icc m₁ m₂, 2 * Bu * ∑ a, (if n ∈ E a then (1 : ℝ) else 0) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hdiff)
      _ = 2 * Bu * ∑ a, ∑ n ∈ Finset.Icc m₁ m₂, (if n ∈ E a then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 2 * Bu * ∑ a, |K a| * (X * (q a : ℝ) ^ (-(δ a * l)) +
            X * ((q a : ℝ) ^ l / X) ^ ((s : ℝ)⁻¹) + (q a : ℝ) ^ l) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hcnt a) (by positivity)
      _ ≤ 2 * Bu * (X * κ + X * κ) := by
          rw [hsplitK]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left hl hX0.le)
            (mul_le_mul_of_nonneg_left hφX hX0.le)
      _ = ε / 4 * X := by rw [hκ]; field_simp; ring
  -- the main term
  have hmainsum : ‖∑ n ∈ Finset.Icc m₁ m₂, u n * ∏ a, A a n‖ ≤ ε / 4 * X := by
    have hper := hN₀ N hNN₀
    have h := aper_combination_sum (fun a => R a l) (fun a => (hRK a l).1) mm JJ cc hcc u
      (N := N) (Bε := Rt * (ε₁ * N)) (fun h hh hp α β hα hβ => hper h hh hp α β hα hβ)
      (by positivity) hm₁ hm₂N
    have hmT : ∏ a, (mm a : ℝ) ≤ Tl :=
      Finset.prod_le_prod₀ (fun a _ => Nat.cast_nonneg _)
        (fun a _ => (hmm a).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    calc _ ≤ (∏ a, (mm a : ℝ)) * (Rt * (ε₁ * N)) := h
      _ ≤ Tl * (Rt * (ε₁ * N)) := mul_le_mul_of_nonneg_right hmT (by positivity)
      _ ≤ (Tl + 1) * (Rt * (ε₁ * X)) := by
          apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ hRt0.le
          exact mul_le_mul_of_nonneg_left hNX hε₁0.le
      _ = ε / 4 * X := by rw [hε₁]; field_simp
  have hsplit : ∑ n ∈ Finset.Icc m₁ m₂, u n * ∏ a, V a n =
      ∑ n ∈ Finset.Icc m₁ m₂, u n * (∏ a, V a n - ∏ a, A a n) +
        ∑ n ∈ Finset.Icc m₁ m₂, u n * ∏ a, A a n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  show ‖∑ n ∈ Finset.Icc m₁ m₂, u n * ∏ a, V a n‖ ≤ ε * X
  rw [hsplit]
  calc _ ≤ ε / 4 * X + ε / 4 * X := (norm_add_le _ _).trans (add_le_add hexcsum hmainsum)
    _ ≤ ε * X := by nlinarith

end GelfondSarnak.AutomaticOrbits
