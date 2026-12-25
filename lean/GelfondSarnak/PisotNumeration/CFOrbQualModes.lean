import GelfondSarnak.PisotNumeration.CFOrbInterval
import GelfondSarnak.PisotNumeration.CTermTableModes

/-!
# The qualitative mode estimate on one piece

Paper, proof of Theorem `c:finite-state-orbit`, qualitative part: "the mean approximation of
the finite tables by fixed trigonometric polynomials (uniformly in the shifts) and Lemma
`ccost:aperiodic-phase` for every fixed mode on a fixed progression".

At a fixed smoothing level `H'` the Fejér modes are finitely many; each is a fixed polynomial
phase on a fixed progression `n ≡ r (mod T)`, hence `o(N)` uniformly in the interval
(`caper_aperiodic_phase_progression`); the unit modes of the majorant are `o(N)` by
`cterm_class_mode`. The smoothing (`cfOrb_class_smooth_complex`) then bounds a table of the
torus point against the weight `1_{[m₁,m₂]}u` on one piece.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Targets Finset Filter
open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cfOrb_filter_zmod (T r : ℕ) (hr : r < T) (a b : ℕ) :
    (Icc a b).filter (fun n : ℕ => (n : ℤ) ≡ (r : ℤ) [ZMOD (T : ℤ)]) =
      (Icc a b).filter (fun n => n % T = r) := by
  ext n
  simp only [mem_filter, Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt hr]

/-- Paper: ccost:aperiodic-phase (with a fixed progression) for the finitely many Fejér modes
of degree `≤ K` of the parameter, and `c:table-modes` for the unit modes: all are `≤ δN` for
large `N`, uniformly in the interval. -/
theorem cfOrb_qual_modes {u : ℕ → ℂ} (hu : Morphic.CoprimeMultiplicative u)
    (hap : Morphic.ProgressionAperiodic u) (s T KF : ℕ) (hT : 0 < T) (hKF : 1 ≤ KF)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)), ∀ r < T, ∀ lo up : ℕ,
        1 ≤ lo → up ≤ N →
        ‖∑ n ∈ (Icc lo up).filter (fun n => n % T = r),
            u n * ePhase ((cfOrbModePoly β s T (freqF j)).eval (n : ℝ))‖ ≤ δ * N ∧
        ‖∑ n ∈ (Icc lo up).filter (fun n => n % T = r),
            u n * ePhase (-(cfOrbModePoly β s T (freqF j)).eval (n : ℝ))‖ ≤ δ * N ∧
        ‖∑ n ∈ (Icc lo up).filter (fun n => n % T = r), u n‖ ≤ δ * N ∧
        (freqF j ≠ 0 → ‖∑ n ∈ (Icc lo up).filter (fun n => n % T = r),
            ePhase (dotR (freqF j) (cTermParam β s T n))‖ ≤ δ * N) := by
  -- the aperiodic modes
  have hev : ∀ᶠ N : ℕ in atTop, ∀ (j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1))
      (r : Fin T), (∀ (c : ℝ) (a b : ℕ), 1 ≤ a → b ≤ N →
        ‖∑ n ∈ (Icc a b).filter (fun n : ℕ => (n : ℤ) ≡ ((r : ℕ) : ℤ) [ZMOD ((T : ℕ) : ℤ)]),
          u n * eR ((cfOrbModePoly β s T (freqF j)).eval (n : ℝ) + c)‖ ≤ δ * N) ∧
      (∀ (c : ℝ) (a b : ℕ), 1 ≤ a → b ≤ N →
        ‖∑ n ∈ (Icc a b).filter (fun n : ℕ => (n : ℤ) ≡ ((r : ℕ) : ℤ) [ZMOD ((T : ℕ) : ℤ)]),
          u n * eR ((-(cfOrbModePoly β s T (freqF j))).eval (n : ℝ) + c)‖ ≤ δ * N) ∧
      (∀ (c : ℝ) (a b : ℕ), 1 ≤ a → b ≤ N →
        ‖∑ n ∈ (Icc a b).filter (fun n : ℕ => (n : ℤ) ≡ ((r : ℕ) : ℤ) [ZMOD ((T : ℕ) : ℤ)]),
          u n * eR ((0 : Polynomial ℝ).eval (n : ℝ) + c)‖ ≤ δ * N) := by
    simp only [Filter.eventually_all, Filter.eventually_and]
    intro j r
    exact ⟨caper_aperiodic_phase_progression hu hap _ T hT _ δ hδ,
      caper_aperiodic_phase_progression hu hap _ T hT _ δ hδ,
      caper_aperiodic_phase_progression hu hap _ T hT _ δ hδ⟩
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hev
  -- the unit modes
  obtain ⟨Km, c0, A, hKm, hc0, hc08, hmode⟩ := cterm_class_mode (β := β) s
  obtain ⟨CA, hCA, hlog⟩ := cterm_log_pow_bound A (b := c0 / 2) (by positivity) (by linarith)
  set B₁ : ℝ := ((T : ℝ) * (KF : ℝ) ^ (dimP β - 1)) ^ (8 : ℝ) with hB₁
  set B₂ : ℝ := (Km * CA / δ) ^ (2 / c0) with hB₂
  set N₁ : ℕ := ⌈max B₁ B₂⌉₊ + 2 with hN₁
  refine ⟨max (max N₁ N₂) 2, le_max_right _ _, ?_⟩
  intro N hN j r hr lo up hlo hup
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : (2 : ℝ) ≤ N := by
    have : 2 ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by linarith
  have hNB : max B₁ B₂ ≤ N := by
    have h1 : max B₁ B₂ ≤ (⌈max B₁ B₂⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈max B₁ B₂⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_right _ 2).trans hNN₁
    linarith
  obtain ⟨h1, h2, h3⟩ := hN₂ N hNN₂ j ⟨r, hr⟩
  simp only [cfOrb_filter_zmod T r hr] at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h1 0 lo up hlo hup
    simpa only [add_zero, cfOrb_eR_eq] using this
  · have := h2 0 lo up hlo hup
    simpa only [add_zero, cfOrb_eR_eq, Polynomial.eval_neg] using this
  · have := h3 0 lo up hlo hup
    simpa only [add_zero, Polynomial.eval_zero, eR, mul_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_zero] using this
  · intro hj
    have hTL : (T : ℝ) * (KF : ℝ) ^ (dimP β - 1) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      have hB : B₁ ≤ N := (le_max_left _ _).trans hNB
      calc (T : ℝ) * (KF : ℝ) ^ (dimP β - 1) =
          (((T : ℝ) * (KF : ℝ) ^ (dimP β - 1)) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hB (by norm_num)
    have hm := hmode N T KF hN2 hT hKF hTL (freqF j) hj (fun i => by
      have := cterm_freqF_abs_le j i; exact_mod_cast this) .unit lo up r
      (by exact_mod_cast hup) hr
    have e : ∑ n ∈ (Icc lo up).filter (fun n => n % T = r),
        ((ArithmeticWeight.unit.value n : ℝ) : ℂ) * ePhase (dotR (freqF j) (cTermParam β s T n)) =
        ∑ n ∈ (Icc lo up).filter (fun n => n % T = r),
          ePhase (dotR (freqF j) (cTermParam β s T n)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : n ≠ 0 := by
        have := (mem_Icc.1 (mem_filter.1 hn).1).1; omega
      simp [ArithmeticWeight.value, hn1]
    rw [e] at hm
    refine hm.trans ?_
    -- `K_m N^{1−c₀}(1 + log 2N)^A ≤ δN`
    have hl := hlog N hN2
    have hB2 : B₂ ≤ N := (le_max_right _ _).trans hNB
    have hpow : Km * CA / δ ≤ (N : ℝ) ^ (c0 / 2) := by
      calc Km * CA / δ = ((Km * CA / δ) ^ (2 / c0)) ^ (c0 / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            rw [show 2 / c0 * (c0 / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ (N : ℝ) ^ (c0 / 2) := Real.rpow_le_rpow (by positivity) hB2 (by positivity)
    have hsplit : (N : ℝ) ^ (1 - c0) * (N : ℝ) ^ (c0 / 2) * (N : ℝ) ^ (c0 / 2) = N := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      ring_nf
      exact Real.rpow_one _
    have hNc : 0 < (N : ℝ) ^ (c0 / 2) := by positivity
    calc Km * (N : ℝ) ^ (1 - c0) * (1 + Real.log (2 * N)) ^ A ≤
        Km * (N : ℝ) ^ (1 - c0) * (CA * (N : ℝ) ^ (c0 / 2)) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (Km * CA / δ) * δ * ((N : ℝ) ^ (1 - c0) * (N : ℝ) ^ (c0 / 2)) := by
          field_simp
      _ ≤ (N : ℝ) ^ (c0 / 2) * δ * ((N : ℝ) ^ (1 - c0) * (N : ℝ) ^ (c0 / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hδ.le) (by positivity)
      _ = δ * ((N : ℝ) ^ (1 - c0) * (N : ℝ) ^ (c0 / 2) * (N : ℝ) ^ (c0 / 2)) := by ring
      _ = δ * N := by rw [hsplit]

open Classical in
/-- Paper, c:finite-state-orbit (proof, qualitative part), one piece: at the fixed smoothing
level `H'`, a periodic table of the torus point (class by class the common-torus point of the
parameter), against `1_{[m₁,m₂]}u` with `|u| ≤ C_u`, is the smoothing error plus `o(N)`. -/
theorem cfOrb_piece_qual {u : ℕ → ℂ} (hu : Morphic.CoprimeMultiplicative u)
    (hap : Morphic.ProgressionAperiodic u) (s : ℕ) (hd : 2 ≤ dimP β) (hs : 1 ≤ s) (C : ℕ)
    (hC : 1 ≤ C) {Cu : ℝ} (hCu1 : 1 ≤ Cu) (hCu : ∀ n, ‖u n‖ ≤ Cu) {H' : ℝ} (hH' : 2 ≤ H')
    (T : ℕ) (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (g : (Fin (dimP β) → ℝ) → ℂ)
        (TP : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → (Fin (dimP β) → ℝ))
        (x : ℕ → Fin (dimP β) → ℝ),
      (∀ y, ‖g y‖ ≤ 1) → (∀ y (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y) →
      (∀ r < T, CTermPiecewise (fun θ => g (TP r θ)) (H' ^ C)) →
      ∀ lo up : ℕ, 1 ≤ lo → up ≤ N →
      (∀ n ∈ Icc lo up, ∃ z : Fin (dimP β) → ℤ,
        x n = TP (n % T) (cTermParam β s T n) + fun k => (z k : ℝ)) →
      ∀ m₁ m₂ : ℕ,
        ‖∑ n ∈ Icc lo up, (if n ∈ Icc m₁ m₂ then u n * g (x n) else 0)‖ ≤
          2 * cfOrbCH (Fintype.card (Fin s × Fin (dimP β - 1))) * (H' ^ (6 * C))⁻¹ * Cu *
              ((Icc lo up).card : ℝ) +
            T * ((10 * ((((cfOrbK H' C (Fintype.card (Fin s × Fin (dimP β - 1))) : ℝ) + 1) ^ 2) ^
              Fintype.card (Fin s × Fin (dimP β - 1))) + 1) * (Cu * (δ * N))) := by
  set m := Fintype.card (Fin s × Fin (dimP β - 1)) with hmdef
  have hm : 1 ≤ m := by
    rw [hmdef, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.one_le_iff_ne_zero.2 (by
      have : 1 ≤ dimP β - 1 := by omega
      positivity)
  set KF := cfOrbK H' C m with hKF
  have hKF1 : 1 ≤ KF := by
    have h1 : (1 : ℝ) ≤ H' ^ (20 * C + m) := one_le_pow₀ (by linarith)
    have h2 : H' ^ (20 * C + m) ≤ KF := Nat.le_ceil _
    exact_mod_cast h1.trans h2
  obtain ⟨N₀, hN₀2, hmodes⟩ := cfOrb_qual_modes (β := β) hu hap s T KF hT hKF1 hδ
  refine ⟨N₀, hN₀2, ?_⟩
  intro N hN g TP x hg1 hper hpw lo up hlo hup hx m₁ m₂
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set M : ℝ := Cu * (δ * N) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hδM : δ * N ≤ M := le_mul_of_one_le_left (by positivity) hCu1
  have hmaps : ∀ n ∈ Icc lo up, n % T ∈ range T := fun n _ => mem_range.2 (Nat.mod_lt _ hT)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  have hr : ∀ r ∈ range T,
      ‖∑ n ∈ (Icc lo up).filter (fun n => n % T = r),
          (if n ∈ Icc m₁ m₂ then u n * g (x n) else 0)‖ ≤
        2 * cfOrbCH m * (H' ^ (6 * C))⁻¹ * Cu *
            (((Icc lo up).filter (fun n => n % T = r)).card : ℝ) +
          (10 * ((((KF : ℝ) + 1) ^ 2) ^ m) + 1) * M := by
    intro r hrT
    have hr' : r < T := mem_range.1 hrT
    set I := (Icc lo up).filter (fun n => n % T = r) with hIdef
    set W : ℕ → ℂ := fun n => if n ∈ Icc m₁ m₂ then u n else 0 with hWdef
    have hW : ∀ n, ‖W n‖ ≤ Cu := by
      intro n; simp only [hWdef]; split_ifs
      · exact hCu n
      · simp; linarith
    have hI' : I.filter (fun n => n ∈ Icc m₁ m₂) =
        (Icc (max lo m₁) (min up m₂)).filter (fun n => n % T = r) := by
      ext n; simp only [hIdef, mem_filter, mem_Icc]; omega
    have hsumW : ∀ φ : ℕ → ℂ, ∑ n ∈ I, W n * φ n =
        ∑ n ∈ (Icc (max lo m₁) (min up m₂)).filter (fun n => n % T = r), u n * φ n := by
      intro φ
      rw [← hI', Finset.sum_filter (s := I) (p := fun n => n ∈ Icc m₁ m₂)]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hWdef]; split_ifs <;> simp
    have hlo' : 1 ≤ max lo m₁ := le_max_of_le_left hlo
    have hup' : min up m₂ ≤ N := (min_le_left _ _).trans hup
    have hmW : ∀ j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1), freqF j ≠ 0 →
        ‖∑ n ∈ I, W n * ePhase (dotR (freqF j) (cTermParam β s T n))‖ ≤ M := by
      intro j _
      rw [hsumW]
      simp_rw [cfOrb_param_phase]
      exact (hmodes N hN j r hr' _ _ hlo' hup').1.trans hδM
    have hmWc : ∀ j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1), freqF j ≠ 0 →
        ‖∑ n ∈ I, conj (W n) * ePhase (dotR (freqF j) (cTermParam β s T n))‖ ≤ M := by
      intro j _
      have e : ∑ n ∈ I, conj (W n) * ePhase (dotR (freqF j) (cTermParam β s T n)) =
          conj (∑ n ∈ I, W n * ePhase (-(cfOrbModePoly β s T (freqF j)).eval (n : ℝ))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, ePhase_conj, neg_neg, cfOrb_param_phase]
      rw [e, Complex.norm_conj, hsumW]
      exact (hmodes N hN j r hr' _ _ hlo' hup').2.1.trans hδM
    have hm1 : ∀ j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1), freqF j ≠ 0 →
        ‖∑ n ∈ I, (((fun _ : ℕ => Cu) n : ℝ) : ℂ) *
          ePhase (dotR (freqF j) (cTermParam β s T n))‖ ≤ M := by
      intro j hj
      rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left ((hmodes N hN j r hr' lo up hlo hup).2.2.2 hj)
        (by linarith)
    have hsm := cfOrb_class_smooth_complex hH' C hC hm (fun θ => hg1 (TP r θ)) (hpw r hr') I W (fun _ => Cu) hW
      (cTermParam β s T) (fun n => cterm_param_mem_cube s T n) hM0 hmW hmWc hm1
    rw [Finset.sum_const, nsmul_eq_mul] at hsm
    have hfg : ∑ n ∈ I, (if n ∈ Icc m₁ m₂ then u n * g (x n) else 0) =
        ∑ n ∈ I, W n * (fun θ => g (TP r θ)) (cTermParam β s T n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 := mem_filter.1 hn
      obtain ⟨z, hz⟩ := hx n hn1.1
      simp only [hWdef]
      split_ifs
      · rw [hz, hper, hn1.2]
      · simp
    rw [hfg]
    have hhaar : ‖cTermHaar (fun θ => g (TP r θ)) * ∑ n ∈ I, W n‖ ≤ M := by
      rw [norm_mul]
      have h1 : ‖∑ n ∈ I, W n‖ ≤ δ * N := by
        have := hsumW (fun _ => 1)
        simp only [mul_one] at this
        rw [this]
        exact (hmodes N hN (fun _ => (0, 0)) r hr' _ _ hlo' hup').2.2.1
      exact (mul_le_of_le_one_left (norm_nonneg _) (cfOrb_haar_norm_le fun θ => hg1 _)).trans
        (h1.trans hδM)
    have hnorm := norm_sub_norm_le (∑ n ∈ I, W n * (fun θ => g (TP r θ)) (cTermParam β s T n))
      (cTermHaar (fun θ => g (TP r θ)) * ∑ n ∈ I, W n)
    have e2 : 2 * cfOrbCH m * (H' ^ (6 * C))⁻¹ * Cu * (I.card : ℝ) =
        2 * (cfOrbCH m * (H' ^ (6 * C))⁻¹ * (I.card * Cu)) := by ring
    rw [e2]
    nlinarith [hsm, hhaar, hnorm]
  refine (sum_le_sum hr).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hc : ∑ r ∈ range T, (((Icc lo up).filter (fun n => n % T = r)).card : ℝ) =
      ((Icc lo up).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun n => n % T) (t := range T)
      (fun n _ => mem_range.2 (Nat.mod_lt _ hT))]
    push_cast
    rfl
  rw [hc]

end GelfondSarnak.PisotNumeration
