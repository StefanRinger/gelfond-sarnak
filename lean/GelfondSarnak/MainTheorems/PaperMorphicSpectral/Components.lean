import GelfondSarnak.Morphic.Master

/-!
# The return components of the decorated system

Closing statements for the first part of Appendix `app:morphic`: the component that carries an
ergodic measure, the frequencies in its tiles, and the return data of this component.

* `dominantComponent` (`d:dominant-component`), `boundedComponents` (`d:bounded-components`);
* `tileFrequencies` (`d:tile-frequencies`, `d:positive-tile`), with the explicit constant `ℓ_a` of
  the normalized left Perron row;
* `tileCentres` (`d:tile-centres`, `d:rational-primes`);
* `returnSpace_classes` (`d:return-space`), `prefixGraphs` (`d:prefix-graphs`),
  `neutralDiameters` (`d:neutral-diameters`).

A decorated system is given by a nonerasing presentation `D` whose alphabet is closed under
occurrences and whose output letters are the slots (`MorphicPresentation.Decorated`). The
statements are for its one-sided orbit closure; restriction to nonnegative coordinates identifies
the invariant probabilities of the two-sided and of the one-sided system. The tile `U_m(a)` is
`D.tile m a`, a letter is active for `a₀` when it lies in the component of `a₀`, and
`D.letterMass ν c` is the mass of the slots of the letter `c`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.MorphicSpectral

open Filter Topology MeasureTheory GelfondSarnak.Morphic GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal

/-- The Perron value of the component of `a₀` exists, exceeds one, and is a simple eigenvalue. -/
theorem returnPerronSimple : ReturnPerronSimple :=
  returnPerronSimple_of perronPositive_holds dominantDescendantGrowth_of

/-- `d:tile-frequencies`, second sentence: a decorated system has only finitely many ergodic
invariant probabilities. -/
theorem finitelyManyErgodicDecorated : FinitelyManyErgodicDecorated :=
  finitelyManyErgodicDecorated_of tileFrequencies_of boundedComponents_of

/-- `d:rational-primes`: for an ergodic invariant probability of a decorated system only finitely
many primes divide the orders of the root-of-unity eigenvalues. -/
theorem rationalPrimesDecorated : RationalPrimesDecorated :=
  rationalPrimesDecorated_of boundedComponents_of (recurrentCopies_of tileFrequencies_of)

section Tiles

open MorphicPresentation

variable (D : MorphicPresentation)

/-- `Λ` is the Perron value of the component of `a₀`: the block of the incidence matrix on the
letters of this component has a positive right eigenvector for `Λ`. -/
def PerronValue (a₀ : D.Letter) (Λ : ℝ) : Prop :=
  ∃ r : D.Letter → ℝ, (∀ c, D.Active a₀ c → 0 < r c) ∧ (∀ c, ¬ D.Active a₀ c → r c = 0) ∧
    ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b

variable {D}

/-- A letter that occurs in its own image and has bounded tiles is fixed by the substitution. -/
theorem subst_eq_singleton_of_not_growing (hne : D.Nonerasing) {a : D.Letter}
    (ha : a ∈ D.subst a) (hgr : ¬ D.Growing a) : D.subst a = [a] := by
  obtain ⟨v, w, hvw⟩ := List.append_of_mem ha
  by_contra hno
  have hlen : 1 ≤ v.length + w.length := by
    rcases Nat.eq_zero_or_pos (v.length + w.length) with h | h
    · have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
      have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
      exact absurd (by rw [hvw, hv, hw]; rfl) hno
    · exact h
  have hpos : ∀ m c, 1 ≤ (D.tile m c).length := fun m c =>
    List.length_pos_of_ne_nil (D.tile_ne_nil hne m c)
  have hflat : ∀ (m : ℕ) (l : List D.Letter), l.length ≤ (l.flatMap (D.tile m)).length := by
    intro m l
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := hpos m b
      omega
  have hstep : ∀ m, (D.tile m a).length + 1 ≤ (D.tile (m + 1) a).length := by
    intro m
    have h1 : D.tile (m + 1) a = (D.subst a).flatMap (D.tile m) := by
      rw [D.tile_add m 1 a, letterIter_one]
    rw [h1, hvw, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
    have h2 := hflat m v
    have h3 := hflat m w
    omega
  have hgrow : ∀ m, m ≤ (D.tile m a).length := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => have := hstep m; omega
  refine hgr ?_
  rintro ⟨B, hB⟩
  have := hB ⟨B + 1, rfl⟩
  have := hgrow (B + 1)
  simp only at *
  omega

/-- Growth of the tiles at least at the rate of the Perron value. -/
theorem exists_pow_le_tileLen (hne : D.Nonerasing) {c : D.Letter} (hc : D.Active c c) {Λ : ℝ}
    (h : PerronValue D c Λ) : ∃ κ : ℝ, 0 < κ ∧ ∀ m, κ * Λ ^ m ≤ (D.tileLen m c : ℝ) := by
  obtain ⟨r, hr, hr0, heig⟩ := h
  have hr_nonneg : ∀ x, 0 ≤ r x := fun x => by
    by_cases hx : D.Active c x
    · exact (hr x hx).le
    · exact (hr0 x hx).ge
  set R := ∑ x, r x with hRdef
  have hRle : ∀ x, r x ≤ R := fun x =>
    Finset.single_le_sum (f := r) (fun y _ => hr_nonneg y) (Finset.mem_univ x)
  have hR : 0 < R := lt_of_lt_of_le (hr c hc) (hRle c)
  refine ⟨r c / R, div_pos (hr c hc) hR, fun m => ?_⟩
  have h1 := D.iterWeight_active hr0 heig m c hc
  have h2 : D.iterWeight r m c ≤ R * (D.letterIter m c).length := by
    unfold iterWeight
    have : ∀ l : List D.Letter, (l.map r).sum ≤ R * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        have := hRle b
        linarith
    exact this _
  have h3 : ((D.letterIter m c).length : ℝ) ≤ (D.tile m c).length := by
    exact_mod_cast D.length_letterIter_le_tile hne m c
  have h4 : (D.tileLen m c : ℝ) = (D.tile m c).length := by simp [tileLen]
  rw [h4, div_mul_eq_mul_div, div_le_iff₀ hR]
  nlinarith

/-- `d:dominant-component`. Let `a₀` be a letter of positive slot mass whose strict predecessors
have mass zero. Then its component is recurrent and has a Perron value `Λ ≥ 1`, which is strictly
larger than the Perron values of all recurrent strict descendants. If `Λ = 1`, the component is the
single letter `a₀`, and `a₀` is mapped to itself. -/
theorem dominantComponent (hD : D.Decorated) (ν : Measure D.OrbitClosure)
    [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν) (a₀ : D.Letter)
    (hmass : 0 < D.letterMass ν a₀) (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) :
    D.Active a₀ a₀ ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ PerronValue D a₀ Λ ∧
      (∀ c, D.StrictPred a₀ c → D.Active c c → ∀ Λ' : ℝ, PerronValue D c Λ' → Λ' < Λ) ∧
      (Λ = 1 → D.subst a₀ = [a₀] ∧ ∀ c, D.Active a₀ c → c = a₀) := by
  have hT := hν.toMeasurePreserving
  have ha₀ := D.active_self_of_mass hD ν hT (D.ae_noPred ν hT a₀ hpred) hmass
  have hself : a₀ ∈ D.subst a₀ := (D.reaches_iff_mem_subst hD.2.1).mp ha₀.1
  refine ⟨ha₀, ?_⟩
  by_cases hgr : D.Growing a₀
  · obtain ⟨Λ, ⟨hΛ, r, hr, hr0, heig⟩, -⟩ :=
      returnPerronSimple D hD ν inferInstance hν a₀ hgr hmass hpred
    refine ⟨Λ, hΛ.le, ⟨r, hr, hr0, heig⟩, fun c hc hcc Λ' hΛ' => ?_, fun h => absurd h hΛ.ne'⟩
    obtain ⟨κ, hκ, hlow⟩ := exists_pow_le_tileLen hD.1 hcc hΛ'
    have hlim := dominantDescendantGrowth_of D hD ν inferInstance hν a₀ hgr hmass hpred Λ r hr hr0
      heig c hc.1 hc.2
    have hΛ0 : 0 < Λ := by linarith
    by_contra hle
    push Not at hle
    have hge : ∀ m, κ ≤ (D.tileLen m c : ℝ) / Λ ^ m := fun m => by
      rw [le_div_iff₀ (pow_pos hΛ0 m)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ0.le hle m) hκ.le).trans (hlow m)
    exact absurd (ge_of_tendsto' hlim hge) (not_le.mpr hκ)
  · have hfix := subst_eq_singleton_of_not_growing hD.1 hself hgr
    have hreach : ∀ c, D.Reaches a₀ c → c = a₀ := fun c hc => by
      have := (D.reaches_iff_mem_subst hD.2.1).mp hc
      rw [hfix] at this
      simpa using this
    classical
    refine ⟨1, le_rfl, ⟨fun c => if c = a₀ then 1 else 0, fun c hc => ?_, fun c hc => ?_,
      fun b hb => ?_⟩, fun c hc => absurd (hreach c hc.1 ▸ ha₀.1) hc.2,
      fun _ => ⟨hfix, fun c hc => hreach c hc.1⟩⟩
    · simp [hreach c hc.1]
    · have hne : c ≠ a₀ := by
        rintro rfl
        exact hc ha₀
      simp [hne]
    · obtain rfl := hreach b hb.1
      simp [incidence, hfix]

/-- A word whose first letter satisfies `Q` has a positive number of windows with `Q`. -/
theorem one_le_windowCount (Q : (Fin 1 → ℂ) → Prop) {U : List ℂ} (hU : 0 < U.length)
    (h : Q (window 1 U 0)) : 1 ≤ windowCount 1 Q U := by
  classical
  unfold windowCount
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, h⟩

/-- Every active letter of a dominant component satisfies the hypotheses on `a₀`. -/
theorem active_dominant (hD : D.Decorated) (ν : Measure D.OrbitClosure)
    [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν) {a₀ : D.Letter} (hgr : D.Growing a₀)
    (hmass : 0 < D.letterMass ν a₀) (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0)
    {Λ : ℝ} (hΛ : D.ComponentPerron a₀ Λ) {b : D.Letter} (hb : D.Active a₀ b) :
    D.Growing b ∧ 0 < D.letterMass ν b ∧ ∀ c, D.StrictPred c b → D.letterMass ν c = 0 := by
  classical
  have hT := hν.toMeasurePreserving
  have ha₀ := D.active_self_of_mass hD ν hT (D.ae_noPred ν hT a₀ hpred) hmass
  refine ⟨D.growing_of_reaches hb.2 hgr, ?_, fun c hc => hpred c
    ⟨D.reaches_trans hc.1 hb.2, fun h => hc.2 (D.reaches_trans hb.2 h)⟩⟩
  obtain ⟨C, hC, hcount⟩ := positive_tile_count D hD ν hν a₀ hgr hmass hpred Λ hΛ
  have hout : 0 < (D.out b).length := List.length_pos_of_ne_nil (hD.1.2 b)
  have h1 := hcount 0 b hb 1 le_rfl fun v => v 0 ∈ D.out b
  have h2 : 1 ≤ windowCount 1 (fun v => v 0 ∈ D.out b) (D.tile 0 b) := by
    refine one_le_windowCount _ ?_ ?_
    · rw [D.tile_zero]
      exact hout
    · simp only [window, D.tile_zero, Fin.val_zero, zero_add]
      rw [List.getD_eq_getElem _ _ hout]
      exact List.getElem_mem _
  have h3 : (1 : ℝ) ≤ windowCount 1 (fun v => v 0 ∈ D.out b) (D.tile 0 b) := by exact_mod_cast h2
  have h4 : 0 < ν.real (D.windowEvent 1 fun v => v 0 ∈ D.out b) := by
    by_contra h
    push Not at h
    rw [pow_zero, mul_one] at h1
    nlinarith
  exact (ENNReal.toReal_pos_iff.mp h4).1

/-- Counts of an active letter along the left Perron row of the active block. -/
theorem sum_leftPerron_count {a₀ : D.Letter} {Λ : ℝ} {ℓ : D.Letter → ℝ}
    (h0 : ∀ c, ¬ D.Active a₀ c → ℓ c = 0)
    (heig : ∀ c, D.Active a₀ c → ∑ b, ℓ b * (D.incidence b c : ℝ) = Λ * ℓ c) (k : ℕ) :
    ∀ a, D.Active a₀ a → ∑ b, ℓ b * ((D.letterIter k b).count a : ℝ) = Λ ^ k * ℓ a := by
  induction k with
  | zero =>
    intro a _
    have : ∀ b, ℓ b * ((D.letterIter 0 b).count a : ℝ) = if b = a then ℓ b else 0 := fun b => by
      by_cases h : b = a <;> simp [letterIter, h]
    simp [this]
  | succ k ih =>
    intro a ha
    have hcount : ∀ b, ((D.letterIter (k + 1) b).count a : ℝ) =
        ∑ c, ((D.letterIter k b).count c : ℝ) * (D.incidence c a : ℝ) := by
      intro b
      rw [letterIter_succ', List.count_flatMap]
      have := sum_map_eq_sum_count_real D (D.letterIter k b)
        (fun c => ((D.subst c).count a : ℝ))
      rw [Nat.cast_list_sum, List.map_map]
      simpa [incidence, Function.comp_def] using this
    calc ∑ b, ℓ b * ((D.letterIter (k + 1) b).count a : ℝ)
        = ∑ c, (∑ b, ℓ b * ((D.letterIter k b).count c : ℝ)) * (D.incidence c a : ℝ) := by
          simp_rw [hcount, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ c, Λ ^ k * ℓ c * (D.incidence c a : ℝ) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : D.Active a₀ c
          · rw [ih c hc]
          · -- a letter outside the component that is reached from it does not reach `a`
            rw [h0 c hc, mul_zero, zero_mul]
            by_cases hca : (D.incidence c a : ℝ) = 0
            · rw [hca, mul_zero]
            have hreach : D.Reaches c a₀ := by
              have hmem : a ∈ D.subst c := by
                by_contra hno
                exact hca (by simp [incidence, List.count_eq_zero_of_not_mem hno])
              exact D.reaches_trans (D.reaches_of_mem_subst hmem) ha.2
            rw [Finset.sum_eq_zero fun b _ => ?_, zero_mul]
            by_cases hb : D.Active a₀ b
            · by_cases hcb : c ∈ D.letterIter k b
              · refine absurd ⟨?_, hreach⟩ hc
                rcases Nat.eq_zero_or_pos k with rfl | hk
                · rw [mem_letterIter_zero] at hcb
                  exact hcb ▸ hb.1
                · exact D.reaches_trans hb.1 ⟨k, hk, hcb⟩
              · rw [List.count_eq_zero_of_not_mem hcb, Nat.cast_zero, mul_zero]
            · rw [h0 b hb, zero_mul]
      _ = Λ ^ (k + 1) * ℓ a := by
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, heig a ha, pow_succ]
          ring

/-- `d:tile-frequencies` (`d:positive-tile`). For the component of `a₀` let `Λ > 1` be the Perron
value, `r` the right Perron column with `Λ^{-m} L_m(a) → r_a`, and `ℓ` the left Perron row with
`ℓ r = 1`. The sum of a function `f` of `K` coordinates over the windows inside `U_m(a)`, divided
by `L_m(a)`, tends to `∫ f dν`, uniformly in the active letters `a`. For `f ≥ 0` and every `m`,
`∫ f dν ≥ ℓ_a Λ^{-m} S(f, U_m(a))`; the constant depends neither on `K` nor on `f`. The finiteness
of the set of ergodic probabilities is `finitelyManyErgodicDecorated`. -/
theorem tileFrequencies_component (hD : D.Decorated) (ν : Measure D.OrbitClosure)
    [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν) (a₀ : D.Letter) (hgr : D.Growing a₀)
    (hmass : 0 < D.letterMass ν a₀) (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) :
    ∃ (Λ : ℝ) (r ℓ : D.Letter → ℝ), 1 < Λ ∧
      (∀ c, D.Active a₀ c → 0 < r c ∧ 0 < ℓ c) ∧ (∀ c, ¬ D.Active a₀ c → r c = 0 ∧ ℓ c = 0) ∧
      (∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b) ∧
      (∀ c, D.Active a₀ c → ∑ b, ℓ b * (D.incidence b c : ℝ) = Λ * ℓ c) ∧
      (∀ a, D.Active a₀ a →
        Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) ∧
      ∑ a, ℓ a * r a = 1 ∧
      (∀ (K : ℕ) (f : (Fin K → ℂ) → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m in atTop, ∀ a, D.Active a₀ a →
        |windowSum K f (D.tile m a) / (D.tile m a).length -
          ∫ x, f (fun i : Fin K => x.1 i) ∂ν| ≤ ε) ∧
      ∀ (m : ℕ) (a : D.Letter), D.Active a₀ a → ∀ K : ℕ, 1 ≤ K → ∀ f : (Fin K → ℂ) → ℝ,
        (∀ v, 0 ≤ f v) → ℓ a * (Λ ^ m)⁻¹ * windowSum K f (D.tile m a) ≤
          ∫ x, f (fun i : Fin K => x.1 i) ∂ν := by
  classical
  have hT := hν.toMeasurePreserving
  have ha₀ := D.active_self_of_mass hD ν hT (D.ae_noPred ν hT a₀ hpred) hmass
  obtain ⟨Λ, r', ℓ', P⟩ := D.exists_perronData perronPositive_holds hD.2.1 ha₀
  have hr' : ∀ c, D.Active a₀ c → 0 < r' c := fun c hc => P.r_pos c (D.blk_eq_zero_iff.mpr hc)
  have hr0' : ∀ c, ¬ D.Active a₀ c → r' c = 0 := fun c hc =>
    P.r_off c fun h => hc (D.blk_eq_zero_iff.mp h)
  have hl' : ∀ c, D.Active a₀ c → 0 < ℓ' c := fun c hc => P.l_pos c (D.blk_eq_zero_iff.mpr hc)
  have hl0' : ∀ c, ¬ D.Active a₀ c → ℓ' c = 0 := fun c hc =>
    P.l_off c fun h => hc (D.blk_eq_zero_iff.mp h)
  have heig' : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r' c = Λ * r' b :=
    fun b hb => D.perron_row P hb
  have hleig' : ∀ c, D.Active a₀ c → ∑ b, ℓ' b * (D.incidence b c : ℝ) = Λ * ℓ' c := by
    intro c hc
    rw [← P.l_eig c (D.blk_eq_zero_iff.mpr hc)]
    refine Finset.sum_congr rfl fun b _ => ?_
    change _ = ℓ' b * D.incReachR a₀ b c
    by_cases hb : D.Active a₀ b
    · rw [D.incReachR_of_reaches hb.1]
      rfl
    · rw [hl0' b hb, zero_mul, zero_mul]
  have hΛ1 : 1 < Λ := D.one_lt_of_growing hD.1 ha₀ hgr P fun e he => by
    obtain ⟨hre, hnr⟩ := D.blk_eq_one_iff.mp he
    exact dominantDescendantGrowth_of D hD ν inferInstance hν a₀ hgr hmass hpred Λ r' hr' hr0'
      heig' e hre hnr
  have hΛ0 : 0 < Λ := by linarith
  have hCP : D.ComponentPerron a₀ Λ := ⟨hΛ1, r', hr', hr0', heig'⟩
  obtain ⟨κ, hκ, hlim⟩ := tendsto_tileLen_div_pow D hD ν hν a₀ hgr hmass hpred Λ r' hΛ1 hr' hr0'
    heig'
  -- normalization `ℓ r = 1`
  set S := ∑ a, ℓ' a * (κ * r' a) with hS
  have hSpos : 0 < S := by
    refine Finset.sum_pos' (fun a _ => ?_) ⟨a₀, Finset.mem_univ _, ?_⟩
    · by_cases h : D.Active a₀ a
      · exact (mul_pos (hl' a h) (mul_pos hκ (hr' a h))).le
      · rw [hl0' a h, zero_mul]
    · exact mul_pos (hl' a₀ ha₀) (mul_pos hκ (hr' a₀ ha₀))
  set r : D.Letter → ℝ := fun a => κ * r' a with hr
  set ℓ : D.Letter → ℝ := fun a => S⁻¹ * ℓ' a with hℓ
  have hl0 : ∀ c, ¬ D.Active a₀ c → ℓ c = 0 := fun c hc => by simp [hℓ, hl0' c hc]
  have hlpos : ∀ c, D.Active a₀ c → 0 < ℓ c := fun c hc => mul_pos (inv_pos.mpr hSpos) (hl' c hc)
  have hleig : ∀ c, D.Active a₀ c → ∑ b, ℓ b * (D.incidence b c : ℝ) = Λ * ℓ c := by
    intro c hc
    simp only [hℓ, mul_assoc]
    rw [← Finset.mul_sum, hleig' c hc]
    ring
  have hnorm : ∑ a, ℓ a * r a = 1 := by
    simp only [hℓ, hr, mul_assoc]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hSpos.ne'
  have hfreq : ∀ a, D.Active a₀ a → ∀ (K : ℕ) (w : Fin K → ℂ),
      Tendsto (fun m => (MorphicPresentation.wordCount w (D.tile m a) : ℝ) /
        (D.tile m a).length) atTop (𝓝 (ν.real (D.cyl K w))) := by
    intro a ha K w
    obtain ⟨h1, h2, h3⟩ := active_dominant hD ν hν hgr hmass hpred hCP ha
    exact tileFrequencies_of D hD ν hν a h1 h2 h3 K w
  have hcount : ∀ a, D.Active a₀ a → ∀ (K : ℕ) (Q : (Fin K → ℂ) → Prop),
      Tendsto (fun m => (windowCount K Q (D.tile m a) : ℝ) / (D.tile m a).length) atTop
        (𝓝 (ν.real (D.windowEvent K Q))) := fun a ha K Q =>
    tendsto_windowCount D ν (fun m => D.tile m a)
      (fun m v hv => D.mem_outputAlphabet_of_mem_tile m a hv) K (hfreq a ha K) Q
  -- (d:positive-eq) for window events
  have hpos : ∀ (m : ℕ) (a : D.Letter), D.Active a₀ a → ∀ K : ℕ, 1 ≤ K →
      ∀ Q : (Fin K → ℂ) → Prop,
        ℓ a * (Λ ^ m)⁻¹ * (windowCount K Q (D.tile m a) : ℝ) ≤ ν.real (D.windowEvent K Q) := by
    intro m a ha K hK Q
    set W := (windowCount K Q (D.tile m a) : ℝ) with hW
    have hlim2 : Tendsto (fun k => ∑ b, ℓ b *
        ((windowCount K Q (D.tile (m + k) b) : ℝ) / (D.tile (m + k) b).length *
          (((D.tile (m + k) b).length : ℝ) / Λ ^ (m + k)))) atTop
        (𝓝 (∑ b, ℓ b * (ν.real (D.windowEvent K Q) * r b))) := by
      refine tendsto_finsetSum _ fun b _ => ?_
      by_cases hb : D.Active a₀ b
      · have hshift : Tendsto (fun k => m + k) atTop atTop :=
          tendsto_atTop_mono (fun k => Nat.le_add_left k m) tendsto_id
        exact (((hcount b hb K Q).mul (hlim b hb)).comp hshift).const_mul _
      · simp only [hl0 b hb, zero_mul]
        exact tendsto_const_nhds
    have hval : ∑ b, ℓ b * (ν.real (D.windowEvent K Q) * r b) = ν.real (D.windowEvent K Q) := by
      calc ∑ b, ℓ b * (ν.real (D.windowEvent K Q) * r b)
          = ν.real (D.windowEvent K Q) * ∑ b, ℓ b * r b := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by rw [hnorm, mul_one]
    rw [hval] at hlim2
    refine ge_of_tendsto' hlim2 fun k => ?_
    have hΛk : 0 < Λ ^ (m + k) := pow_pos hΛ0 _
    have hterm : ∀ b, ℓ b * ((D.letterIter k b).count a : ℝ) * W * (Λ ^ (m + k))⁻¹ ≤ ℓ b *
        ((windowCount K Q (D.tile (m + k) b) : ℝ) / (D.tile (m + k) b).length *
          (((D.tile (m + k) b).length : ℝ) / Λ ^ (m + k))) := by
      intro b
      by_cases hb : D.Active a₀ b
      · have hL : (0 : ℝ) < (D.tile (m + k) b).length := by
          exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hD.1 _ b)
        have h1 : ((D.letterIter k b).count a : ℝ) * W ≤ windowCount K Q (D.tile (m + k) b) := by
          rw [hW, D.tile_add m k b]
          exact_mod_cast windowCount_flatMap_ge K hK Q (D.tile m) a _ le_rfl _
        rw [div_mul_div_cancel₀ hL.ne', mul_assoc (ℓ b), mul_assoc (ℓ b), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hΛk.le)) (hlpos b hb).le
      · simp [hl0 b hb]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun b _ => hterm b)
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_leftPerron_count hl0 hleig k a ha, pow_add]
    field_simp
  refine ⟨Λ, r, ℓ, hΛ1, fun c hc => ⟨mul_pos hκ (hr' c hc), hlpos c hc⟩,
    fun c hc => ⟨by simp [hr, hr0' c hc], hl0 c hc⟩, fun b hb => ?_, hleig, hlim, hnorm,
    fun K f ε hε => ?_, fun m a ha K hK f hf => ?_⟩
  · simp only [hr]
    rw [← mul_left_comm, ← heig' b hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  · have hone : ∀ a, D.Active a₀ a → ∀ᶠ m in atTop,
        |windowSum K f (D.tile m a) / (D.tile m a).length -
          ∫ x, f (fun i : Fin K => x.1 i) ∂ν| ≤ ε := by
      intro a ha
      have hsum : Tendsto (fun m => windowSum K f (D.tile m a) / (D.tile m a).length) atTop
          (𝓝 (∫ x, f (fun i : Fin K => x.1 i) ∂ν)) := by
        rw [MorphicPresentation.integral_window_eq_sum]
        have : ∀ m, windowSum K f (D.tile m a) / (D.tile m a).length =
            ∑ w ∈ Fintype.piFinset (fun _ : Fin K => D.outputAlphabet),
              f w * ((windowCount K (fun v => v = w) (D.tile m a) : ℝ) /
                (D.tile m a).length) := fun m => by
          rw [windowSum_eq_sum K f D.outputAlphabet (D.tile m a)
            (fun v hv => D.mem_outputAlphabet_of_mem_tile m a hv), Finset.sum_div]
          exact Finset.sum_congr rfl fun w _ => by ring
        simp_rw [this]
        exact tendsto_finsetSum _ fun w _ => (hcount a ha K _).const_mul _
      filter_upwards [(Metric.tendsto_nhds.mp hsum) ε hε] with m hm
      exact (Real.dist_eq _ _ ▸ hm).le
    refine eventually_all.mpr fun a => ?_
    by_cases ha : D.Active a₀ a
    · exact (hone a ha).mono fun m hm _ => hm
    · exact Eventually.of_forall fun m h => absurd h ha
  · rw [windowSum_eq_sum K f D.outputAlphabet (D.tile m a)
      (fun v hv => D.mem_outputAlphabet_of_mem_tile m a hv),
      MorphicPresentation.integral_window_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have := mul_le_mul_of_nonneg_left (hpos m a ha K hK fun v => v = w) (hf w)
    linarith

/-- `d:tile-frequencies`, both assertions: `finitelyManyErgodicDecorated` and
`tileFrequencies_component`. -/
theorem tileFrequencies (hD : D.Decorated) :
    (∃ S : Set (Measure D.OrbitClosure), S.Finite ∧
      ∀ μ : Measure D.OrbitClosure, IsProbabilityMeasure μ → Ergodic D.orbitShift μ → μ ∈ S) ∧
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
      ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
      (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
      ∃ (Λ : ℝ) (r ℓ : D.Letter → ℝ), 1 < Λ ∧
        (∀ c, D.Active a₀ c → 0 < r c ∧ 0 < ℓ c) ∧ (∀ c, ¬ D.Active a₀ c → r c = 0 ∧ ℓ c = 0) ∧
        (∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b) ∧
        (∀ c, D.Active a₀ c → ∑ b, ℓ b * (D.incidence b c : ℝ) = Λ * ℓ c) ∧
        (∀ a, D.Active a₀ a →
          Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) ∧
        ∑ a, ℓ a * r a = 1 ∧
        (∀ (K : ℕ) (f : (Fin K → ℂ) → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m in atTop, ∀ a, D.Active a₀ a →
          |windowSum K f (D.tile m a) / (D.tile m a).length -
            ∫ x, f (fun i : Fin K => x.1 i) ∂ν| ≤ ε) ∧
        ∀ (m : ℕ) (a : D.Letter), D.Active a₀ a → ∀ K : ℕ, 1 ≤ K → ∀ f : (Fin K → ℂ) → ℝ,
          (∀ v, 0 ≤ f v) → ℓ a * (Λ ^ m)⁻¹ * windowSum K f (D.tile m a) ≤
            ∫ x, f (fun i : Fin K => x.1 i) ∂ν :=
  ⟨finitelyManyErgodicDecorated D hD, fun ν _ hν a₀ hgr hmass hpred =>
    tileFrequencies_component hD ν hν a₀ hgr hmass hpred⟩

/-- `d:bounded-components`. An ergodic probability that gives positive mass to a growing letter has
a component as in `dominantComponent` with Perron value `Λ > 1`. All other ergodic probabilities
belong to one finite list, and each of them is carried by a periodic orbit. -/
theorem boundedComponents (hD : D.Decorated) :
    (∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
      ∀ g, D.Growing g → 0 < D.letterMass ν g →
        ∃ a₀, 0 < D.letterMass ν a₀ ∧ (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) ∧
          ∃ Λ : ℝ, D.ComponentPerron a₀ Λ) ∧
    ∃ S : Set (Measure D.OrbitClosure), S.Finite ∧
      ∀ ν : Measure D.OrbitClosure, IsProbabilityMeasure ν → Ergodic D.orbitShift ν →
        (∀ g, D.Growing g → D.letterMass ν g = 0) →
          ν ∈ S ∧ ∃ p : ℕ, 1 ≤ p ∧ ∀ᵐ x ∂ν, D.orbitShift^[p] x = x := by
  refine ⟨fun ν _ hν g hg hm => ?_, boundedComponents_of D hD⟩
  obtain ⟨a₀, hgr, hmass, hpred⟩ := exists_dominant_letter D ν hg hm
  obtain ⟨Λ, hΛ, -⟩ := returnPerronSimple D hD ν inferInstance hν a₀ hgr hmass hpred
  exact ⟨a₀, hmass, hpred, Λ, hΛ⟩

/-- `d:tile-centres` (`d:rational-primes`). Let `c₋ Λ^m` be a lower bound for the lengths of the
active `m`-tiles. The probability that the origin does not lie in a complete active `m`-tile with
at least `⌊γΛ^m⌋` slots on either side has upper limit at most `2γ / c₋`. For an ergodic
probability only finitely many primes divide the orders of its root-of-unity eigenvalues. -/
theorem tileCentres (hD : D.Decorated) (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν]
    (hν : Ergodic D.orbitShift ν) :
    (∀ a₀, 0 < D.letterMass ν a₀ → (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
      ∀ Λ : ℝ, D.ComponentPerron a₀ Λ →
        ∃ cm : ℝ, 0 < cm ∧ (∀ m c, D.Active a₀ c → cm * Λ ^ m ≤ (D.tile m c).length) ∧
          ∀ γ : ℝ, 0 < γ → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
            ν.real (D.centreEvent a₀ m ⌊γ * Λ ^ m⌋₊ (D.tileMax a₀ m))ᶜ ≤ 2 * γ / cm + ε) ∧
    ∃ E : Finset ℕ, ∀ (f : D.OrbitClosure → ℂ) (ζ : ℂ), MemLp f 2 ν →
      (∃ q : ℕ, 1 ≤ q ∧ ζ ^ q = 1) → (∀ᵐ x ∂ν, f (D.orbitShift x) = ζ * f x) →
        ¬ (f =ᵐ[ν] 0) → ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → p ∈ E :=
  ⟨fun a₀ hmass hpred Λ hΛ => centre_bound D hD ν hν a₀ hmass hpred Λ hΛ,
    rationalPrimesDecorated D hD ν hν⟩

/-- `d:return-space`. The return space `𝓡` of a component is invariant under the incidence
matrix `M`; two legal words between the same active letters have the same row modulo `𝓡`; and the
differences of two prefix rows of the words `σ^k(a)`, `a` active, before active occurrences form
only finitely many classes modulo `𝓡`. -/
theorem returnSpace_classes (hD : D.Decorated) (a₀ : D.Letter) :
    (∀ V ∈ D.returnSpace a₀, Matrix.vecMul V D.incidenceQ ∈ D.returnSpace a₀) ∧
    (∀ a b, D.Active a₀ a → D.Active a₀ b → ∀ s₁ s₂ : List D.Letter,
      D.Legal a₀ (a :: s₁ ++ [b]) → D.Legal a₀ (a :: s₂ ++ [b]) →
        D.wordRow (a :: s₁) - D.wordRow (a :: s₂) ∈ D.returnSpace a₀) ∧
    ∃ S : Finset (D.Letter → ℚ), ∀ (k : ℕ) (a b b' : D.Letter) (i i' : ℕ), D.Active a₀ a →
      D.Active a₀ b → D.Active a₀ b' → (D.letterIter k a)[i]? = some b →
      (D.letterIter k a)[i']? = some b' →
        ∃ Q ∈ S, (fun c => (D.prefixRow k a i' c : ℚ) - D.prefixRow k a i c) - Q ∈
          D.returnSpace a₀ := by
  classical
  refine ⟨fun V hV => vecMul_mem_returnSpace D hV, fun a b ha hb s₁ s₂ h₁ h₂ =>
    wordRow_sub_mem_returnSpace D hD.2.1 ha hb h₁ h₂,
    insert 0 (Finset.univ.image (fun p : D.Letter × D.Letter => D.segRep a₀ p.1 p.2) ∪
      Finset.univ.image fun p : D.Letter × D.Letter => -D.segRep a₀ p.1 p.2),
    fun k a b b' i i' ha hb hb' hi hi' => ?_⟩
  rcases lt_trichotomy i i' with h | h | h
  · refine ⟨D.segRep a₀ b b', ?_, prefix_sub_mem D hD ha hb hb' h hi hi'⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(b, b'), Finset.mem_univ _, rfl⟩))
  · subst h
    refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
    have : ((fun c => (D.prefixRow k a i c : ℚ) - D.prefixRow k a i c) - 0 : D.Letter → ℚ) = 0 := by
      funext c
      simp
    rw [this]
    exact Submodule.zero_mem _
  · refine ⟨-D.segRep a₀ b' b, ?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(b', b), Finset.mem_univ _, rfl⟩))
    · have := Submodule.neg_mem _ (prefix_sub_mem D hD ha hb' hb h hi' hi)
      convert this using 1
      funext c
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring

/-- The difference of the prefixes before two occurrences of the same active letter in `σ^k(a)`
lies in the return space. -/
theorem prefix_sub_mem_returnSpace {a₀ a b : D.Letter} (ha : D.Active a₀ a) (hb : D.Active a₀ b)
    {k i i' : ℕ} (hi : (D.letterIter k a)[i]? = some b) (hi' : (D.letterIter k a)[i']? = some b) :
    (fun c => (D.prefixRow k a i' c : ℚ) - D.prefixRow k a i c) ∈ D.returnSpace a₀ := by
  have key : ∀ {j j' : ℕ}, j < j' → (D.letterIter k a)[j]? = some b →
      (D.letterIter k a)[j']? = some b →
        (fun c => (D.prefixRow k a j' c : ℚ) - D.prefixRow k a j c) ∈ D.returnSpace a₀ := by
    intro j j' hlt hj hj'
    obtain ⟨s, hinf, hcount⟩ := exists_segment hlt hj hj'
    refine Submodule.subset_span ⟨b, s, hb, ⟨k, a, ha, hinf⟩, ?_⟩
    funext c
    simp only [prefixRow, wordRow]
    rw [hcount c]
    push_cast
    ring
  rcases lt_trichotomy i i' with h | h | h
  · exact key h hi hi'
  · subst h
    simp only [sub_self]
    exact Submodule.zero_mem _
  · convert Submodule.neg_mem _ (key h hi' hi) using 1
    funext c
    simp

/-- The cuts of the prefix graphs on `[0, r_a)`: the left end points, rescaled to depth `0`, of
all cells of active letters of the words `σ^k(a)`. -/
def prefixCuts (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ)
    (a : D.Letter) : Set ℝ :=
  {x | ∃ (k i : ℕ) (b : D.Letter), (D.letterIter k a)[i]? = some b ∧ D.Active a₀ b ∧
    x = D.rowVal (D.prefixRow k a i) r / Λ ^ k}

/-- `d:prefix-graphs`. Let `ρ > 1`. The normalized prefix values converge at every point of
`[0, r_a)` to a function `F_{z,a}`, with a uniform bound and with the uniform error `C ρ^{-k}`; the
limit is continuous outside the countable set of cuts. On a cell of an active letter `b` of
`σ^l(a)` the increments of `F_{z,a}` are `ρ^{-l}` times those of `F_{S^{-l}z,b}`, and on two cells
of the same letter `b` the values differ by `ρ^{-l} (P₂ - P₁) g(S^{-l}z)`. -/
theorem prefixGraphs (hD : D.Decorated) {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) {Λ ρ : ℝ}
    {r : D.Letter → ℝ} {n : ℕ} {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ}
    (hP : D.PerronVec a₀ Λ r) (hS : D.ReturnSpectralData a₀ Λ ρ ζ v) (hρ : 1 < ρ) :
    (∀ a, (prefixCuts D a₀ Λ r a).Countable) ∧
    ∃ C : ℝ, ∀ a, D.Active a₀ a → ∀ z ∈ orbitZ ζ,
      (∀ x : ℝ, 0 ≤ x → x < r a →
        Tendsto (fun k => D.nval a₀ Λ r ρ ζ v k a z x) atTop (𝓝 (D.graphF a₀ Λ r ρ ζ v a z x)) ∧
        |D.graphF a₀ Λ r ρ ζ v a z x| ≤ C ∧
        ∀ k, |D.nval a₀ Λ r ρ ζ v k a z x - D.graphF a₀ Λ r ρ ζ v a z x| ≤ C * (ρ ^ k)⁻¹) ∧
      (∀ x : ℝ, 0 ≤ x → x < r a → x ∉ prefixCuts D a₀ Λ r a →
        ContinuousAt (D.graphF a₀ Λ r ρ ζ v a z) x) ∧
      (∀ (l i : ℕ) (b : D.Letter), (D.letterIter l a)[i]? = some b → D.Active a₀ b →
        ∀ y y' : ℝ, 0 ≤ y → y < r b → 0 ≤ y' → y' < r b →
          D.graphF a₀ Λ r ρ ζ v a z ((D.rowVal (D.prefixRow l a i) r + y) / Λ ^ l) -
              D.graphF a₀ Λ r ρ ζ v a z ((D.rowVal (D.prefixRow l a i) r + y') / Λ ^ l) =
            (ρ ^ l)⁻¹ * (D.graphF a₀ Λ r ρ ζ v b (rotZ ζ (-(l : ℤ)) z) y -
              D.graphF a₀ Λ r ρ ζ v b (rotZ ζ (-(l : ℤ)) z) y')) ∧
      ∀ (l i₁ i₂ : ℕ) (b : D.Letter), (D.letterIter l a)[i₁]? = some b →
        (D.letterIter l a)[i₂]? = some b → D.Active a₀ b → ∀ y : ℝ, 0 ≤ y → y < r b →
          D.graphF a₀ Λ r ρ ζ v a z ((D.rowVal (D.prefixRow l a i₂) r + y) / Λ ^ l) -
              D.graphF a₀ Λ r ρ ζ v a z ((D.rowVal (D.prefixRow l a i₁) r + y) / Λ ^ l) =
            (ρ ^ l)⁻¹ * ∑ c, ((D.prefixRow l a i₂ c : ℝ) - D.prefixRow l a i₁ c) *
              gCol v (rotZ ζ (-(l : ℤ)) z) c := by
  obtain ⟨-, hρΛ, hζ, -, heig, ⟨C₀, hC₀⟩, -⟩ := hS
  have hG : D.GraphData a₀ Λ r ρ ζ v C₀ := ⟨hP, hρ, hρΛ, hζ, hC₀, hD, ha₀⟩
  have hK : 0 ≤ D.iterConst C₀ v / (ρ - 1) := div_nonneg (D.iterConst_nonneg C₀ v) (by linarith)
  refine ⟨fun a => ?_, D.iterConst C₀ v / (ρ - 1), fun a ha z hz =>
    ⟨fun x h0 h1 => ⟨tendsto_nval hP hρ hζ hC₀ ha hz h0 h1, abs_graphF_le hP hρ hζ hC₀ ha hz h0 h1,
      abs_nval_sub_graphF_le hP hρ hζ hC₀ ha hz h0 h1⟩, fun x h0 h1 hx => ?_,
      fun l i b hb hbact y y' h0 h1 h0' h1' =>
        graphF_cell_sub hP hρ hζ hC₀ ha hb hbact hz h0 h1 h0' h1',
      fun l i₁ i₂ b h₁ h₂ hb y h0 h1 => ?_⟩⟩
  · have hsub : prefixCuts D a₀ Λ r a ⊆
        Set.range fun p : ℕ × ℕ => D.rowVal (D.prefixRow p.1 a p.2) r / Λ ^ p.1 := by
      rintro x ⟨k, i, b, -, -, rfl⟩
      exact ⟨(k, i), rfl⟩
    exact (Set.countable_range _).mono hsub
  · -- the cells of depth `l` around a point that is not a cut
    have hΛ := hP.pos_Λ
    rw [Metric.continuousAt_iff]
    intro ε hε
    set K := D.iterConst C₀ v / (ρ - 1) with hKdef
    have hlim : Tendsto (fun l : ℕ => 2 * K * (ρ ^ l)⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_atTop_of_one_lt hρ).inv_tendsto_atTop
      simpa using h.const_mul (2 * K)
    obtain ⟨l, hl⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    have hΛl : 0 < Λ ^ l := pow_pos hΛ l
    have hc := cellIdx_spec hP ha l (mul_nonneg hΛl.le h0) (mul_lt_mul_of_pos_left h1 hΛl)
    set i := D.cellIdx a₀ r l a (Λ ^ l * x) with hi
    obtain ⟨b, hib, hb, hlo, hhi⟩ := hc
    set s := D.rowVal (D.prefixRow l a i) r with hs
    have hslt : s < Λ ^ l * x := by
      refine lt_of_le_of_ne hlo fun h => hx ⟨l, i, b, hib, hb, ?_⟩
      rw [← hs, h]
      field_simp
    have hs0 : 0 ≤ s :=
      Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (hP.nonneg c)
    refine ⟨min (min ((Λ ^ l * x - s) / Λ ^ l) ((s + r b - Λ ^ l * x) / Λ ^ l)) (r a - x),
      lt_min (lt_min (div_pos (by linarith) hΛl) (div_pos (by linarith) hΛl)) (by linarith),
      fun {x'} hx' => ?_⟩
    rw [Real.dist_eq] at hx'
    have h2 := lt_of_lt_of_le hx' (min_le_right _ _)
    have h3 := lt_of_lt_of_le hx' ((min_le_left _ _).trans (min_le_left _ _))
    have h4 := lt_of_lt_of_le hx' ((min_le_left _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hΛl] at h3 h4
    have h5 := abs_lt.mp h2
    have h6 : s < Λ ^ l * x' := by
      have := neg_abs_le (x' - x)
      nlinarith
    have h7 : Λ ^ l * x' < s + r b := by
      have := le_abs_self (x' - x)
      nlinarith
    have h0' : 0 ≤ x' := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hcell : D.cellIdx a₀ r l a (Λ ^ l * x') = i := cellIdx_eq hP ⟨b, hib, hb, h6.le, h7⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_graphF_sub_of_cell hP hρ hζ hC₀ ha hz h0' (by linarith) h0 h1
      (l := l) (by rw [hcell])) hl
  · -- the difference of the prefixes is a return row up to sign
    have hU : (fun c => (D.prefixRow l a i₂ c : ℚ) - D.prefixRow l a i₁ c) ∈
        D.returnSpace a₀ := prefix_sub_mem_returnSpace ha hb h₁ h₂
    have := graphF_pair_sub hG heig ha h₁ h₂ hb hU (fun e => by push_cast; rfl) hz h0 h1
    rw [this]
    congr 1
    unfold valQ
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast
    rfl

/-- `d:neutral-diameters`. Let `ρ = 1`. The prefix diameters `D_k(z)` satisfy
`c k ≤ D_k(z)` for all large `k`, and `D_k(z) ≤ C₁ k`, `|D_k(z) - D_k(z')| ≤ C₁ k ‖z - z'‖` and
`D_k(z) ≤ D_{k-L}(z) + C₁ L` for all `1 ≤ L ≤ k`, uniformly in `z`. -/
theorem neutralDiameters (hD : D.Decorated) (ν : Measure D.OrbitClosure)
    [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν) (a₀ : D.Letter) (hgr : D.Growing a₀)
    (hmass : 0 < D.letterMass ν a₀) (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0)
    (Λ : ℝ) (hΛ : D.ComponentPerron a₀ Λ) (n : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ)
    (hspec : D.ReturnSpectralData a₀ Λ 1 ζ v) :
    ∃ c C₁ : ℝ, 0 < c ∧
      (∀ᶠ k : ℕ in atTop, ∀ z ∈ orbitZ ζ, c * k ≤ D.neutralDiam a₀ k ζ v z) ∧
      ∀ k : ℕ, ∀ z ∈ orbitZ ζ, D.neutralDiam a₀ k ζ v z ≤ C₁ * k ∧
        (∀ z' ∈ orbitZ ζ,
          |D.neutralDiam a₀ k ζ v z - D.neutralDiam a₀ k ζ v z'| ≤ C₁ * k * ‖z - z'‖) ∧
        ∀ L : ℕ, 1 ≤ L → L ≤ k →
          D.neutralDiam a₀ k ζ v z ≤ D.neutralDiam a₀ (k - L) ζ v z + C₁ * L := by
  obtain ⟨c, k₁, hc, hlow⟩ :=
    neutralDiameterLower_holds D hD ν hν a₀ hgr hmass hpred Λ hΛ n ζ v hspec
  obtain ⟨C', hC'0, hanc⟩ := D.diamTriples_ancestor hspec
  have hzero : ∀ y ∈ D.diamTriples a₀ 0, ∀ z, D.prefVal 0 ζ v y.1 y.2.1 y.2.2 z = 0 := by
    intro y hy z
    obtain ⟨_, ⟨β, hj, _⟩, ⟨β', hj', _⟩⟩ := D.of_mem_diamTriples hy
    exact D.prefVal_zero ζ v hj hj' z
  have hval : ∀ k, ∀ x ∈ D.diamTriples a₀ k, ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
      |D.prefVal k ζ v x.1 x.2.1 x.2.2 z| ≤ C' * k ∧
      |D.prefVal k ζ v x.1 x.2.1 x.2.2 z - D.prefVal k ζ v x.1 x.2.1 x.2.2 z'| ≤
        C' * k * ‖z - z'‖ := by
    intro k x hx z hz z' hz'
    obtain ⟨y, hy, hb⟩ := hanc k k le_rfl x hx
    rw [Nat.sub_self] at hy hb
    obtain ⟨h1, h2⟩ := hb z hz z' hz'
    rw [hzero y hy z] at h1 h2
    rw [hzero y hy z'] at h2
    simp only [sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hkC : ∀ k : ℕ, 0 ≤ C' * k := fun k => mul_nonneg hC'0 (Nat.cast_nonneg k)
  have hup : ∀ k, ∀ w ∈ orbitZ ζ, D.neutralDiam a₀ k ζ v w ≤ C' * k := by
    intro k w hw
    by_cases hne : (D.diamTriples a₀ k).Nonempty
    · obtain ⟨x, hx, hxeq⟩ := D.exists_eq_neutralDiam (ζ := ζ) (v := v) (w := w) hne
      rw [← hxeq, prefDiff_eq]
      exact (hval k x hx w hw w hw).1
    · rw [D.neutralDiam_of_empty hne]
      exact hkC k
  have hlip1 : ∀ k, ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
      D.neutralDiam a₀ k ζ v z ≤ D.neutralDiam a₀ k ζ v z' + C' * k * ‖z - z'‖ := by
    intro k z hz z' hz'
    have hm : 0 ≤ C' * k * ‖z - z'‖ := mul_nonneg (hkC k) (norm_nonneg _)
    by_cases hne : (D.diamTriples a₀ k).Nonempty
    · obtain ⟨x, hx, hxeq⟩ := D.exists_eq_neutralDiam (ζ := ζ) (v := v) (w := z) hne
      rw [← hxeq, prefDiff_eq]
      have h1 := (hval k x hx z hz z' hz').2
      have h2 : D.prefDiff k ζ v z' x ≤ D.neutralDiam a₀ k ζ v z' := D.le_neutralDiam hx
      rw [prefDiff_eq] at h2
      have h3 := abs_sub_abs_le_abs_sub (D.prefVal k ζ v x.1 x.2.1 x.2.2 z)
        (D.prefVal k ζ v x.1 x.2.1 x.2.2 z')
      linarith
    · rw [D.neutralDiam_of_empty hne, D.neutralDiam_of_empty hne]
      linarith
  have hlev : ∀ k L, L ≤ k → ∀ z ∈ orbitZ ζ,
      D.neutralDiam a₀ k ζ v z ≤ D.neutralDiam a₀ (k - L) ζ v z + C' * L := by
    intro k L hL z hz
    by_cases hne : (D.diamTriples a₀ k).Nonempty
    · obtain ⟨x, hx, hxeq⟩ := D.exists_eq_neutralDiam (ζ := ζ) (v := v) (w := z) hne
      rw [← hxeq, prefDiff_eq]
      obtain ⟨y, hy, hb⟩ := hanc k L hL x hx
      have h1 := (hb z hz z hz).1
      have h2 : D.prefDiff (k - L) ζ v z y ≤ D.neutralDiam a₀ (k - L) ζ v z := D.le_neutralDiam hy
      rw [prefDiff_eq] at h2
      have h3 := abs_sub_abs_le_abs_sub (D.prefVal k ζ v x.1 x.2.1 x.2.2 z)
        (D.prefVal (k - L) ζ v y.1 y.2.1 y.2.2 z)
      linarith
    · rw [D.neutralDiam_of_empty hne]
      have := D.neutralDiam_nonneg (a₀ := a₀) (k := k - L) (ζ := ζ) (v := v) (w := z)
      linarith [hkC L]
  refine ⟨c, C', hc, eventually_atTop.mpr ⟨k₁, hlow⟩, fun k z hz => ⟨hup k z hz, fun z' hz' => ?_,
    fun L _ hL => hlev k L hL z hz⟩⟩
  have e1 := hlip1 k z hz z' hz'
  have e2 := hlip1 k z' hz' z hz
  rw [norm_sub_rev] at e2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Tiles

end GelfondSarnak.MainTheorems.MorphicSpectral
