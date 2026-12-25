import GelfondSarnak.Morphic.CentreBound
import GelfondSarnak.Morphic.DominantGrowth
import GelfondSarnak.Morphic.CopyCount

/-!
# Upper tile growth and the positive comparison (d:tile-growth, d:positive-eq)

Paper, (d:tile-growth): `c₋Λ^m ≤ L_m(a) ≤ c₊Λ^m` for active `a` (the lower bound is
`exists_tile_lower`), and Proposition d:tile-frequencies, (d:positive-eq):
`∫ F dν ≥ ℓ_a Λ^{-m} S(F, U_m(a))` for nonnegative cylinders `F`, "where `S` sums only windows
wholly internal to the tile. The inequality has no dependence on the radius or values of `F`."

* `exists_tile_upper`: `L_m(a) ≤ c₊Λ^m` for active `a`, from the active letter counts
  (`activeCount_growth`) and the Perron weights, as in the proof of d:dominant-component;
* `activeCount_le_count`, `activeCount_growth`: the number of copies of an active `a` in
  `σ^k(a₀)` is `≥ Λ^{k-1} r(a₀) / R` (positive active block);
* `positive_tile_count` (d:positive-eq for window events, with a uniform constant `C` in place
  of `ℓ_a⁻¹`): `S(Q, U_l(a)) ≤ C Λ^l ν(Q)` for every window event `Q`, every level `l` and every
  active `a`; in the paper's proof: "In `U_n(b)`, `n > m`, exactly `(C^{n-m})_{ba}` selected
  `m`-tiles have type `a`. Keep their internal windows and discard all other terms by
  positivity. Divide by `L_n(b)` and let `n → ∞` at fixed `m, F`."

Deviation from the paper: the paper's constant `ℓ_a` (left Perron row) is replaced by one uniform
constant; the application in the proof of (d:geometric-pair-bound) only uses
`S ≤ C Λ^l ∫ F dν` uniformly in the level, the radius and the values of `F`, and the constant
there (`(δℓ₋)⁻¹` in the paper) is existential.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

open Classical in
/-- The copies of an active letter in `σ^{k+1}(a₀)`: at least one below every active letter of
`σ^k(a₀)` (the active block is positive, `OccurrenceClosed`). -/
theorem activeCount_le_count (hD : D.Decorated) {a₀ a : D.Letter} (ha : D.Active a₀ a) (k : ℕ) :
    D.activeCount a₀ k a₀ ≤ (D.letterIter (k + 1) a₀).count a := by
  have hocc := hD.2.1
  rw [letterIter_succ', List.count_flatMap]
  unfold activeCount
  have key : ∀ l : List D.Letter, l.countP (fun c => decide (D.Active a₀ c)) ≤
      (l.map fun b => (D.subst b).count a).sum := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.countP_cons, List.map_cons, List.sum_cons]
      by_cases hb : D.Active a₀ b
      · have hmem : a ∈ D.subst b :=
          (D.reaches_iff_mem_subst hocc).mp (D.reaches_trans hb.2 ha.1)
        have h1 : 1 ≤ (D.subst b).count a := List.count_pos_iff.mpr hmem
        simp only [hb, decide_true, ite_true]
        omega
      · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
        omega
  exact key _

end MorphicPresentation

open MorphicPresentation in
/-- Paper, (d:tile-growth), upper bound, and the lower count of active letters: for the
dominant component of an ergodic `ν`, there are `c₊` and `κ > 0` with `L_m(a) ≤ c₊ Λ^m` for every
active `a` and at least `κ Λ^k` copies of every active `a` in `σ^{k+1}(a₀)`. -/
theorem exists_tile_upper (D : MorphicPresentation) (hD : D.Decorated)
    (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν)
    (a₀ : D.Letter) (hgr : D.Growing a₀) (hmass : 0 < D.letterMass ν a₀)
    (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) (Λ : ℝ)
    (hΛ : D.ComponentPerron a₀ Λ) :
    ∃ cp κ : ℝ, 0 < cp ∧ 0 < κ ∧
      (∀ m a, D.Active a₀ a → ((D.tile m a).length : ℝ) ≤ cp * Λ ^ m) ∧
      (∀ k a, D.Active a₀ a → κ * Λ ^ k ≤ ((D.letterIter (k + 1) a₀).count a : ℝ)) := by
  classical
  obtain ⟨hΛ1, r, hrpos, hr0, heig⟩ := hΛ
  have hT := hν.toMeasurePreserving
  have hG := D.ae_noPred ν hT a₀ hpred
  have ha₀ := D.active_self_of_mass hD ν hT hG hmass
  have hself : a₀ ∈ D.subst a₀ := (D.reaches_iff_mem_subst hD.2.1).mp ha₀.1
  have hmono : Monotone fun m => (D.tile m a₀).length :=
    monotone_nat_of_le_succ fun m => D.tile_length_le_of_mem_subst hself m
  have htop : Tendsto (fun m => (D.tile m a₀).length) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := not_bddAbove_iff.mp hgr b
    exact ⟨m, hm.le⟩
  have hL : Tendsto (fun m => ((D.tile m a₀).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp htop
  obtain ⟨c₁, hc₁, hev⟩ := D.activeCount_growth hD ν hν ha₀ hG hmass hL
  have hW := D.iterWeight_active hr0 heig
  have hr_nonneg : ∀ x, 0 ≤ r x := fun x => by
    by_cases hx : D.Active a₀ x
    · exact (hrpos x hx).le
    · exact (hr0 x hx).ge
  have hra₀ := hrpos a₀ ha₀
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨x₀, hx₀, hmin⟩ := (Finset.univ.filter (D.Active a₀)).exists_min_image r
    ⟨a₀, by simp [ha₀]⟩
  set ρ := r x₀ with hρdef
  have hρ : 0 < ρ := hrpos x₀ (Finset.mem_filter.mp hx₀).2
  have hρle : ∀ x, D.Active a₀ x → ρ ≤ r x := fun x hx => hmin x (by simp [hx])
  set R := ∑ x, r x with hRdef
  have hRle : ∀ x, r x ≤ R := fun x =>
    Finset.single_le_sum (f := r) (fun y _ => hr_nonneg y) (Finset.mem_univ x)
  have hR : 0 < R := lt_of_lt_of_le hra₀ (hRle a₀)
  have hup : ∀ j, ρ * (D.activeCount a₀ j a₀ : ℝ) ≤ Λ ^ j * r a₀ := by
    intro j
    rw [← hW j a₀ ha₀]
    unfold activeCount iterWeight
    exact mul_countP_le_list_sum _ _ _ _ hr_nonneg fun x hx => hρle x (by simpa using hx)
  have hlow : ∀ j, Λ ^ j * r a₀ ≤ R * (D.activeCount a₀ j a₀ : ℝ) := by
    intro j
    rw [← hW j a₀ ha₀]
    unfold activeCount iterWeight
    exact list_sum_map_le_mul_countP _ _ _ _ (fun x hx => hr0 x (by simpa using hx))
      fun x _ => hRle x
  -- `L_m(a₀) ≤ K Λ^m` for all `m`
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  set K := r a₀ / (ρ * c₁) + ∑ m ∈ Finset.range J, ((D.tile m a₀).length : ℝ) with hKdef
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range J, ((D.tile m a₀).length : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hK : 0 < K := by
    have : 0 < r a₀ / (ρ * c₁) := by positivity
    linarith
  have hLa₀ : ∀ m, ((D.tile m a₀).length : ℝ) ≤ K * Λ ^ m := by
    intro m
    have hΛm : 1 ≤ Λ ^ m := one_le_pow₀ hΛ1.le
    rcases lt_or_ge m J with hm | hm
    · have h1 : ((D.tile m a₀).length : ℝ) ≤ ∑ m ∈ Finset.range J, ((D.tile m a₀).length : ℝ) :=
        Finset.single_le_sum (f := fun m => ((D.tile m a₀).length : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hm)
      have h2 : 0 ≤ r a₀ / (ρ * c₁) := by positivity
      have h3 : K ≤ K * Λ ^ m := le_mul_of_one_le_right hK.le hΛm
      linarith
    · have h1 := hJ m hm
      have h2 := hup m
      have h3 : ((D.tile m a₀).length : ℝ) ≤ Λ ^ m * r a₀ / (ρ * c₁) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h4 : Λ ^ m * r a₀ / (ρ * c₁) ≤ K * Λ ^ m := by
        have : Λ ^ m * r a₀ / (ρ * c₁) = r a₀ / (ρ * c₁) * Λ ^ m := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
  refine ⟨K * Λ, r a₀ / R, by positivity, by positivity, fun m a ha => ?_, fun k a ha => ?_⟩
  · have hmem : a ∈ D.subst a₀ := (D.reaches_iff_mem_subst hD.2.1).mp ha.1
    have h1 : ((D.tile m a).length : ℝ) ≤ (D.tile (m + 1) a₀).length := by
      exact_mod_cast D.tile_length_le_of_mem_subst hmem m
    have h2 := hLa₀ (m + 1)
    rw [pow_succ] at h2
    linarith
  · have h1 : (D.activeCount a₀ k a₀ : ℝ) ≤ (D.letterIter (k + 1) a₀).count a := by
      exact_mod_cast D.activeCount_le_count hD ha k
    have h2 := hlow k
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]
    nlinarith

open MorphicPresentation in
/-- Paper, (d:positive-eq) for window events, with a uniform constant: for the dominant
component of an ergodic `ν` there is `C` such that for every level `l`, active `a`, window length
`K ≥ 1` and window event `Q`, the number of windows of `U_l(a)` satisfying `Q` is at most
`C Λ^l ν(Q)`. -/
theorem positive_tile_count (D : MorphicPresentation) (hD : D.Decorated)
    (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν)
    (a₀ : D.Letter) (hgr : D.Growing a₀) (hmass : 0 < D.letterMass ν a₀)
    (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) (Λ : ℝ)
    (hΛ : D.ComponentPerron a₀ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) (a : D.Letter), D.Active a₀ a → ∀ (K : ℕ), 1 ≤ K →
      ∀ Q : (Fin K → ℂ) → Prop,
        (windowCount K Q (D.tile l a) : ℝ) ≤ C * Λ ^ l * ν.real (D.windowEvent K Q) := by
  obtain ⟨cp, κ, hcp, hκ, hupp, hcnt⟩ :=
    exists_tile_upper D hD ν hν a₀ hgr hmass hpred Λ hΛ
  have hΛ1 : 1 < Λ := hΛ.1
  have hΛ0 : 0 < Λ := by linarith
  have hT := hν.toMeasurePreserving
  have hG := D.ae_noPred ν hT a₀ hpred
  have ha₀ := D.active_self_of_mass hD ν hT hG hmass
  refine ⟨cp * Λ / κ, by positivity, fun l a ha K hK Q => ?_⟩
  set W := (windowCount K Q (D.tile l a) : ℝ) with hWdef
  -- the frequencies along the tiles of `a₀`
  have hfreq := tendsto_windowCount D ν (fun n => D.tile n a₀)
    (fun n v hv => D.mem_outputAlphabet_of_mem_tile n a₀ hv) K
    (fun w => tileFrequencies_of D hD ν hν a₀ hgr hmass hpred K w) Q
  have hlow : ∀ n, l + 1 ≤ n →
      κ / (cp * Λ) * Λ ^ (n - (l + 1)) * Λ ^ (l + 1) / Λ ^ n * (W / Λ ^ l) ≤
        (windowCount K Q (D.tile n a₀) : ℝ) / (D.tile n a₀).length := by
    intro n hn
    have hsplit : D.tile n a₀ = (D.letterIter (n - l) a₀).flatMap (D.tile l) := by
      rw [← D.tile_add l (n - l) a₀]
      congr 1
      omega
    have hcopies : (D.letterIter (n - l) a₀).count a * windowCount K Q (D.tile l a) ≤
        windowCount K Q (D.tile n a₀) := by
      rw [hsplit]
      exact windowCount_flatMap_ge K hK Q (D.tile l) a _ le_rfl _
    have hc := hcnt (n - (l + 1)) a ha
    rw [show n - (l + 1) + 1 = n - l by omega] at hc
    have hLn := hupp n a₀ ha₀
    have hLpos : (0 : ℝ) < (D.tile n a₀).length := by
      exact_mod_cast List.length_pos_of_ne_nil (D.tile_ne_nil hD.1 n a₀)
    have hW0 : 0 ≤ W := Nat.cast_nonneg _
    have hcop : ((D.letterIter (n - l) a₀).count a : ℝ) * W ≤
        (windowCount K Q (D.tile n a₀) : ℝ) := by
      rw [hWdef]
      exact_mod_cast hcopies
    rw [le_div_iff₀ hLpos]
    have hpow : Λ ^ (n - (l + 1)) * Λ ^ (l + 1) = Λ ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have hΛl : 0 < Λ ^ l := pow_pos hΛ0 l
    have hΛn : 0 < Λ ^ n := pow_pos hΛ0 n
    have e : κ / (cp * Λ) * Λ ^ (n - (l + 1)) * Λ ^ (l + 1) / Λ ^ n * (W / Λ ^ l) *
        (D.tile n a₀).length = κ * Λ ^ (n - (l + 1)) * W * ((D.tile n a₀).length /
          (cp * Λ ^ n)) * (Λ ^ n / (Λ * Λ ^ l)) * (Λ ^ (l + 1) / Λ ^ n) := by
      field_simp
    have e2 : Λ ^ n / (Λ * Λ ^ l) * (Λ ^ (l + 1) / Λ ^ n) = 1 := by
      rw [pow_succ]
      field_simp
    have hratio : ((D.tile n a₀).length : ℝ) / (cp * Λ ^ n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hLn
    calc κ / (cp * Λ) * Λ ^ (n - (l + 1)) * Λ ^ (l + 1) / Λ ^ n * (W / Λ ^ l) *
          (D.tile n a₀).length
        = κ * Λ ^ (n - (l + 1)) * W * ((D.tile n a₀).length / (cp * Λ ^ n)) := by
          rw [e, mul_assoc (κ * Λ ^ (n - (l + 1)) * W * _), e2, mul_one]
      _ ≤ κ * Λ ^ (n - (l + 1)) * W * 1 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ ((D.letterIter (n - l) a₀).count a : ℝ) * W := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hc hW0
      _ ≤ _ := hcop
  have hconst : ∀ n, l + 1 ≤ n →
      κ / (cp * Λ) * Λ ^ (n - (l + 1)) * Λ ^ (l + 1) / Λ ^ n * (W / Λ ^ l) =
        κ / (cp * Λ) * (W / Λ ^ l) := by
    intro n hn
    have hpow : Λ ^ (n - (l + 1)) * Λ ^ (l + 1) = Λ ^ n := by
      rw [← pow_add]
      congr 1
      omega
    rw [mul_assoc (κ / (cp * Λ)), hpow, mul_div_assoc, div_self (pow_pos hΛ0 n).ne', mul_one]
  have hge : κ / (cp * Λ) * (W / Λ ^ l) ≤ ν.real (D.windowEvent K Q) := by
    refine ge_of_tendsto hfreq (eventually_atTop.mpr ⟨l + 1, fun n hn => ?_⟩)
    rw [← hconst n hn]
    exact hlow n hn
  have hΛl : 0 < Λ ^ l := pow_pos hΛ0 l
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)] at hge
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hκ]
  nlinarith

namespace MorphicPresentation

/-! ### Nonnegative window functions -/

/-- The sum `S(f, U)` of `f` over the windows of length `K` wholly inside `U`. -/
def windowSum (K : ℕ) (f : (Fin K → ℂ) → ℝ) (U : List ℂ) : ℝ :=
  ∑ j ∈ Finset.range (U.length + 1 - K), f (window K U j)

open Classical in
theorem windowSum_eq_sum (K : ℕ) (f : (Fin K → ℂ) → ℝ) (A : Finset ℂ) (U : List ℂ)
    (hU : ∀ v ∈ U, v ∈ A) :
    windowSum K f U = ∑ w ∈ Fintype.piFinset (fun _ : Fin K => A),
      f w * (windowCount K (fun v => v = w) U : ℝ) := by
  unfold windowSum windowCount
  have hmem : ∀ j ∈ Finset.range (U.length + 1 - K),
      window K U j ∈ Fintype.piFinset (fun _ : Fin K => A) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Fintype.mem_piFinset]
    intro i
    unfold window
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hU _ (List.getElem_mem _)
  have : ∀ j ∈ Finset.range (U.length + 1 - K), f (window K U j) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin K => A), if window K U j = w then f w else 0 := by
    intro j hj
    rw [Finset.sum_ite_eq]
    simp [hmem j hj]
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h
    simp
  · simp

open Classical in
theorem integral_window_eq_sum (D : MorphicPresentation) (μ : Measure D.OrbitClosure)
    [IsFiniteMeasure μ] (K : ℕ) (f : (Fin K → ℂ) → ℝ) :
    ∫ x, f (fun i : Fin K => x.1 i) ∂μ =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin K => D.outputAlphabet),
        f w * μ.real (D.windowEvent K fun v => v = w) := by
  have hpt : ∀ x : D.OrbitClosure, f (fun i : Fin K => x.1 i) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin K => D.outputAlphabet),
        (D.windowEvent K fun v => v = w).indicator (fun _ => f w) x := by
    intro x
    have hx : (fun i : Fin K => x.1 i) ∈ Fintype.piFinset (fun _ : Fin K => D.outputAlphabet) :=
      Fintype.mem_piFinset.mpr fun i => D.mem_outputAlphabet_of_mem_orbitClosure x.2 i
    rw [Finset.sum_eq_single_of_mem _ hx]
    · rw [Set.indicator_of_mem (by simp [windowEvent])]
    · intro w _ hw
      rw [Set.indicator_of_notMem]
      simp only [windowEvent, Set.mem_ofPred_eq]
      exact fun h => hw h.symm
  simp_rw [hpt]
  rw [integral_finsetSum _ fun w _ =>
    (integrable_const _).indicator (D.measurableSet_windowEvent _ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_indicator_const _ (D.measurableSet_windowEvent _ _), smul_eq_mul, mul_comm]

end MorphicPresentation

open MorphicPresentation in
/-- Paper, (d:positive-eq) with a uniform constant: for the dominant component of an ergodic
`ν` there is `C` such that `S(f, U_l(a)) ≤ C Λ^l ∫ f dν` for every level `l`, active `a`, window
length `K ≥ 1` and nonnegative function `f` of the first `K` coordinates; "the inequality has no
dependence on the radius or values of `F`". -/
theorem positive_tile_sum (D : MorphicPresentation) (hD : D.Decorated)
    (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν)
    (a₀ : D.Letter) (hgr : D.Growing a₀) (hmass : 0 < D.letterMass ν a₀)
    (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) (Λ : ℝ)
    (hΛ : D.ComponentPerron a₀ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) (a : D.Letter), D.Active a₀ a → ∀ (K : ℕ), 1 ≤ K →
      ∀ f : (Fin K → ℂ) → ℝ, (∀ v, 0 ≤ f v) →
        windowSum K f (D.tile l a) ≤ C * Λ ^ l * ∫ x, f (fun i : Fin K => x.1 i) ∂ν := by
  classical
  obtain ⟨C, hC, hcount⟩ := positive_tile_count D hD ν hν a₀ hgr hmass hpred Λ hΛ
  refine ⟨C, hC, fun l a ha K hK f hf => ?_⟩
  rw [windowSum_eq_sum K f D.outputAlphabet (D.tile l a)
    (fun v hv => D.mem_outputAlphabet_of_mem_tile l a hv), integral_window_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have := hcount l a ha K hK (fun v => v = w)
  calc f w * (windowCount K (fun v => v = w) (D.tile l a) : ℝ)
      ≤ f w * (C * Λ ^ l * ν.real (D.windowEvent K fun v => v = w)) :=
        mul_le_mul_of_nonneg_left this (hf w)
    _ = C * Λ ^ l * (f w * ν.real (D.windowEvent K fun v => v = w)) := by ring

end

end GelfondSarnak.Morphic
