import GelfondSarnak.AutomaticOrbits.Densities.CellMeans
import GelfondSarnak.AutomaticOrbits.NormalTests
import GelfondSarnak.Automata.FixedTwoEnds

/-!
# The structured output as a function of top digits and a residue class

For `cor:adm-densities`. Fix a finite automaton reading base-`q` digits from the least significant
end, with output invariant under high zero padding, and a letter `α`. The structured mass
`ν_y(α)` (`b:aut-law`) is computed from the low digits, the class of the quotient, the length
class and the minimal image reached at the end.

* `image_of_reset_occurrence`, `exists_word_of_minimal_image`: `b:adm-absorb`. A word whose image is
  minimal determines the image of every word ending in it, and every minimal image is reached
  from the distinguished one.
* `structuredMass_eq_cellMass`: `b:adm-cells`, the structured mass is constant on digit cells.
* `nonminimal_proportion_tendsto`: almost all words have a minimal image.
* `structuredMass_digitCellApproximable`: all but few `y < q ^ W` are covered.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Classical Filter Topology Finset
open GelfondSarnak.Automata
open scoped BigOperators

variable {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-! ### Absorption -/

/-- `b:adm-absorb`. If the reset word `z` occurs in the final part
`p z s` of a word `w p z s`, then the image of the whole word is `V s`, where `V` is the image of
`z`. The words `w` and `p` may be empty. -/
theorem image_of_reset_occurrence (w p s : List (Fin q)) :
    M.image univ (w ++ (p ++ (F.word ++ s))) = M.image F.base s := by
  have hmin : M.MinimalImage (M.image univ F.word) := F.image_eq.symm ▸ F.minimal
  rw [← List.append_assoc, ← List.append_assoc, M.image_append,
    M.image_prefix_minimal_suffix (w ++ p) F.word hmin, F.image_eq]

/-- A supplement to `b:adm-absorb`: every minimal image has the form `V s`. -/
theorem exists_word_of_minimal_image (U : ResetFrame.Image (M := M)) :
    ∃ s : List (Fin q), U.val = M.image F.base s := by
  obtain ⟨s, hs⟩ := U.property.1
  refine ⟨s, ?_⟩
  have h1 : M.image univ (F.word ++ s) = M.image univ s :=
    M.image_prefix_minimal_suffix F.word s (by rw [hs]; exact U.property)
  rw [← hs, ← h1, M.image_append, F.image_eq]

/-! ### The local formula -/

/-- The structured mass `ν_y(α)` of the letter `α` at `y`. -/
def structuredMass (hq : 2 ≤ q) (output : S → A) (letter : A) (y : ℕ) : ℝ :=
  (F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq y)).mass letter

theorem structuredMass_mem (hq : 2 ≤ q) (output : S → A) (letter : A) (y : ℕ) :
    0 ≤ structuredMass F hq output letter y ∧ structuredMass F hq output letter y ≤ 1 :=
  ⟨OutputLaw.nonnegative _ _, OutputLaw.mass_le_one _ _⟩

/-- The mass of `α` under the law `b:aut-test` for the low word `[ρ]_L`, the quotient class
`⌊ρ / q ^ L⌋`, the length class `W - L` and the final image reached by `[β]_B`. It is zero if one of
the two images is not minimal. The length class is written as a function of period
`F.zeroOrder hq` in `W`. -/
def cellMass (hq : 2 ≤ q) (output : S → A) (letter : A) (L B W β ρ : ℕ) : ℝ :=
  if h : M.MinimalImage (M.image univ (fixedLSDWord (q := q) (by omega) L ρ)) ∧
      M.MinimalImage (M.image univ (fixedLSDWord (q := q) (by omega) B β)) then
    (F.arithmeticTestLaw hq output (fixedLSDWord (q := q) (by omega) L ρ) h.1
      ⟨M.image univ (fixedLSDWord (q := q) (by omega) B β), h.2⟩
      ((W + (F.zeroOrder hq - 1) * L) % F.zeroOrder hq) (ρ / q ^ L)).mass letter
  else 0

theorem cellMass_mem (hq : 2 ≤ q) (output : S → A) (letter : A) (L B W β ρ : ℕ) :
    0 ≤ cellMass F hq output letter L B W β ρ ∧ cellMass F hq output letter L B W β ρ ≤ 1 := by
  unfold cellMass
  split_ifs
  · exact ⟨OutputLaw.nonnegative _ _, OutputLaw.mass_le_one _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem cellMass_periodic (hq : 2 ≤ q) (output : S → A) (letter : A) (L B W β ρ : ℕ) :
    cellMass F hq output letter L B (W + F.zeroOrder hq) β ρ =
      cellMass F hq output letter L B W β ρ := by
  unfold cellMass
  have h : (W + F.zeroOrder hq + (F.zeroOrder hq - 1) * L) % F.zeroOrder hq =
      (W + (F.zeroOrder hq - 1) * L) % F.zeroOrder hq := by
    rw [show W + F.zeroOrder hq + (F.zeroOrder hq - 1) * L =
      W + (F.zeroOrder hq - 1) * L + F.zeroOrder hq by omega, Nat.add_mod_right]
  simp only [h]

/-- `b:adm-cells`. For `y < q ^ W`, `W ≥ L`, `W ≥ B`, the structured mass depends
only on `y` modulo `D q ^ L`, on the class of `W` and on the image of the top `B` digits, if the
images of the low `L` digits and of the top `B` digits are minimal. -/
theorem structuredMass_eq_cellMass (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A)
    {L B W y : ℕ} (hL : L ≤ W) (hB : B ≤ W) (hy : y < q ^ W)
    (hlow : M.MinimalImage (M.image univ
      (fixedLSDWord (q := q) (by omega) L (y % (F.incrementOrder hq * q ^ L)))))
    (htop : M.MinimalImage (M.image univ
      (fixedLSDWord (q := q) (by omega) B (y / q ^ (W - B))))) :
    structuredMass F hq output letter y =
      cellMass F hq output letter L B W (y / q ^ (W - B)) (y % (F.incrementOrder hq * q ^ L)) := by
  have hqpos : 0 < q := by omega
  have hlowEq : fixedLSDWord (q := q) (by omega) L (y % (F.incrementOrder hq * q ^ L)) =
      fixedLSDWord (q := q) (by omega) L y := by
    apply fixedLSDWord_congr
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl)]
  have hsplitLow := fixedLSDWord_split hq L (W - L) y
  rw [Nat.add_sub_of_le hL] at hsplitLow
  have hsplitTop := fixedLSDWord_split hq (W - B) B y
  rw [Nat.sub_add_cancel hB] at hsplitTop
  have hzo : 0 < F.zeroOrder hq := F.zeroOrder_pos hq
  unfold structuredMass cellMass
  rw [dite_eq_left ⟨hlow, htop⟩, ← F.paddedWordLaw_fixedLSDWord hq output hzero W y hy, hsplitLow]
  congr 1
  have hlow' : M.MinimalImage (M.image univ (fixedLSDWord (q := q) (by omega) L y)) := by
    rwa [hlowEq] at hlow
  simp only [hlowEq]
  apply F.paddedWordLaw_eq_arithmeticTestLaw hq _ output hzero _ hlow'
  · apply Subtype.ext
    simp only [ResetFrame.act_val]
    rw [← M.image_append, ← hsplitLow, hsplitTop]
    exact M.image_prefix_minimal_suffix _ _ htop
  · rw [fixedLSDWord_length]
    unfold Nat.ModEq
    rw [Nat.mod_mod]
    have hident : W + (F.zeroOrder hq - 1) * L = (W - L) + F.zeroOrder hq * L := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hzo
      rw [hk]
      have : 0 + k + 1 - 1 = k := by omega
      rw [this]
      have : (0 + k + 1) * L = k * L + L := by ring
      omega
    rw [hident, Nat.add_mul_mod_self_left]
  · have hlt : y / q ^ L < q ^ (W - L) := fixed_upper_quotient_lt hqpos W L y hL hy
    rw [fixedLSDWord_value_of_lt hqpos _ _ hlt]
    unfold Nat.ModEq
    rw [Nat.mod_mul_left_div_self, Nat.mod_mod]

/-! ### Exceptional cells -/

/-- The words of length `L` whose image is not minimal form a proportion tending to zero. -/
theorem nonminimal_proportion_tendsto (M : Automaton q S) (hq : 2 ≤ q) :
    Tendsto (fun L : ℕ => (((range (q ^ L)).filter fun d =>
      ¬ M.MinimalImage (M.image univ (fixedLSDWord (q := q) (by omega) L d))).card : ℝ) /
        (q : ℝ) ^ L) atTop (𝓝 0) := by
  have F : ResetFrame M := M.resetFrame (by omega)
  have hr : 0 < F.word.length := List.length_pos_of_ne_nil F.word_nonempty
  have hs := resetSavingExponent_pos hq hr
  set s := resetSavingExponent q F.word.length
  set K := Real.exp (((q : ℝ) ^ F.word.length)⁻¹)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlim : Tendsto (fun L : ℕ => K * ((q : ℝ) ^ L) ^ (-s)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hq1)
    simpa using h.const_mul K
  refine squeeze_zero (fun L => by positivity) (fun L => ?_) hlim
  have hpos : (0 : ℝ) < (q : ℝ) ^ L := by positivity
  rw [div_le_iff₀ hpos]
  have hsub : ((range (q ^ L)).filter fun d =>
      ¬ M.MinimalImage (M.image univ (fixedLSDWord (q := q) (by omega) L d))) ⊆
      (range (q ^ L)).filter fun y => AvoidsReset F.resetDigits
        (finFunctionFinEquiv.symm (⟨y % q ^ L, Nat.mod_lt _ (pow_pos (by omega) L)⟩ :
          Fin (q ^ L))) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨hd1, ?_⟩
    by_contra hnot
    obtain ⟨u, v, huv⟩ := normal_reset_factor_of_not_avoids F hq L d hnot
    exact hd2 (by rw [huv]; exact normal_minimal_of_reset_factor F u v)
  calc _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ K * ((q : ℝ) ^ L) ^ (1 - s) := normal_card_avoid_le F hq L
    _ = K * ((q : ℝ) ^ L) ^ (-s) * (q : ℝ) ^ L := by
        rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add hpos, Real.rpow_one]; ring

/-- For `cor:adm-densities`: the structured mass of a letter is, up to a small proportion of
cells, a function of the length class, the top digits and a residue class. -/
theorem structuredMass_digitCellApproximable (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A) :
    DigitCellApproximable q (F.zeroOrder hq) (structuredMass F hq output letter) := by
  intro ε hε
  have hqpos : 0 < q := by omega
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hD : 0 < F.incrementOrder hq := F.incrementOrder_pos hq
  obtain ⟨L, hbad, hpow, hL1⟩ := (((Metric.tendsto_nhds.mp (nonminimal_proportion_tendsto M hq))
    (ε / 2) (by positivity)).and (((tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (eventually_ge_atTop (1 / ε))).and (eventually_ge_atTop 1))).exists
  set D := F.incrementOrder hq with hDdef
  set nonmin : ℕ → Prop := fun d =>
    ¬ M.MinimalImage (M.image univ (fixedLSDWord (q := q) (by omega) L d)) with hnonmin
  set bad := (range (q ^ L)).filter nonmin with hbaddef
  have hqL : (0 : ℝ) < (q : ℝ) ^ L := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hqL] at hbad
  -- exceptional residues modulo `D q ^ L`
  set badRes := (range (D * q ^ L)).filter nonmin with hbadRes
  have hbadResCard : badRes.card ≤ D * bad.card := by
    have hmaps : ∀ ρ ∈ badRes, (ρ / q ^ L, ρ % q ^ L) ∈ range D ×ˢ bad := by
      intro ρ hρ
      obtain ⟨h1, h2⟩ := mem_filter.mp hρ
      refine mem_product.mpr ⟨mem_range.mpr ?_, mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hqpos L)), ?_⟩⟩
      · exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact mem_range.mp h1)
      · simp only [hnonmin] at h2 ⊢
        rwa [fixedLSDWord_congr hqpos L (ρ % q ^ L) ρ (Nat.mod_mod _ _)]
    have hinj : Set.InjOn (fun ρ => (ρ / q ^ L, ρ % q ^ L)) (badRes : Set ℕ) := by
      intro a _ b _ hab
      have h1 : a / q ^ L = b / q ^ L := congrArg Prod.fst hab
      have h2 : a % q ^ L = b % q ^ L := congrArg Prod.snd hab
      rw [← Nat.div_add_mod a (q ^ L), ← Nat.div_add_mod b (q ^ L), h1, h2]
    have := card_le_card_of_injOn _ hmaps hinj
    rwa [card_product, card_range] at this
  set E := bad ×ˢ range (D * q ^ L) ∪ range (q ^ L) ×ˢ badRes with hE
  refine ⟨L, D * q ^ L, L, cellMass F hq output letter L L, E, by positivity, le_rfl, hL1, ?_, ?_,
    ?_, fun W β ρ => cellMass_mem F hq output letter L L W β ρ,
    fun W β ρ => cellMass_periodic F hq output letter L L W β ρ, ?_⟩
  · rw [div_le_iff₀ hε] at hpow
    linarith
  · refine union_subset (product_subset_product (filter_subset _ _) (Subset.refl _))
      (product_subset_product (Subset.refl _) (filter_subset _ _))
  · have h1 : E.card ≤ bad.card * (D * q ^ L) + q ^ L * (D * bad.card) := by
      refine (card_union_le _ _).trans ?_
      rw [card_product, card_product, card_range, card_range]
      exact add_le_add le_rfl (Nat.mul_le_mul_left _ hbadResCard)
    have h2 : (E.card : ℝ) ≤ bad.card * (D * (q : ℝ) ^ L) + (q : ℝ) ^ L * (D * bad.card) := by
      exact_mod_cast h1
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    push_cast
    nlinarith [mul_pos hDr hqL]
  · intro W hW y hy hyE
    have hyB : y / q ^ (W - L) < q ^ L := by
      have := fixed_upper_quotient_lt hqpos W (W - L) y (Nat.sub_le _ _) hy
      rwa [Nat.sub_sub_self hW] at this
    have hyM : y % (D * q ^ L) < D * q ^ L := Nat.mod_lt _ (by positivity)
    simp only [hE, mem_union, mem_product, hbaddef, hbadRes, mem_filter, mem_range, hyB, hyM,
      true_and, and_true, not_or, hnonmin, not_not] at hyE
    exact structuredMass_eq_cellMass F hq output hzero letter hW hW hy hyE.2 hyE.1

end GelfondSarnak.AutomaticOrbits.Densities
