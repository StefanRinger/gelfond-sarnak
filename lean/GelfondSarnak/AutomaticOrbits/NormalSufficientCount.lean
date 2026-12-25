import GelfondSarnak.AutomaticOrbits.NormalDyadic

/-!
# The starts with a nonuniform structured law are few

Paper: proof of `b:automatic-normality`, sufficiency: "For the selected input, on
`X ≤ n < 2X` put `L = ⌊(log_q X)/10⌋`. The fractional parts of `F(n+j)/q^L` have discrepancy
`O(X^{−κ})` for some `κ > 0`, by Corollary `b:power-phase-cylinders`. … Inspect the highest
`B = ⌊(κ/2) log_q X⌋` digits inside this low block. Missing `z` costs a proportion at most
`(1−q^{−r})^{⌊B/r⌋} + O(q^B X^{−κ})`, by counting its `q`-adic cylinder arcs. This is a power
saving. On every remaining input the actual test is required and its law is uniform."

The discrepancy input is the hypothesis `Supplements.PowerPhaseCylindersStatement`
(`b:power-phase-cylinders`). Here `B = ⌊min(κ/2, 1/10) log_q X⌋` (so that `B ≤ L`).

Main result: `normal_bad_starts_count`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.Targets
open scoped BigOperators

variable {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- A start `n` at which the structured law of the `j`-th digital argument `⌊F(n+j)⌋ ≥ 0` is not
uniform. -/
def NormalBadStart (hq : 2 ≤ q) (output : S → A) (input : AdmissibleInput) (j n : ℕ) : Prop :=
  0 ≤ ⌊input.eval ((n + j : ℕ) : ℝ)⌋ ∧ ∃ letter : A,
    (F.paddedWordLaw hq ⟨0, by omega⟩ output
      (lsdDigits hq ⌊input.eval ((n + j : ℕ) : ℝ)⌋.toNat)).mass letter ≠ (Fintype.card A : ℝ)⁻¹

/-- An arc count is at most the number of points times the length plus the normalized
discrepancy. -/
theorem normal_arcCount_le (Sx : Finset ℕ) (phase : ℕ → ℝ) (Ar : ArcSet) (err : ℝ)
    (h : |(Supplements.arcCount Sx phase Ar : ℝ) / (Sx.card : ℝ) - Ar.length| ≤ err) :
    (Supplements.arcCount Sx phase Ar : ℝ) ≤ (Sx.card : ℝ) * (Ar.length + err) := by
  rcases Nat.eq_zero_or_pos Sx.card with h0 | hpos
  · have : Supplements.arcCount Sx phase Ar ≤ Sx.card := by
      unfold Supplements.arcCount; exact Finset.card_filter_le _ _
    rw [h0] at this ⊢
    simp only [Nat.cast_zero, zero_mul]
    exact_mod_cast this
  · have hc : (0 : ℝ) < Sx.card := by exact_mod_cast hpos
    have h1 := (abs_le.mp h).2
    rw [sub_le_iff_le_add, div_le_iff₀ hc] at h1
    linarith

/-- Paper: proof of `b:automatic-normality`, sufficiency, one position `j`: the starts `n`
with a nonuniform structured law of `⌊F(n+j)⌋` have a power-saving count. -/
theorem normal_bad_starts_count_one (hcyl : Supplements.PowerPhaseCylindersStatement) (hq : 2 ≤ q)
    (output : S → A) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (input : AdmissibleInput) (htests : RequiredTestsUniform F hq input output) (j : ℕ) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ((((Finset.Icc 1 N).filter (NormalBadStart F hq output input j)).card : ℝ)) ≤
        C * (N : ℝ) ^ (1 - η) := by
  have hqpos : 0 < q := by omega
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨κ, C₀, hκ, hC₀, hdisc⟩ := hcyl q hq input (j : ℝ)
  set cB : ℝ := min (κ / 2) (1 / 10) with hcBdef
  have hcB : 0 < cB := lt_min (by positivity) (by norm_num)
  set r := F.word.length
  have hr : 0 < r := List.length_pos_of_ne_nil F.word_nonempty
  set s := resetSavingExponent q r
  have hs : 0 < s := resetSavingExponent_pos hq hr
  set E := Real.exp (((q : ℝ) ^ r)⁻¹)
  have hE : 0 < E := Real.exp_pos _
  set η : ℝ := min (min (cB * s) (κ / 2)) (1 / 2)
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set Cb : ℝ := 3 * E * ((q : ℝ) ^ s + C₀)
  have hCb : 0 ≤ Cb := by positivity
  suffices hblock : ∀ i : ℕ, 1 ≤ i →
      ((((Finset.Ico (2 ^ i) (2 ^ (i + 1))).filter
        (NormalBadStart F hq output input j)).card : ℝ)) ≤ Cb * ((2 : ℝ) ^ i) ^ (1 - η) by
    obtain ⟨C', hC', hC''⟩ := normal_dyadic_count _ Cb η hCb hη hη1 1 hblock
    exact ⟨η, C', hη, hη1, hC', hC''⟩
  intro i hi
  -- the dyadic scale
  set X : ℝ := (2 : ℝ) ^ i with hXdef
  have hX2 : (2 : ℝ) ≤ X := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  set L := Supplements.cylinderLevel q X with hLdef
  set B := ⌊cB * Real.logb q X⌋₊ with hBdef
  have hlogb : 0 ≤ Real.logb q X := Real.logb_nonneg hq1 hX1
  have hBL : B ≤ L := by
    apply Nat.floor_le_floor
    have : cB ≤ 1 / 10 := min_le_right _ _
    nlinarith
  obtain ⟨hcount, -⟩ := hdisc X hX2
  -- the reset-avoiding block values
  set Bad := (Finset.range (q ^ B)).filter fun k => AvoidsReset F.resetDigits
    (finFunctionFinEquiv.symm (⟨k % q ^ B, Nat.mod_lt _ (pow_pos hqpos B)⟩ : Fin (q ^ B)))
  set phase : ℕ → ℝ := fun n => input.eval ((n : ℝ) + j) / (q : ℝ) ^ L
  set Dy := Supplements.dyadicIndices X
  have hsub : (Finset.Ico (2 ^ i) (2 ^ (i + 1))).filter (NormalBadStart F hq output input j) ⊆
      Bad.biUnion (fun k => Dy.filter fun n =>
        ((phase n : ℝ) : UnitAddCircle) ∈ (normalDigitArc q B k (by omega)).asArcSet.carrier) := by
    intro n hn
    obtain ⟨hnI, hnonneg, letter, hletter⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hnI
    set Fv := input.eval ((n + j : ℕ) : ℝ)
    have hFv : Fv = input.eval ((n : ℝ) + j) := by simp only [Fv]; push_cast; rfl
    have hFv0 : 0 ≤ Fv := by
      have := Int.floor_nonneg.mp hnonneg; exact this
    set y := ⌊Fv⌋.toNat
    set k := (y / q ^ (L - B)) % q ^ B
    have hk : k < q ^ B := Nat.mod_lt _ (pow_pos hqpos B)
    have hkBad : k ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩
      by_contra hnot
      have hnot' : ¬ AvoidsReset F.resetDigits
          (finFunctionFinEquiv.symm (⟨(y / q ^ (L - B)) % q ^ B,
            Nat.mod_lt _ (pow_pos hqpos B)⟩ : Fin (q ^ B))) := by
        have : (⟨k % q ^ B, Nat.mod_lt _ (pow_pos hqpos B)⟩ : Fin (q ^ B)) =
            ⟨(y / q ^ (L - B)) % q ^ B, Nat.mod_lt _ (pow_pos hqpos B)⟩ := by
          apply Fin.ext; simp only [k, Nat.mod_mod]
        rwa [this] at hnot
      obtain ⟨u, v, huv⟩ := normal_reset_factor_of_not_avoids F hq B (y / q ^ (L - B)) hnot'
      have hyW : y < q ^ (y + L + 1) := by
        calc y < q ^ y := Nat.lt_pow_self (by omega)
          _ ≤ q ^ (y + L + 1) := Nat.pow_le_pow_right hqpos (by omega)
      have hunif := normal_law_uniform_of_reset_required F hq output hzero input htests (n + j)
        hnonneg (y + L + 1) (L - B) B hyW (by omega) u v huv letter
      exact hletter hunif
    refine Finset.mem_biUnion.mpr ⟨k, hkBad, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [Dy, Supplements.dyadicIndices, Finset.mem_filter, Finset.mem_range]
      have hloR : X ≤ (n : ℝ) := by simp only [hXdef]; exact_mod_cast hlo
      have hhiR : (n : ℝ) < 2 * X := by
        simp only [hXdef]
        have : ((2 ^ (i + 1) : ℕ) : ℝ) = 2 * 2 ^ i := by push_cast; ring
        rw [← this]; exact_mod_cast hhi
      exact ⟨Nat.lt_ceil.mpr hhiR, hloR⟩
    · change ((phase n : ℝ) : AddCircle (1 : ℝ)) ∈ (normalDigitArc q B k (by omega)).toSet
      rw [CircleArc.coe_mem_toSet_iff]
      simp only [phase, ← hFv]
      exact normal_block_arc_contains hq Fv hFv0 L B hBL
  -- counting
  have hDy : (Dy.card : ℝ) ≤ 3 * X := by
    have h1 : Dy.card ≤ ⌈2 * X⌉₊ := by
      simp only [Dy, Supplements.dyadicIndices]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (⌈2 * X⌉₊ : ℝ) ≤ 2 * X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    calc (Dy.card : ℝ) ≤ (⌈2 * X⌉₊ : ℝ) := by exact_mod_cast h1
      _ ≤ 3 * X := by linarith
  have hQB1 : (1 : ℝ) ≤ (q : ℝ) ^ B := one_le_pow₀ hq1.le
  have hQBpos : (0 : ℝ) < (q : ℝ) ^ B := by positivity
  have harc : ∀ k ∈ Bad, ((Dy.filter fun n =>
        ((phase n : ℝ) : UnitAddCircle) ∈ (normalDigitArc q B k (by omega)).asArcSet.carrier).card
        : ℝ) ≤ 3 * X * (((q : ℝ) ^ B)⁻¹ + C₀ * X ^ (-κ)) := by
    intro k _
    have h := normal_arcCount_le Dy phase (normalDigitArc q B k (by omega)).asArcSet _
      (hcount (normalDigitArc q B k (by omega)).asArcSet)
    refine h.trans ?_
    have hlen : (normalDigitArc q B k (by omega)).asArcSet.length = ((q : ℝ) ^ B)⁻¹ := rfl
    rw [hlen]
    apply mul_le_mul hDy le_rfl (by positivity) (by positivity)
  have hBadCard := normal_card_avoid_le F hq B
  have hsum : ((((Finset.Ico (2 ^ i) (2 ^ (i + 1))).filter
      (NormalBadStart F hq output input j)).card : ℝ)) ≤
      (Bad.card : ℝ) * (3 * X * (((q : ℝ) ^ B)⁻¹ + C₀ * X ^ (-κ))) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((((Finset.Ico (2 ^ i) (2 ^ (i + 1))).filter
        (NormalBadStart F hq output input j)).card : ℝ)) ≤
        ∑ k ∈ Bad, ((Dy.filter fun n => ((phase n : ℝ) : UnitAddCircle) ∈
          (normalDigitArc q B k (by omega)).asArcSet.carrier).card : ℝ) := by
      exact_mod_cast h1
    refine h2.trans ?_
    calc _ ≤ ∑ _k ∈ Bad, 3 * X * (((q : ℝ) ^ B)⁻¹ + C₀ * X ^ (-κ)) := Finset.sum_le_sum harc
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the analytic bound
  have hBlow : X ^ cB ≤ (q : ℝ) * (q : ℝ) ^ B := normal_le_pow_floor_logb hq hX1 hcB.le
  have hBup : (q : ℝ) ^ B ≤ X ^ cB := normal_pow_floor_logb_le hq hX1 hcB.le
  have hpow1 : (((q : ℝ) ^ B) ^ (1 - s)) * ((q : ℝ) ^ B)⁻¹ = ((q : ℝ) ^ B) ^ (-s) := by
    rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add hQBpos, Real.rpow_one]
    field_simp
  have hpow2 : ((q : ℝ) ^ B) ^ (1 - s) ≤ (q : ℝ) ^ B := by
    calc ((q : ℝ) ^ B) ^ (1 - s) ≤ ((q : ℝ) ^ B) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hQB1 (by linarith)
      _ = (q : ℝ) ^ B := Real.rpow_one _
  have hpow3 : ((q : ℝ) ^ B) ^ (-s) ≤ (q : ℝ) ^ s * X ^ (-(cB * s)) := by
    have hlow : X ^ cB / q ≤ (q : ℝ) ^ B := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hpos : 0 < X ^ cB / q := by positivity
    calc ((q : ℝ) ^ B) ^ (-s) ≤ (X ^ cB / q) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith)
      _ = (q : ℝ) ^ s * X ^ (-(cB * s)) := by
          rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le,
            Real.rpow_neg (by positivity), div_eq_mul_inv, inv_inv]
          ring_nf
  have hpow4 : (q : ℝ) ^ B * X ^ (-κ) ≤ X ^ (-(κ / 2)) := by
    calc (q : ℝ) ^ B * X ^ (-κ) ≤ X ^ cB * X ^ (-κ) :=
          mul_le_mul_of_nonneg_right hBup (by positivity)
      _ = X ^ (cB - κ) := by rw [← Real.rpow_add hXpos]; ring_nf
      _ ≤ X ^ (-(κ / 2)) := Real.rpow_le_rpow_of_exponent_le hX1 (by
          have : cB ≤ κ / 2 := min_le_left _ _
          linarith)
  have hpow5 : X ^ (-(cB * s)) ≤ X ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by
      have : η ≤ cB * s := (min_le_left _ _).trans (min_le_left _ _)
      linarith)
  have hpow6 : X ^ (-(κ / 2)) ≤ X ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by
      have : η ≤ κ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith)
  have hXη : X * X ^ (-η) = X ^ (1 - η) := by
    rw [show (1 : ℝ) - η = -η + 1 by ring, Real.rpow_add hXpos, Real.rpow_one]; ring
  refine hsum.trans ?_
  calc (Bad.card : ℝ) * (3 * X * (((q : ℝ) ^ B)⁻¹ + C₀ * X ^ (-κ)))
      ≤ (E * ((q : ℝ) ^ B) ^ (1 - s)) * (3 * X * (((q : ℝ) ^ B)⁻¹ + C₀ * X ^ (-κ))) :=
        mul_le_mul_of_nonneg_right hBadCard (by positivity)
    _ = 3 * E * X * ((((q : ℝ) ^ B) ^ (1 - s)) * ((q : ℝ) ^ B)⁻¹ +
          C₀ * (((q : ℝ) ^ B) ^ (1 - s) * X ^ (-κ))) := by ring
    _ ≤ 3 * E * X * (((q : ℝ) ^ s * X ^ (-(cB * s))) + C₀ * X ^ (-(κ / 2))) := by
        rw [hpow1]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hpow3
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        exact (mul_le_mul_of_nonneg_right hpow2 (by positivity)).trans hpow4
    _ ≤ 3 * E * X * (((q : ℝ) ^ s * X ^ (-η)) + C₀ * X ^ (-η)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hpow5 (by positivity))
          (mul_le_mul_of_nonneg_left hpow6 hC₀.le)
    _ = Cb * (X * X ^ (-η)) := by simp only [Cb]; ring
    _ = Cb * X ^ (1 - η) := by rw [hXη]

/-- Paper: proof of `b:automatic-normality`, sufficiency: for every word length `l` the starts
`n` at which some structured law `ν_{⌊F(n+j)⌋}`, `j < l`, is not uniform have a power-saving
count. -/
theorem normal_bad_starts_count (hcyl : Supplements.PowerPhaseCylindersStatement) (hq : 2 ≤ q)
    (output : S → A) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (input : AdmissibleInput) (htests : RequiredTestsUniform F hq input output) (l : ℕ) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ((((Finset.Icc 1 N).filter (fun n => ∃ j : Fin l,
          NormalBadStart F hq output input j n)).card : ℝ)) ≤ C * (N : ℝ) ^ (1 - η) := by
  choose η C hη hη1 hC hbound using
    fun j : Fin l => normal_bad_starts_count_one F hcyl hq output hzero input htests j
  rcases isEmpty_or_nonempty (Fin l) with hempty | hne
  · refine ⟨1 / 2, 0, by norm_num, by norm_num, le_rfl, fun N _ => ?_⟩
    have : (Finset.Icc 1 N).filter (fun n => ∃ j : Fin l, NormalBadStart F hq output input j n) =
        ∅ := by
      ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ ⟨j, _⟩; exact hempty.elim j
    rw [this]; simp
  · set η₀ := Finset.univ.inf' Finset.univ_nonempty η
    have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).mpr (fun j _ => hη j)
    have hη₀le : ∀ j, η₀ ≤ η j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
    have hη₀1 : η₀ < 1 := (hη₀le (Classical.arbitrary _)).trans_lt (hη1 _)
    refine ⟨η₀, ∑ j, C j, hη₀, hη₀1, Finset.sum_nonneg (fun j _ => hC j), fun N hN => ?_⟩
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsub : (Finset.Icc 1 N).filter (fun n => ∃ j : Fin l,
        NormalBadStart F hq output input j n) ⊆
        Finset.univ.biUnion (fun j : Fin l =>
          (Finset.Icc 1 N).filter (NormalBadStart F hq output input j)) := by
      intro n hn
      obtain ⟨hnI, j, hj⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hnI, hj⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc _ ≤ ∑ j : Fin l, ((((Finset.Icc 1 N).filter
          (NormalBadStart F hq output input j)).card : ℝ)) := by exact_mod_cast h1
      _ ≤ ∑ j : Fin l, C j * (N : ℝ) ^ (1 - η₀) := by
        apply Finset.sum_le_sum
        intro j _
        refine (hbound j N hN).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hNR (by linarith [hη₀le j])) (hC j)
      _ = _ := by rw [Finset.sum_mul]

end GelfondSarnak.AutomaticOrbits
