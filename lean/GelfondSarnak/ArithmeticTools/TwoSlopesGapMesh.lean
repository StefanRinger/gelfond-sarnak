import GelfondSarnak.ArithmeticTools.TwoSlopesGapLabels

/-!
# The two mesh choices of the two-slope construction

Paper, proof of Lemma `b:two-slopes`, paragraph "Preparing the cuts":

* "If `J' > 0`, for the `d`-offsets choose, separately in each family, a common integer
  `0 ≤ k < c` so that the same two tests hold for `D + (d/c)(B_0 + Z k)` […]. Indeed after
  division by `Z` the points as `k` varies form a translated `1/c`-mesh modulo one, since
  `(c,d) = 1`. The forbidden arcs have total length at most `5ε` and at most `3 q^L` pieces, so the
  proportion failing is at most `5ε + 6 q^L/c` per offset." (`exists_common_residue`; here the
  proportion is at most `p_L + (mgn + 2c)/Z₀ + 2 q^L/c`, with `p_L` the reset failure.)
* "Finally choose `v ∈ [0, q^R) ∩ ℤ` common to all families. For every label […] require that
  `D + e v q^{b-R}` have a reset in its highest `L` block digits and be at distance at least
  `2ε q^{b-L}` from the next boundary of those digits. Modulo `q^b`, after normalization, this is
  a translated `1/q^R`-mesh because `e` is prime to `q`." (`exists_common_top`; the proportion is
  at most `p_L + q^{L-R}`.)
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata

/-! ### Counting congruent numbers -/

/-- Numbers below `Λ` that are pairwise congruent modulo `Z` are at most `Λ / Z + 1`. -/
theorem card_le_of_modEq {Z Λ : ℕ} (s : Finset ℕ) (hlt : ∀ w ∈ s, w < Λ)
    (hcong : ∀ w ∈ s, ∀ w' ∈ s, w % Z = w' % Z) : s.card ≤ Λ / Z + 1 := by
  have h := Finset.card_le_card_of_injOn (fun w => w / Z) (t := Finset.range (Λ / Z + 1))
    (by
      intro w hw
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (hlt w hw).le))
    (by
      intro w hw w' hw' heq
      have h1 := Nat.div_add_mod w Z
      have h2 := Nat.div_add_mod w' Z
      have h3 := hcong w hw w' hw'
      simp only at heq
      rw [← h1, ← h2, heq, h3])
  simpa only [Finset.card_range] using h

/-! ### The residue mesh -/

/-- The ceiling `⌈(B + Z k)/c⌉`. -/
def tsCeil (Z c B k : ℕ) : ℕ := (B + Z * k + (c - 1)) / c

theorem tsCeil_spec {Z c : ℕ} (hc : 0 < c) (B k : ℕ) :
    ∃ h, h < c ∧ c * tsCeil Z c B k = B + Z * k + h := by
  have h1 := Nat.div_add_mod (B + Z * k + (c - 1)) c
  have h2 := Nat.mod_lt (B + Z * k + (c - 1)) hc
  refine ⟨c - 1 - (B + Z * k + (c - 1)) % c, by omega, ?_⟩
  unfold tsCeil
  omega

/-- Paper, proof of `b:two-slopes`: the points `D + d⌈(B + Z k)/c⌉` (`0 ≤ k < c`) taken modulo
`Z` meet an interval of length `λ` in at most `(cλ + dc)/Z + 1` points ("a translated
`1/c`-mesh, since `(c,d) = 1`"). -/
theorem card_residue_interval {Z c d : ℕ} (hZ : 0 < Z) (hc : 0 < c) (hcd : Nat.Coprime d c)
    (B D x lam : ℕ) :
    ((Finset.range c).filter (fun k =>
      x ≤ (D + d * tsCeil Z c B k) % Z ∧ (D + d * tsCeil Z c B k) % Z < x + lam)).card ≤
      (c * lam + d * c) / Z + 1 := by
  choose h hh hceil using fun k => tsCeil_spec (Z := Z) hc B k
  let y : ℕ → ℕ := fun k => D + d * tsCeil Z c B k
  let w : ℕ → ℕ := fun k => c * (y k % Z - x) + d * (c - h k)
  have hid : ∀ k, x ≤ y k % Z →
      w k + c * x + c * Z * (y k / Z) = c * D + d * B + d * c + Z * (d * k) := by
    intro k hx
    have h1 := Nat.div_add_mod (y k) Z
    have h2 := hceil k
    have h3 := hh k
    have hy : y k = D + d * tsCeil Z c B k := rfl
    zify [hx, h3.le] at h1 h2 hy ⊢
    simp only [w]
    push_cast [hx, h3.le]
    linear_combination (c : ℤ) * h1 + (c : ℤ) * hy + (d : ℤ) * h2
  show ((Finset.range c).filter (fun k => x ≤ y k % Z ∧ y k % Z < x + lam)).card ≤ _
  set s := (Finset.range c).filter (fun k => x ≤ y k % Z ∧ y k % Z < x + lam)
  have hinj : Set.InjOn w s := by
    intro k hk k' hk' heq
    simp only [s, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk hk'
    have e1 := hid k hk.2.1
    have e2 := hid k' hk'.2.1
    have e3 : Z * (d * k + c * (y k' / Z)) = Z * (d * k' + c * (y k / Z)) := by
      rw [heq] at e1
      nlinarith
    have e4 := Nat.eq_of_mul_eq_mul_left hZ e3
    have e5 : c * d * k ≡ c * d * k' [MOD c] := by
      simp [Nat.ModEq, Nat.mul_assoc, Nat.mul_mod_right]
    have e6 : d * k ≡ d * k' [MOD c] := by
      have : d * k % c = d * k' % c := by
        have := congrArg (· % c) e4
        simpa [Nat.add_mul_mod_self_left] using this
      exact this
    have e7 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hcd) e6
    exact Nat.ModEq.eq_of_lt_of_lt e7 hk.1 hk'.1
  have himage := card_le_of_modEq (Λ := c * lam + d * c) (Z := Z) (s.image w)
    (by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      simp only [s, Finset.mem_filter, Finset.mem_range] at hk
      have hk1 : x ≤ y k % Z := hk.2.1
      have hk2 : y k % Z < x + lam := hk.2.2
      have h1 : y k % Z - x < lam := by omega
      have h2 : c * (y k % Z - x) < c * lam := Nat.mul_lt_mul_of_pos_left h1 hc
      have h3 : d * (c - h k) ≤ d * c := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      simp only [w]
      omega)
    (by
      intro u hu u' hu'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hu'
      simp only [s, Finset.mem_filter, Finset.mem_range] at hk hk'
      have e1 := hid k hk.2.1
      have e2 := hid k' hk'.2.1
      have m1 : (w k + c * x) % Z = (c * D + d * B + d * c) % Z := by
        have := congrArg (· % Z) e1
        rw [show c * Z * (y k / Z) = Z * (c * (y k / Z)) by ring, Nat.add_mul_mod_self_left,
          Nat.add_mul_mod_self_left] at this
        exact this
      have m2 : (w k' + c * x) % Z = (c * D + d * B + d * c) % Z := by
        have := congrArg (· % Z) e2
        rw [show c * Z * (y k' / Z) = Z * (c * (y k' / Z)) by ring, Nat.add_mul_mod_self_left,
          Nat.add_mul_mod_self_left] at this
        exact this
      exact Nat.ModEq.add_right_cancel' (c * x) (m1.trans m2.symm))
  rw [Finset.card_image_of_injOn hinj] at himage
  exact himage

/-- The reset-avoiding window words. -/
def tsAvoidWords {q r : ℕ} (z : DigitBlock q r) (L : ℕ) : Finset (Fin (q ^ L)) :=
  Finset.univ.filter fun w => AvoidsReset z (finFunctionFinEquiv.symm w)

/-- The reset-avoiding window words have the reset-failure proportion. -/
theorem card_tsAvoidWords_le {q r : ℕ} (hq : 0 < q) (z : DigitBlock q r) (L : ℕ) :
    ((tsAvoidWords z L).card : ℝ) ≤ resetProbability q r L * (q ^ L : ℕ) := by
  have h := translated_segment_reset_fraction (R := q ^ L) (cut := 1) (pow_pos hq L)
    Nat.one_pos hq L (by rw [mul_one]) 0 z
  have hpos : (0 : ℝ) < (q ^ L : ℕ) := by exact_mod_cast pow_pos hq L
  have heq : (Finset.univ.filter fun d : Fin (q ^ L) => AvoidsReset z
      (finFunctionFinEquiv.symm (integerSegment 1 (q ^ L) (pow_pos hq L) (d.val + 0)))) =
      tsAvoidWords z L := by
    unfold tsAvoidWords
    congr 1
    funext d
    congr 2
    apply Fin.ext
    simp [integerSegment, Nat.mod_eq_of_lt d.isLt]
  rw [heq, div_le_iff₀ hpos] at h
  exact h

theorem cell_aux (n Z₀ X r : ℕ) (h1 : X * Z₀ + r = n) (h2 : r < Z₀) :
    X * Z₀ ≤ n ∧ n < X * Z₀ + Z₀ := by omega

theorem edge_aux (n Z₀ X r mgn : ℕ) (h1 : X * Z₀ + r = n) (h2 : r < Z₀) (h3 : Z₀ ≤ r + mgn)
    (h4 : mgn ≤ Z₀) : X * Z₀ + (Z₀ - mgn) ≤ n ∧ n < X * Z₀ + (Z₀ - mgn) + mgn := by omega

/-- Paper, proof of `b:two-slopes`: the residues `k < c` for which the middle test fails at
`D + d⌈(B + Z k)/c⌉` are few. -/
theorem card_residue_bad {q r : ℕ} (hq : 0 < q) (z : DigitBlock q r) {ell L c d : ℕ}
    (hL : L ≤ ell) (hc : 0 < c) (hcd : Nat.Coprime d c) (B D mgn : ℕ)
    (hmgn : mgn ≤ q ^ (ell - L)) :
    ((Finset.range c).filter (fun k =>
      ¬ TSMidGood z hq ell L mgn (D + d * tsCeil (q ^ ell) c B k))).card ≤
      (tsAvoidWords z L).card * ((c * q ^ (ell - L) + d * c) / q ^ ell + 1) +
        q ^ L * ((c * mgn + d * c) / q ^ ell + 1) := by
  have hZ₀ : 0 < q ^ (ell - L) := pow_pos hq _
  have hZ : q ^ ell = q ^ (ell - L) * q ^ L := by rw [← pow_add]; congr 1; omega
  have hZpos : 0 < q ^ ell := pow_pos hq _
  let y : ℕ → ℕ := fun k => D + d * tsCeil (q ^ ell) c B k
  let cell : Fin (q ^ L) → Finset ℕ := fun w => (Finset.range c).filter (fun k =>
    w.val * q ^ (ell - L) ≤ y k % q ^ ell ∧
      y k % q ^ ell < w.val * q ^ (ell - L) + q ^ (ell - L))
  let edge : Fin (q ^ L) → Finset ℕ := fun w => (Finset.range c).filter (fun k =>
    w.val * q ^ (ell - L) + (q ^ (ell - L) - mgn) ≤ y k % q ^ ell ∧
      y k % q ^ ell < w.val * q ^ (ell - L) + (q ^ (ell - L) - mgn) + mgn)
  have hsub : (Finset.range c).filter (fun k => ¬ TSMidGood z hq ell L mgn (y k)) ⊆
      (tsAvoidWords z L).biUnion cell ∪ Finset.univ.biUnion edge := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkc, hbad⟩ := hk
    have hdiv : y k / q ^ (ell - L) % q ^ L = y k % q ^ ell / q ^ (ell - L) := by
      rw [hZ, Nat.mod_mul_right_div_self]
    have hwlt : y k % q ^ ell / q ^ (ell - L) < q ^ L := by
      rw [← hdiv]; exact Nat.mod_lt _ (pow_pos hq L)
    let w : Fin (q ^ L) := ⟨y k % q ^ ell / q ^ (ell - L), hwlt⟩
    have hw1 := Nat.div_add_mod (y k % q ^ ell) (q ^ (ell - L))
    have hw2 := Nat.mod_lt (y k % q ^ ell) hZ₀
    have hmodmod : y k % q ^ ell % q ^ (ell - L) = y k % q ^ (ell - L) :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow q (by omega))
    have hseg : integerSegment (q ^ (ell - L)) (q ^ L) (pow_pos hq L) (y k) = w := by
      apply Fin.ext
      exact hdiv
    have hw1' : y k % q ^ ell / q ^ (ell - L) * q ^ (ell - L) + y k % q ^ (ell - L) =
        y k % q ^ ell := by rw [Nat.mul_comm, ← hmodmod]; exact hw1
    have hw2' : y k % q ^ (ell - L) < q ^ (ell - L) := Nat.mod_lt _ hZ₀
    by_cases havoid : AvoidsReset z (finFunctionFinEquiv.symm w)
    · apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨w, ?_, ?_⟩
      · simp only [tsAvoidWords, Finset.mem_filter, Finset.mem_univ, true_and]
        exact havoid
      · simp only [cell, Finset.mem_filter, Finset.mem_range]
        exact ⟨hkc, cell_aux _ _ _ _ hw1' hw2'⟩
    · have hmargin : ¬ (y k % q ^ (ell - L) + mgn < q ^ (ell - L)) := by
        intro hm
        apply hbad
        refine ⟨?_, hm⟩
        rw [hseg]
        exact havoid
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨w, Finset.mem_univ _, ?_⟩
      simp only [edge, Finset.mem_filter, Finset.mem_range]
      exact ⟨hkc, edge_aux _ _ _ _ _ hw1' hw2' (by omega) hmgn⟩
  calc ((Finset.range c).filter (fun k =>
        ¬ TSMidGood z hq ell L mgn (D + d * tsCeil (q ^ ell) c B k))).card
      ≤ ((tsAvoidWords z L).biUnion cell ∪ Finset.univ.biUnion edge).card :=
        Finset.card_le_card hsub
    _ ≤ ((tsAvoidWords z L).biUnion cell).card + (Finset.univ.biUnion edge).card :=
        Finset.card_union_le _ _
    _ ≤ (∑ w ∈ tsAvoidWords z L, (cell w).card) + ∑ w, (edge w).card :=
        add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ (∑ _w ∈ tsAvoidWords z L, ((c * q ^ (ell - L) + d * c) / q ^ ell + 1)) +
          ∑ _w : Fin (q ^ L), ((c * mgn + d * c) / q ^ ell + 1) := by
        apply add_le_add
        · exact Finset.sum_le_sum fun w _ =>
            card_residue_interval hZpos hc hcd B D (w.val * q ^ (ell - L)) (q ^ (ell - L))
        · exact Finset.sum_le_sum fun w _ =>
            card_residue_interval hZpos hc hcd B D _ mgn
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, smul_eq_mul]

/-- Paper, proof of `b:two-slopes`: the proportion of residues `k < c` failing the middle test
at one offset is at most `p_L + (mgn + 2c)/Z₀ + 2 q^L / c`. -/
theorem residue_bad_fraction {q r : ℕ} (hq : 0 < q) (z : DigitBlock q r) {ell L c d : ℕ}
    (hL : L ≤ ell) (hc : 0 < c) (hdc : d ≤ c) (hcd : Nat.Coprime d c) (B D mgn : ℕ)
    (hmgn : mgn ≤ q ^ (ell - L)) :
    (((Finset.range c).filter (fun k =>
      ¬ TSMidGood z hq ell L mgn (D + d * tsCeil (q ^ ell) c B k))).card : ℝ) / c ≤
      resetProbability q r L + ((mgn : ℝ) + 2 * c) / (q ^ (ell - L) : ℕ) +
        2 * (q ^ L : ℕ) / c := by
  have hcount := card_residue_bad hq z hL hc hcd B D mgn hmgn
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hZ₀R : (0 : ℝ) < (q ^ (ell - L) : ℕ) := by exact_mod_cast pow_pos hq _
  have hqLR : (0 : ℝ) < (q ^ L : ℕ) := by exact_mod_cast pow_pos hq _
  have hZ : ((q ^ ell : ℕ) : ℝ) = (q ^ (ell - L) : ℕ) * (q ^ L : ℕ) := by
    rw [← Nat.cast_mul, ← pow_add]; congr 2; omega
  have hp := resetProbability_le_one hq r L
  have hp0 : 0 ≤ resetProbability q r L := resetProbability_nonneg hq r L
  have hW := card_tsAvoidWords_le hq z L
  have hdcR : (d : ℝ) ≤ c := by exact_mod_cast hdc
  have hdiv1 : (((c * q ^ (ell - L) + d * c) / q ^ ell : ℕ) : ℝ) ≤
      ((c : ℝ) * (q ^ (ell - L) : ℕ) + c * c) / ((q ^ (ell - L) : ℕ) * (q ^ L : ℕ)) := by
    rw [← hZ]
    refine (Nat.cast_div_le).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) c]
  have hdiv2 : (((c * mgn + d * c) / q ^ ell : ℕ) : ℝ) ≤
      ((c : ℝ) * mgn + c * c) / ((q ^ (ell - L) : ℕ) * (q ^ L : ℕ)) := by
    rw [← hZ]
    refine (Nat.cast_div_le).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) c]
  have hcountR : (((Finset.range c).filter (fun k =>
      ¬ TSMidGood z hq ell L mgn (D + d * tsCeil (q ^ ell) c B k))).card : ℝ) ≤
      (tsAvoidWords z L).card *
          (((c : ℝ) * (q ^ (ell - L) : ℕ) + c * c) / ((q ^ (ell - L) : ℕ) * (q ^ L : ℕ)) + 1) +
        (q ^ L : ℕ) * (((c : ℝ) * mgn + c * c) / ((q ^ (ell - L) : ℕ) * (q ^ L : ℕ)) + 1) := by
    have h : (((Finset.range c).filter (fun k =>
        ¬ TSMidGood z hq ell L mgn (D + d * tsCeil (q ^ ell) c B k))).card : ℝ) ≤
        ((tsAvoidWords z L).card : ℝ) * ((((c * q ^ (ell - L) + d * c) / q ^ ell : ℕ) : ℝ) + 1) +
          ((q ^ L : ℕ) : ℝ) * ((((c * mgn + d * c) / q ^ ell : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcount
    refine h.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [div_le_iff₀ hcR]
  refine hcountR.trans ?_
  set W := ((tsAvoidWords z L).card : ℝ)
  set Z₀ := ((q ^ (ell - L) : ℕ) : ℝ)
  set P := ((q ^ L : ℕ) : ℝ)
  have hW' : W ≤ resetProbability q r L * P := hW
  have e1 : (c * Z₀ + c * c) / (Z₀ * P) + 1 = c / P + c * c / (Z₀ * P) + 1 := by
    field_simp
  have e2 : P * ((c * mgn + c * c) / (Z₀ * P) + 1) = c * (mgn + c) / Z₀ + P := by
    field_simp
  rw [e1, e2]
  have hWP : W * (c / P + c * c / (Z₀ * P) + 1) ≤
      resetProbability q r L * c + c * c / Z₀ + P := by
    have hW0 : 0 ≤ W := Nat.cast_nonneg _
    calc W * (c / P + c * c / (Z₀ * P) + 1)
        ≤ resetProbability q r L * P * (c / P + c * c / (Z₀ * P) + 1) :=
          mul_le_mul_of_nonneg_right hW' (by positivity)
      _ = resetProbability q r L * c + resetProbability q r L * (c * c / Z₀) +
            resetProbability q r L * P := by
          field_simp
      _ ≤ resetProbability q r L * c + c * c / Z₀ + P := by
          have h1 : resetProbability q r L * (c * c / Z₀) ≤ c * c / Z₀ := by
            have : 0 ≤ c * c / Z₀ := by positivity
            nlinarith
          have h2 : resetProbability q r L * P ≤ P := by nlinarith
          linarith
  have hfinal : resetProbability q r L * c + c * c / Z₀ + P + (c * (mgn + c) / Z₀ + P) =
      (resetProbability q r L + ((mgn : ℝ) + 2 * c) / Z₀ + 2 * P / c) * c := by
    field_simp
    ring
  linarith

/-- Paper, proof of `b:two-slopes`: one residue `k < c` passes the middle tests of all
offsets of slope `d` simultaneously. -/
theorem exists_common_residue {O : Type*} [Fintype O] {q : ℕ} (hq : 0 < q) {r : O → ℕ}
    (z : (o : O) → DigitBlock q (r o)) {ell L c d : ℕ} (hL : L ≤ ell) (hc : 0 < c)
    (hdc : d ≤ c) (hcd : Nat.Coprime d c) (B mgn : ℕ) (hmgn : mgn ≤ q ^ (ell - L))
    (D : O → ℕ)
    (hsum : ∑ o, (resetProbability q (r o) L + ((mgn : ℝ) + 2 * c) / (q ^ (ell - L) : ℕ) +
      2 * (q ^ L : ℕ) / c) < 1) :
    ∃ k, k < c ∧ ∀ o, TSMidGood (z o) hq ell L mgn (D o + d * tsCeil (q ^ ell) c B k) := by
  let bad : O → Finset ℕ := fun o => (Finset.range c).filter (fun k =>
    ¬ TSMidGood (z o) hq ell L mgn (D o + d * tsCeil (q ^ ell) c B k))
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcard : ((Finset.univ.biUnion bad).card : ℝ) < c := by
    have h1 : ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ o, ((bad o).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ o, ((bad o).card : ℝ) ≤ c * (resetProbability q (r o) L +
        ((mgn : ℝ) + 2 * c) / (q ^ (ell - L) : ℕ) + 2 * (q ^ L : ℕ) / c) := by
      intro o
      have h := residue_bad_fraction hq (z o) hL hc hdc hcd B (D o) mgn hmgn
      rw [div_le_iff₀ hcR] at h
      linarith
    calc ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ o, ((bad o).card : ℝ) := h1
      _ ≤ ∑ o, c * (resetProbability q (r o) L +
          ((mgn : ℝ) + 2 * c) / (q ^ (ell - L) : ℕ) + 2 * (q ^ L : ℕ) / c) :=
          Finset.sum_le_sum fun o _ => h2 o
      _ = c * ∑ o, (resetProbability q (r o) L +
          ((mgn : ℝ) + 2 * c) / (q ^ (ell - L) : ℕ) + 2 * (q ^ L : ℕ) / c) := by
          rw [Finset.mul_sum]
      _ < c * 1 := mul_lt_mul_of_pos_left hsum hcR
      _ = c := mul_one _
  have hlt : (Finset.univ.biUnion bad).card < (Finset.range c).card := by
    rw [Finset.card_range]
    exact_mod_cast hcard
  obtain ⟨k, hk, hknot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨k, Finset.mem_range.mp hk, fun o => ?_⟩
  by_contra hbad
  apply hknot
  exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨hk, hbad⟩⟩

/-! ### The top mesh -/

/-- The top test as an original reset test on `Fin (q^R)`. -/
def tsTopTest (q R L : ℕ) (hq : 0 < q) (hLR : L ≤ R) : OriginalResetTest (q ^ R) q L where
  cut := q ^ (R - L)
  cut_pos := pow_pos hq _
  segment_dvd := by rw [← pow_add, Nat.add_sub_of_le hLR]
  shift := 0
  margin := 1

/-- Paper, proof of `b:two-slopes`: one top choice `v < q^R` passes the top tests of all labels
of slopes prime to `q` simultaneously. -/
theorem exists_common_top {O : Type*} [Fintype O] {q : ℕ} (hq : 0 < q) {r : O → ℕ}
    (z : (o : O) → DigitBlock q (r o)) (R L : ℕ) (hLR : L ≤ R) (e : O → ℕ)
    (he : ∀ o, Nat.Coprime (e o) q) (H : O → ℕ)
    (hsum : ∑ o, (resetProbability q (r o) L + (1 : ℝ) / (q ^ (R - L) : ℕ)) < 1) :
    ∃ v, v < q ^ R ∧ ∀ o, TSTopGood (z o) hq R L ((H o + e o * v) % q ^ R) := by
  have hQ : 0 < q ^ R := pow_pos hq R
  let T := tsTopTest q R L hq hLR
  let ybad : O → Finset (Fin (q ^ R)) := fun o => Finset.univ.filter fun y => ¬ T.Good hq (z o) y
  let f : O → ℕ → ℕ := fun o v => (H o + e o * v) % q ^ R
  let bad : O → Finset ℕ := fun o => (Finset.range (q ^ R)).filter fun v =>
    ¬ TSTopGood (z o) hq R L (f o v)
  have hbad_card : ∀ o, (bad o).card ≤ (ybad o).card := by
    intro o
    apply Finset.card_le_card_of_injOn (fun v => (⟨f o v, Nat.mod_lt _ hQ⟩ : Fin (q ^ R)))
    · intro v hv
      simp only [bad, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv
      simp only [ybad, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      intro hgood
      apply hv.2
      have hseg : T.word hq ⟨f o v, Nat.mod_lt _ hQ⟩ = finFunctionFinEquiv.symm
          (integerSegment (q ^ (R - L)) (q ^ L) (pow_pos hq L) (f o v)) := by
        simp only [OriginalResetTest.word, T, tsTopTest, Nat.add_zero]
      exact ⟨by rw [← hseg]; exact hgood.1, by simpa [T, tsTopTest] using hgood.2⟩
    · intro v hv v' hv' heq
      simp only [bad, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv hv'
      have h1 : H o + e o * v ≡ H o + e o * v' [MOD q ^ R] := by
        have := congrArg Fin.val heq
        exact this
      have h2 := Nat.ModEq.add_left_cancel' (H o) h1
      have hcop : Nat.gcd (q ^ R) (e o) = 1 := by
        rw [Nat.gcd_comm]
        exact Nat.Coprime.pow_right R (he o)
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hcop h2) hv.1 hv'.1
  have hfrac : ∀ o, ((ybad o).card : ℝ) ≤
      (q ^ R : ℕ) * (resetProbability q (r o) L + (1 : ℝ) / (q ^ (R - L) : ℕ)) := by
    intro o
    have h := T.failure_fraction hQ hq (z o)
    have hQR : (0 : ℝ) < (q ^ R : ℕ) := by exact_mod_cast hQ
    rw [div_le_iff₀ hQR] at h
    have heq : (T.margin : ℝ) / (T.cut : ℝ) = (1 : ℝ) / (q ^ (R - L) : ℕ) := by
      simp [T, tsTopTest]
    rw [heq] at h
    linarith
  have hQR : (0 : ℝ) < (q ^ R : ℕ) := by exact_mod_cast hQ
  have hcard : ((Finset.univ.biUnion bad).card : ℝ) < (q ^ R : ℕ) := by
    have h1 : ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ o, ((bad o).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ o, ((bad o).card : ℝ) := h1
      _ ≤ ∑ o, (q ^ R : ℕ) * (resetProbability q (r o) L + (1 : ℝ) / (q ^ (R - L) : ℕ)) :=
          Finset.sum_le_sum fun o _ => (Nat.cast_le.mpr (hbad_card o)).trans (hfrac o)
      _ = (q ^ R : ℕ) * ∑ o, (resetProbability q (r o) L + (1 : ℝ) / (q ^ (R - L) : ℕ)) := by
          rw [Finset.mul_sum]
      _ < (q ^ R : ℕ) * 1 := mul_lt_mul_of_pos_left hsum hQR
      _ = (q ^ R : ℕ) := mul_one _
  have hlt : (Finset.univ.biUnion bad).card < (Finset.range (q ^ R)).card := by
    rw [Finset.card_range]
    exact_mod_cast hcard
  obtain ⟨v, hv, hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨v, Finset.mem_range.mp hv, fun o => ?_⟩
  by_contra hbad
  apply hvnot
  exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hv, hbad⟩⟩

end GelfondSarnak.ArithmeticTools
