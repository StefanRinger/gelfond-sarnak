import GelfondSarnak.PisotNumeration.CTermMinor

/-!
# Minor arcs on a whole initial segment

Paper, Lemma `c:table-modes` (proof): "the leading-coefficient minor-arc lemmas give
`O(X^{1−η₀})` for each such mode, uniformly in classes, shifts and endpoints. The omitted initial
range costs `O(X^{9/10} log(2X))`."

If the leading coefficient `α_D` of `Q` satisfies `|α_D − a/q| ≥ γq^{−d}` for all `q ≤ R` and
`R^{d+1} < γY₀`, then on every `[lower, upper] ⊆ [1, X]`
`|∑ h(n)e(Q(n))| ≤ Y₀(1 + log 2X) + 2(1 + log 2X) K X (1 + log 2X)^A (R^{−c} + Y₀^{−1/4})`:
the range below `Y₀` is estimated trivially and the range above it is cut into the blocks
`[Y₀2^i, Y₀2^{i+1})`, on each of which `cterm_minor_five` applies.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Arithmetic Polynomial Finset

/-- The block `[Y₀2^i, Y₀2^{i+1}) ∩ [lower, upper]` as a summation interval at scale `Y₀2^i`. -/
def ctermBlock (Y0 : ℝ) (lower upper i : ℕ) : SummationInterval (Y0 * 2 ^ i) where
  indices := (Icc lower upper).filter fun n => Y0 * 2 ^ i ≤ (n : ℝ) ∧ (n : ℝ) < Y0 * 2 ^ (i + 1)
  orderConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at hx hy ⊢
    obtain ⟨hz1, hz2⟩ := hz
    have h1 : (x : ℝ) ≤ z := by exact_mod_cast hz1
    have h2 : (z : ℝ) ≤ y := by exact_mod_cast hz2
    exact ⟨⟨by omega, by omega⟩, by linarith [hx.2.1], by linarith [hy.2.2]⟩
  lower n hn := (mem_filter.1 hn).2.1
  upper n hn := by have := (mem_filter.1 hn).2.2; rw [pow_succ] at this; linarith

theorem cterm_log2_count {X Y0 : ℝ} (hY0 : 1 ≤ Y0) (hX : Y0 ≤ X) :
    ((Nat.log 2 ⌊X / Y0⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (2 * X)) := by
  have hX1 : 1 ≤ X := by linarith
  have hm : 1 ≤ ⌊X / Y0⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by linarith)]; linarith)
  have hpow := Nat.pow_log_le_self 2 (show ⌊X / Y0⌋₊ ≠ 0 by omega)
  have h1 : ((2 : ℝ) ^ Nat.log 2 ⌊X / Y0⌋₊) ≤ X := by
    have : ((2 ^ Nat.log 2 ⌊X / Y0⌋₊ : ℕ) : ℝ) ≤ ⌊X / Y0⌋₊ := by exact_mod_cast hpow
    push_cast at this
    have h2 : (⌊X / Y0⌋₊ : ℝ) ≤ X / Y0 := Nat.floor_le (by positivity)
    have h3 : X / Y0 ≤ X := div_le_self (by linarith) hY0
    linarith
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hlog
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this ⊢; linarith
  have hlX : Real.log X ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
  have hlX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  push_cast
  nlinarith

theorem cterm_block_fiber {Y0 : ℝ} (hY0 : 0 < Y0) (lower upper i : ℕ) :
    ((Icc lower upper).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
        (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i) = (ctermBlock Y0 lower upper i).indices := by
  ext n
  simp only [ctermBlock, mem_filter, not_lt]
  constructor
  · rintro ⟨⟨hn, hnY⟩, hlog⟩
    have hm : ⌊(n : ℝ) / Y0⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊(n : ℝ) / Y0⌋₊ :=
        Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hY0]; linarith)
      omega
    obtain ⟨h1, h2⟩ := (Nat.log_eq_iff (Or.inr ⟨by norm_num, hm⟩)).1 hlog
    refine ⟨hn, ?_, ?_⟩
    · have := (Nat.le_floor_iff (by positivity)).1 h1
      push_cast at this
      rw [le_div_iff₀ hY0] at this; linarith
    · have := (Nat.floor_lt (by positivity)).1 h2
      push_cast at this
      rw [div_lt_iff₀ hY0] at this; linarith
  · rintro ⟨hn, h1, h2⟩
    have hY : Y0 ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    have hm : ⌊(n : ℝ) / Y0⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊(n : ℝ) / Y0⌋₊ :=
        Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hY0]; linarith)
      omega
    refine ⟨⟨hn, hY⟩, (Nat.log_eq_iff (Or.inr ⟨by norm_num, hm⟩)).2 ⟨?_, ?_⟩⟩
    · refine (Nat.le_floor_iff (by positivity)).2 ?_
      push_cast
      rw [le_div_iff₀ hY0]; linarith
    · refine (Nat.floor_lt (by positivity)).2 ?_
      push_cast
      rw [div_lt_iff₀ hY0]; linarith

/-- Paper: c:table-modes (proof): minor arcs on `[1, X]` with the initial range omitted. -/
theorem cterm_dyadic_minor (D : ℕ) (hD : 1 ≤ D) :
    ∃ (K c : ℝ) (A : ℕ), 0 < K ∧ 0 < c ∧ ∀ {X Y0 R γ : ℝ} (dd : ℕ), 3 ≤ Y0 → Y0 ≤ X →
      2 ≤ R → R ≤ Y0 → 0 < γ → R ^ (dd + 1) < γ * Y0 →
      ∀ Q : ℝ[X], Q.natDegree ≤ D →
      (∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        γ / (q : ℝ) ^ dd ≤ |Q.coeff D - (num : ℝ) / (q : ℝ)|) →
      ∀ (weight : Targets.ArithmeticWeight) (lower upper : ℕ), (upper : ℝ) ≤ X →
        ‖∑ n ∈ Icc lower upper, (weight.value n : ℂ) * e (Q.eval (n : ℝ))‖ ≤
          (Y0 + 1) * (1 + Real.log (2 * X)) +
            2 * (1 + Real.log (2 * X)) * (K * X * (1 + Real.log (2 * X)) ^ A *
              (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ))) := by
  obtain ⟨K, c, A, hK, hc, hmin⟩ := cterm_minor_five D hD
  refine ⟨K, c, A, hK, hc, ?_⟩
  intro X Y0 R γ dd hY0 hY0X hR hRY0 hγ hRγ Q hQ hgap weight lower upper hup
  have hX1 : 1 ≤ X := by linarith
  have hY00 : 0 < Y0 := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ 1 + Real.log (2 * X) := by linarith
  set f : ℕ → ℂ := fun n => (weight.value n : ℂ) * e (Q.eval (n : ℝ)) with hf
  have hfb : ∀ n : ℕ, (n : ℝ) ≤ 2 * X → ‖f n‖ ≤ 1 + Real.log (2 * X) := by
    intro n hn
    rw [hf, norm_mul, norm_e, mul_one]
    exact cterm_weight_norm_le hX1 weight n hn
  change ‖∑ n ∈ Icc lower upper, f n‖ ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (Icc lower upper) (fun n : ℕ => (n : ℝ) < Y0)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the initial range
    refine (norm_sum_le _ _).trans ?_
    have hsub : (Icc lower upper).filter (fun n : ℕ => (n : ℝ) < Y0) ⊆ range (⌊Y0⌋₊ + 1) := by
      intro n hn
      rw [mem_range]
      have := Nat.le_floor (mem_filter.1 hn).2.le
      omega
    calc _ ≤ ∑ _n ∈ (Icc lower upper).filter (fun n : ℕ => (n : ℝ) < Y0), (1 + Real.log (2 * X)) :=
          sum_le_sum fun n hn => hfb n (by linarith [(mem_filter.1 hn).2])
      _ = ((Icc lower upper).filter (fun n : ℕ => (n : ℝ) < Y0)).card * (1 + Real.log (2 * X)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Y0 + 1) * (1 + Real.log (2 * X)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have h1 := card_le_card hsub
          rw [card_range] at h1
          have h2 : ((⌊Y0⌋₊ + 1 : ℕ) : ℝ) ≤ Y0 + 1 := by
            push_cast; linarith [Nat.floor_le hY00.le]
          exact (by exact_mod_cast h1 : (_ : ℝ) ≤ ((⌊Y0⌋₊ + 1 : ℕ) : ℝ)).trans h2
  · -- the blocks above `Y0`
    set Nb := Nat.log 2 ⌊X / Y0⌋₊ + 1 with hNb
    have hmaps : ∀ n ∈ (Icc lower upper).filter (fun n : ℕ => ¬ (n : ℝ) < Y0),
        Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ ∈ range Nb := by
      intro n hn
      rw [mem_range, hNb, Nat.lt_succ_iff]
      refine Nat.log_mono_right (Nat.floor_le_floor ?_)
      have hnu : (n : ℝ) ≤ upper := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hn).1).2
      exact div_le_div_of_nonneg_right (by linarith) hY00.le
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans ?_
    have hblock : ∀ i ∈ range Nb,
        ‖∑ n ∈ ((Icc lower upper).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
            (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i), f n‖ ≤
          K * X * (1 + Real.log (2 * X)) ^ A * (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)) := by
      intro i hi
      rw [cterm_block_fiber hY00]
      set Y := Y0 * 2 ^ i with hY
      have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      have hYY0 : Y0 ≤ Y := by rw [hY]; nlinarith
      have hYX : Y ≤ X := by
        have hi' : i ≤ Nat.log 2 ⌊X / Y0⌋₊ := by rw [mem_range] at hi; omega
        have hm : ⌊X / Y0⌋₊ ≠ 0 := by
          have : 1 ≤ ⌊X / Y0⌋₊ :=
            Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hY00]; linarith)
          omega
        have h1 : 2 ^ i ≤ ⌊X / Y0⌋₊ :=
          (Nat.pow_le_pow_right (by norm_num) hi').trans (Nat.pow_log_le_self 2 hm)
        have h2 : ((2 ^ i : ℕ) : ℝ) ≤ X / Y0 :=
          (by exact_mod_cast h1 : ((2 ^ i : ℕ) : ℝ) ≤ ⌊X / Y0⌋₊).trans (Nat.floor_le (by positivity))
        push_cast at h2
        rw [le_div_iff₀ hY00] at h2
        rw [hY]; linarith
      have hminor : ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
          R < |Q.coeff D - (num : ℝ) / (q : ℝ)| * Y ^ D := by
        intro num q hq1 hqR
        have hg := hgap num q hq1 hqR
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
        have hqd : (q : ℝ) ^ dd ≤ R ^ dd := pow_le_pow_left₀ hq0.le hqR dd
        have hRd : 0 < R ^ dd := by positivity
        have h1 : γ / R ^ dd ≤ |Q.coeff D - (num : ℝ) / (q : ℝ)| :=
          (div_le_div_of_nonneg_left hγ.le (by positivity) hqd).trans hg
        have hYD : Y ≤ Y ^ D := by
          have : 1 ≤ Y := by linarith
          calc Y = Y ^ 1 := (pow_one Y).symm
            _ ≤ Y ^ D := pow_le_pow_right₀ this hD
        have h2 : R < γ / R ^ dd * Y0 := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ hRd, ← pow_succ']
          linarith
        have h3 : γ / R ^ dd * Y0 ≤ |Q.coeff D - (num : ℝ) / (q : ℝ)| * Y ^ D := by
          have : 0 ≤ γ / R ^ dd := by positivity
          calc γ / R ^ dd * Y0 ≤ γ / R ^ dd * Y ^ D :=
                mul_le_mul_of_nonneg_left (hYY0.trans hYD) this
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
        linarith
      have hb := hmin (X := Y) (R := R) (by linarith) hR (by linarith) Q hQ hminor
        (ctermBlock Y0 lower upper i) weight
      refine hb.trans ?_
      have hlogY : Real.log (2 * Y) ≤ Real.log (2 * X) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlY0 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
      have hpowA : (1 + Real.log (2 * Y)) ^ A ≤ (1 + Real.log (2 * X)) ^ A :=
        pow_le_pow_left₀ (by linarith) (by linarith) A
      have hYq : Y ^ (-1 / 4 : ℝ) ≤ Y0 ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hY00 hYY0 (by norm_num)
      have hRc : 0 ≤ R ^ (-c) := Real.rpow_nonneg (by linarith) _
      have hYq0 : 0 ≤ Y ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      gcongr
    calc _ ≤ ∑ _i ∈ range Nb, K * X * (1 + Real.log (2 * X)) ^ A *
          (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)) := sum_le_sum hblock
      _ = (Nb : ℝ) * (K * X * (1 + Real.log (2 * X)) ^ A * (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ))) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (cterm_log2_count (by linarith) hY0X) ?_
          have hRc : 0 ≤ R ^ (-c) := Real.rpow_nonneg (by linarith) _
          have hYq0 : 0 ≤ Y0 ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
          positivity

end GelfondSarnak.PisotNumeration
