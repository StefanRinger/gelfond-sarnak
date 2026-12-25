import GelfondSarnak.Pisot.Torus
import GelfondSarnak.Pisot.FiniteTail

/-!
# The legal coding of actual inputs (Appendix C, Lemma `c:solenoid-code`, (c:code-formula))

For an input `x ≥ 0` and a cut `h`:

* `Y_h(x) = ∑_{i ≥ h} e_i β^{i−h}`, the value of the genuine greedy digits at the places `≥ h`
  (`Yh`), and the physical remainder `r_h(x) = x/β^h − Y_h(x)` (`rh`);
* `r_h(x) = T^n(x/β^{K+1})` is a `β`-transformation iterate, hence `0 ≤ r_h < 1`, and it lies
  below the cap after the high digits (`rh_eq_iterate`, `rh_lt_capAfter`);
* `Y_h(x) ∈ ℤ[β]`, its conjugates are bounded by `⌊β⌋/(1 − |σ(β)|)` (`Yh_mem`,
  `norm_emb_hornerK_le`);
* the lift `(−r_h, y_h)` of `p_h(x) = (−β^{−h}x, 0) (mod 𝓛)`: in power-basis coordinates
  `physPoint(−x/β^h) + c`, `c` the integer coordinates of `Y_h(x)`, has physical value `−r_h(x)`
  and conjugates `σ(Y_h(x))` (`exists_lift`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

variable {β : ℝ}

/-- The top index used at the cut `h`. -/
def topIdx (β x : ℝ) (h : ℕ) : ℕ := max h (topPlace β x)

/-- The genuine greedy digits of `x` at the places `topIdx, …, h`, high first. -/
def highDigits (β x : ℝ) (h : ℕ) : List ℕ := digitsFromTo β x (topIdx β x h) h

/-- `Y_h(x) = ∑_{i ≥ h} e_i β^{i−h}`. -/
def Yh (β x : ℝ) (h : ℕ) : ℝ := hornerR β (highDigits β x h)

/-- The physical remainder `r_h(x) = x/β^h − Y_h(x)`. -/
def rh (β x : ℝ) (h : ℕ) : ℝ := x / β ^ h - Yh β x h

theorem lt_pow_topIdx (hβ : 1 < β) (x : ℝ) (h : ℕ) : x < β ^ (topIdx β x h + 1) :=
  (lt_pow_topPlace hβ x).trans_le (pow_le_pow_right₀ hβ.le (by unfold topIdx; omega))

theorem highDigits_eq (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    highDigits β x h = (List.range (topIdx β x h + 1 - h)).map
      fun j => ⌊β * (betaMap β)^[j] (x / β ^ (topIdx β x h + 1))⌋₊ := by
  unfold highDigits digitsFromTo
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.1 hj
  have := digitAt_eq hβ hx (i := topIdx β x h - j) (Nat.sub_le _ _) (lt_pow_topIdx hβ x h)
  rw [show topIdx β x h - (topIdx β x h - j) = j by omega] at this
  exact this.symm

/-- `r_h(x)` is an iterate of the `β`-transformation. -/
theorem rh_eq_iterate (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    rh β x h = (betaMap β)^[topIdx β x h + 1 - h] (x / β ^ (topIdx β x h + 1)) := by
  set K := topIdx β x h
  have hp : 0 < β ^ (K + 1) := pow_pos (by linarith) _
  have hy0 : 0 ≤ x / β ^ (K + 1) := div_nonneg hx hp.le
  have hy1 : x / β ^ (K + 1) < 1 := (div_lt_one hp).2 (lt_pow_topIdx hβ x h)
  have key := pow_mul_eq_horner_add (β := β) (by linarith) hy0 hy1 (K + 1 - h)
  have hhK : h ≤ K + 1 := by unfold K topIdx; omega
  have e : β ^ (K + 1 - h) * (x / β ^ (K + 1)) = x / β ^ h := by
    have hph : β ^ (K + 1) = β ^ (K + 1 - h) * β ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hhK]
    rw [hph]
    have : β ^ h ≠ 0 := pow_ne_zero _ (by linarith)
    have : β ^ (K + 1 - h) ≠ 0 := pow_ne_zero _ (by linarith)
    field_simp
  rw [e, ← highDigits_eq hβ hx h] at key
  unfold rh Yh
  linarith

theorem rh_mem (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (h : ℕ) : 0 ≤ rh β x h ∧ rh β x h < 1 := by
  rw [rh_eq_iterate hβ hx]
  have hp : 0 < β ^ (topIdx β x h + 1) := pow_pos (by linarith) _
  exact iterate_betaMap_mem (div_nonneg hx hp.le) ((div_lt_one hp).2 (lt_pow_topIdx hβ x h)) _

theorem eq_pow_mul_Yh_add (hβ : 1 < β) (x : ℝ) (h : ℕ) :
    x = β ^ h * (Yh β x h + rh β x h) := by
  unfold rh
  have : β ^ h ≠ 0 := pow_ne_zero _ (by linarith)
  field_simp
  ring

/-- The greedy iterates stay below the caps. -/
theorem iterate_lt_capAfter (hβ : 1 < β) : ∀ (n : ℕ) (t c : ℝ), 0 ≤ t → t < c → c ≤ 1 →
    (betaMap β)^[n] t < capAfter β c ((List.range n).map fun j => ⌊β * (betaMap β)^[j] t⌋₊)
  | 0, _, _, _, htc, _ => by simpa [capAfter_nil] using htc
  | n + 1, t, c, ht0, htc, hc1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, capAfter_cons,
      Function.iterate_succ_apply]
    have hbt : 0 ≤ β * t := mul_nonneg (by linarith) ht0
    have hfl : ((⌊β * t⌋₊ : ℕ) : ℝ) = ((⌊β * t⌋ : ℤ) : ℝ) := by
      rw [← Int.natCast_floor_eq_floor hbt, Int.cast_natCast]
    have hbc : β * t < β * c := mul_lt_mul_of_pos_left htc (by linarith)
    have hT0 : 0 ≤ betaMap β t := betaMap_nonneg β t
    have hT1 : betaMap β t < 1 := betaMap_lt_one β t
    have hTc : betaMap β t < capStep β c ⌊β * t⌋₊ := by
      unfold capStep
      refine lt_min hT1 ?_
      unfold betaMap
      rw [← hfl]
      linarith
    have := iterate_lt_capAfter hβ n (betaMap β t) _ hT0 hTc (min_le_left _ _)
    convert this using 3
    · rfl
    · funext j
      simp only [Function.comp_apply, Function.iterate_succ_apply]

theorem legal_highDigits (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    Legal β (highDigits β x h) :=
  legal_digitsFromTo hβ hx (by unfold topIdx; omega) (lt_pow_topIdx hβ x h)

theorem rh_lt_capAfter (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    rh β x h < capAfter β 1 (highDigits β x h) := by
  rw [rh_eq_iterate hβ hx, highDigits_eq hβ hx]
  have hp : 0 < β ^ (topIdx β x h + 1) := pow_pos (by linarith) _
  exact iterate_lt_capAfter hβ _ _ 1 (div_nonneg hx hp.le)
    ((div_lt_one hp).2 (lt_pow_topIdx hβ x h)) le_rfl

theorem highDigits_le (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    ∀ d ∈ highDigits β x h, d ≤ ⌊β⌋₊ := fun d hd =>
  Nat.le_floor (legalFrom_digit_lt (by linarith) _ 1 one_pos le_rfl
    (legal_highDigits hβ hx h) d hd).le

theorem hornerR_mem_adjoin (β : ℝ) (l : List ℕ) :
    hornerR β l ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
  induction l using List.reverseRecOn with
  | nil => exact Subalgebra.zero_mem _
  | append_singleton l d ih =>
    rw [hornerR_append]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl) ih)
      (Subalgebra.natCast_mem _ d)

theorem Yh_mem (x : ℝ) (h : ℕ) : Yh β x h ∈ Algebra.adjoin ℤ ({β} : Set ℝ) :=
  hornerR_mem_adjoin β _

/-- The conjugates of a digit string with digits `≤ ⌊β⌋` are bounded by `⌊β⌋/(1 − |σ(β)|)`. -/
theorem norm_emb_hornerK_le [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (σ : Emb β)
    (hσ : σ ≠ realEmb β) {l : List ℕ} (hl : ∀ d ∈ l, d ≤ ⌊β⌋₊) :
    ‖σ (hornerK β l)‖ ≤ ⌊β⌋₊ * (1 - ‖σ (gen β)‖)⁻¹ := by
  rw [emb_hornerK]
  exact norm_foldl_le (norm_emb_gen_lt_one hP σ hσ) l hl

/-- (c:code-formula) for actual inputs: the lift `(−r_h, y_h)` of `p_h(x)`. In power-basis
coordinates it is `physPoint(−x/β^h) + c` with `c` the integer coordinates of `Y_h(x)`; its
physical value is `−r_h(x)` and its conjugates are `σ(Y_h(x))`. -/
theorem exists_lift [Fact (IsIntegral ℤ β)] (x : ℝ) (h : ℕ) :
    ∃ c : Fin (dimP β) → ℤ, ofCoords β c = hornerK β (highDigits β x h) ∧
      phys β (physPoint β (-(x / β ^ h)) + fun k => (c k : ℝ)) = -rh β x h ∧
      ∀ σ : Emb β, σ ≠ realEmb β →
        conjF β σ (physPoint β (-(x / β ^ h)) + fun k => (c k : ℝ)) =
          σ (hornerK β (highDigits β x h)) := by
  obtain ⟨c, hc⟩ := exists_int_coords (β := β) (Yh_mem (β := β) x h)
  have hco : ofCoords β c = hornerK β (highDigits β x h) := by
    apply Subtype.val_injective
    show ((ofCoords β c : Fld β) : ℝ) = ((hornerK β (highDigits β x h) : Fld β) : ℝ)
    rw [coe_ofCoords, coe_hornerK, ← hc]
    rfl
  refine ⟨c, hco, ?_, fun σ hσ => ?_⟩
  · rw [phys_lift, ← hc]
    unfold rh
    ring
  · rw [conjF_lift σ hσ, hco]

end

end GelfondSarnak.Pisot
