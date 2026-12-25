import GelfondSarnak.LocalLaws.MixedSmoothB

/-!
# Mixed laws: the ordinary digit readout on `𝕋`

Paper, Section `cllt:jointcentral`, Paragraph "Smoothed digits and absolute Fourier sums":
"For an ordinary digit take `g(x) = ⌊q{x}⌋` on `𝕋`. [...] `∫ g = μ_q`. [...] The ordinary
Fourier coefficients have absolute sum `O_q(1 + log D₁)` by integrating the step function on
each interval."

This file proves, for the normalized readout `mixedOrdRd q = g/q` on `𝕋 = 𝕋^{Fin 1}`:
* `mixedOrdRd_read`: `g(v/q^j) = d_{j-1}(v)` (the readout identity);
* `mixedOrdRd_thick`: its jump set has `|Γ_δ| ≤ 2qδ`;
* `mixedOrdRd_mean`: `∫ g/q = (q-1)/(2q)`, i.e. `∫ g = μ_q`;
* `mixedOrdRd_mass`: `∑_{|c| ≤ K} |ĝ(c)/q| ≤ 4(1 + log(K + 1))`;
* `mixedOrd_model_coeff`: the Fourier sums of the uniform points `V/q^j`, `V < q^J`, vanish
  at nonzero frequencies `|c| < q^j`, `j ≤ J`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration UnitAddTorus

/-- Paper: `g(x)/q = ⌊q{x}⌋/q`, the normalized ordinary digit readout on `𝕋`. -/
def mixedOrdRd (q : ℕ) (x : UnitAddTorus (Fin 1)) : ℂ :=
  ((⌊(q : ℝ) * ostLiftT x 0⌋₊ : ℕ) : ℂ) / q

/-- The readout as a function of a lift. -/
def mixedOrdF (q : ℕ) (y : Fin 1 → ℝ) : ℂ :=
  ((⌊(q : ℝ) * Int.fract (y 0)⌋₊ : ℕ) : ℂ) / q

theorem mixedOrdRd_proj (q : ℕ) (y : Fin 1 → ℝ) : mixedOrdRd q (ostProj y) = mixedOrdF q y := by
  unfold mixedOrdRd mixedOrdF
  rw [ostLiftT_proj]

theorem mixedOrdRd_measurable (q : ℕ) : Measurable (mixedOrdRd q) := by
  unfold mixedOrdRd
  have h1 : Measurable fun x : UnitAddTorus (Fin 1) => (q : ℝ) * ostLiftT x 0 :=
    (measurable_pi_apply 0).comp ostLiftT_measurable |>.const_mul _
  have h2 : Measurable fun x : UnitAddTorus (Fin 1) => ⌊(q : ℝ) * ostLiftT x 0⌋₊ :=
    Nat.measurable_floor.comp h1
  exact (measurable_from_nat (f := fun n : ℕ => ((n : ℂ) / q))).comp h2

theorem mixed_floor_lt (q : ℕ) (hq : 1 ≤ q) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ⌊(q : ℝ) * s⌋₊ < q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Nat.floor_lt (by have := hs.1; positivity)]
  have := hs.2
  nlinarith

theorem mixedOrdRd_norm_le (q : ℕ) (hq : 1 ≤ q) (x : UnitAddTorus (Fin 1)) :
    ‖mixedOrdRd q x‖ ≤ 1 := by
  unfold mixedOrdRd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hq']
  exact_mod_cast (mixed_floor_lt q hq (ostLiftT_mem x 0)).le

/-- Paper: the readout identity `g(v/q^j) = d_{j-1}(v)`. -/
theorem mixedOrdRd_read (q : ℕ) (hq : 1 ≤ q) (v j : ℕ) (hj : 1 ≤ j) :
    mixedOrdRd q (ostProj (fun _ => (v : ℝ) / (q : ℝ) ^ j)) = (ordDigit q v (j - 1) : ℂ) / q := by
  rw [mixedOrdRd_proj]
  unfold mixedOrdF
  congr 2
  have hpow : ((q ^ j : ℕ) : ℝ) = (q : ℝ) ^ j := by push_cast; ring
  have hfr : Int.fract ((v : ℝ) / (q : ℝ) ^ j) = ((v % q ^ j : ℕ) : ℝ) / ((q ^ j : ℕ) : ℝ) := by
    rw [← hpow]; exact Int.fract_div_natCast_eq_div_natCast_mod
  have hj' : q ^ j = q ^ (j - 1) * q := by rw [← pow_succ]; congr 1; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (q : ℝ) * (((v % q ^ j : ℕ) : ℝ) / ((q ^ j : ℕ) : ℝ)) =
      ((v % q ^ j : ℕ) : ℝ) / ((q ^ (j - 1) : ℕ) : ℝ) := by
    rw [hj']; push_cast
    field_simp
  rw [hfr, e, Nat.floor_div_eq_div, ordDigit, hj', Nat.mod_mul_right_div_self]

/-! ### The jump set -/

theorem mixed_floor_const (q : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (hF : ∀ b ∈ (range q).image (fun k : ℕ => (k : ℝ) / q), ¬ (x < b ∧ b ≤ y)) (hq : 1 ≤ q) :
    ((⌊(q : ℝ) * Int.fract x⌋₊ : ℕ) : ℤ) = ((⌊(q : ℝ) * Int.fract y⌋₊ : ℕ) : ℤ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Int.fract_eq_self.2 ⟨hx, by linarith⟩, Int.fract_eq_self.2 ⟨by linarith, hy⟩]
  congr 1
  refine le_antisymm (Nat.floor_le_floor (by nlinarith)) ?_
  set k := ⌊(q : ℝ) * y⌋₊
  have hk : k < q := mixed_floor_lt q hq ⟨by linarith, hy⟩
  have hky : (k : ℝ) / q ≤ y := by
    rw [div_le_iff₀ hq0, mul_comm]; exact Nat.floor_le (by nlinarith)
  have hkx : (k : ℝ) / q ≤ x := by
    by_contra hcon
    push Not at hcon
    exact hF _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)) ⟨hcon, hky⟩
  rw [div_le_iff₀ hq0, mul_comm] at hkx
  exact Nat.le_floor hkx

/-- The jump points of the ordinary readout lie in `{k/q}`. -/
theorem mixedOrdRd_jump_sub (q : ℕ) (hq : 1 ≤ q) :
    ostJump (mixedOrdRd q) ⊆
      ((range q).image (fun k : ℕ => ostProj (fun _ : Fin 1 => (k : ℝ) / q)) : Set _) := by
  intro x hx
  by_contra hcon
  set y := ostLiftT x
  have hxy : ostProj y = x := ostProj_liftT x
  have hy0 := ostLiftT_mem x 0
  set F : Finset ℝ := (range q).image (fun k : ℕ => (k : ℝ) / q)
  have hyF : y 0 ∉ insert 0 F := by
    intro hmem
    apply hcon
    have hk : ∃ k ∈ range q, (k : ℝ) / q = y 0 := by
      rcases Finset.mem_insert.1 hmem with h | h
      · exact ⟨0, Finset.mem_range.2 hq, by rw [h]; simp⟩
      · obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1 h; exact ⟨k, hk, hk'⟩
    obtain ⟨k, hk, hk'⟩ := hk
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, hk, ?_⟩)
    rw [← hxy]
    congr 1; funext m; fin_cases m; exact hk'
  obtain ⟨ε, hε, hloc⟩ := ost_arc_local (f := fun s => ((⌊(q : ℝ) * Int.fract s⌋₊ : ℕ) : ℤ))
    (F := F) (fun x y hx hxy hy hb => mixed_floor_const q hx hxy hy hb hq) hy0.1 hy0.2 hyF
  apply ost_not_jump (f := mixedOrdRd q) (F := mixedOrdF q) (mixedOrdRd_proj q) y hε
    (fun y' hy' => ?_) (hxy ▸ hx)
  have := hloc (y' 0) (hy' 0)
  have h2 : ⌊(q : ℝ) * Int.fract (y' 0)⌋₊ = ⌊(q : ℝ) * Int.fract (y 0)⌋₊ := by
    exact_mod_cast this
  unfold mixedOrdF
  rw [h2]

/-- Paper: the boundary estimate of the ordinary readout, `|Γ_δ| ≤ 2qδ`. -/
theorem mixedOrdRd_thick (q : ℕ) (hq : 1 ≤ q) (δ : ℝ) (hδ : 0 < δ) :
    volume (Metric.thickening δ (ostJump (mixedOrdRd q))) ≤ ENNReal.ofReal (2 * q * δ) := by
  refine (measure_mono (Metric.thickening_subset_of_subset δ (mixedOrdRd_jump_sub q hq))).trans ?_
  rw [Metric.thickening_eq_biUnion_ball]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ z ∈ (range q).image (fun k : ℕ => ostProj (fun _ : Fin 1 => (k : ℝ) / q)),
        volume (Metric.ball z δ)
      ≤ ∑ _z ∈ (range q).image (fun k : ℕ => ostProj (fun _ : Fin 1 => (k : ℝ) / q)),
          ENNReal.ofReal (2 * δ) :=
        Finset.sum_le_sum fun z _ => ost_volume_ball_circle z hδ
    _ = ((range q).image (fun k : ℕ => ostProj (fun _ : Fin 1 => (k : ℝ) / q))).card •
          ENNReal.ofReal (2 * δ) := Finset.sum_const _
    _ ≤ q • ENNReal.ofReal (2 * δ) := by
        gcongr
        exact (Finset.card_image_le).trans (Finset.card_range q).le
    _ = ENNReal.ofReal (2 * q * δ) := by
        rw [nsmul_eq_mul, show (2 : ℝ) * q * δ = q * (2 * δ) by ring,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-! ### Fourier coefficients -/

theorem mixed_floor_eq_count (q : ℕ) (hq : 1 ≤ q) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ((⌊(q : ℝ) * s⌋₊ : ℕ) : ℝ) =
      ∑ k ∈ range (q - 1), if (((k + 1 : ℕ) : ℝ) / q ≤ s) then (1 : ℝ) else 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Finset.sum_boole]
  have hlt := mixed_floor_lt q hq hs
  have : (range (q - 1)).filter (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / q ≤ s) =
      range ⌊(q : ℝ) * s⌋₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [div_le_iff₀ hq0, mul_comm s, ← Nat.le_floor_iff (by have := hs.1; positivity)]
    omega
  rw [this, Finset.card_range]

/-- The one-dimensional form of the torus integral of a function on `𝕋 = 𝕋^{Fin 1}`. -/
theorem mixed_circle_integral (g : UnitAddTorus (Fin 1) → ℂ) (hg : AEStronglyMeasurable g volume)
    (G : ℝ → ℂ) (hG : ∀ y : Fin 1 → ℝ, g (ostProj y) = G (y 0)) :
    ∫ x, g x = ∫ s in Set.Ico (0 : ℝ) 1, G s := by
  rw [mixed_torus_integral g hg]
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ico (0 : ℝ) 1 =
      Set.univ.pi (fun _ : Fin 1 => Set.Ico (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_pi, Set.mem_univ,
      true_implies]
    constructor
    · intro h m; fin_cases m; exact h
    · intro h; exact h default
  rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding]
  refine setIntegral_congr_fun ?_ (fun y _ => ?_)
  · exact (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable measurableSet_Ico
  · rw [hG]; rfl

theorem mixed_ico_inter_ici {l : ℝ} (hl : 0 ≤ l) :
    Set.Ico (0 : ℝ) 1 ∩ Set.Ici l = Set.Ico l 1 := by
  ext s; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ici]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨le_trans hl h1, h2⟩, h1⟩

/-- The Fourier coefficients of the ordinary readout as a sum of interval integrals. -/
theorem mixedOrdRd_coeff (q : ℕ) (hq : 1 ≤ q) (c : Fin 1 → ℤ) :
    mFourierCoeff (mixedOrdRd q) c =
      ∑ k ∈ range (q - 1), (1 / (q : ℂ)) *
        ∫ s in Set.Ico (((k + 1 : ℕ) : ℝ) / q) 1, eR (-(s * (c 0 : ℝ))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mFourierCoeff_eq_integral_volume]
  rw [mixed_circle_integral (fun t => mFourier (-c) t * mixedOrdRd q t) (((mFourier (-c)).continuous.aestronglyMeasurable).mul
      (mixedOrdRd_measurable q).aestronglyMeasurable)
    (fun s => eR (-(s * (c 0 : ℝ))) * (((⌊(q : ℝ) * Int.fract s⌋₊ : ℕ) : ℂ) / q))
    (fun y => by
      rw [ost_mFourier_proj, mixedOrdRd_proj]
      unfold mixedOrdF
      congr 2
      simp only [Fin.sum_univ_one, Pi.neg_apply, Int.cast_neg]; ring)]
  have hcongr : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      eR (-(s * (c 0 : ℝ))) * (((⌊(q : ℝ) * Int.fract s⌋₊ : ℕ) : ℂ) / q) =
        ∑ k ∈ range (q - 1), (1 / (q : ℂ)) *
          Set.indicator (Set.Ici (((k + 1 : ℕ) : ℝ) / q)) (fun s => eR (-(s * (c 0 : ℝ)))) s := by
    intro s hs
    rw [Int.fract_eq_self.2 hs]
    have h := mixed_floor_eq_count q hq hs
    have h' : ((⌊(q : ℝ) * s⌋₊ : ℕ) : ℂ) =
        ∑ k ∈ range (q - 1), if (((k + 1 : ℕ) : ℝ) / q ≤ s) then (1 : ℂ) else 0 := by
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) h
    rw [h', Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator, Set.mem_Ici]
    split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ico hcongr]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ici,
      mixed_ico_inter_ici (by positivity)]
  · intro k _
    refine Integrable.const_mul ?_ _
    refine (integrable_indicator_iff measurableSet_Ici).2 ?_
    refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
    · rw [Measure.restrict_apply' measurableSet_Ico]
      exact (measure_mono Set.inter_subset_right).trans_lt (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) |>.ne
    · exact (Continuous.aestronglyMeasurable (by unfold eR; fun_prop))
    · exact Filter.Eventually.of_forall fun s => (ost_eR_norm _).le

/-- Paper: `∫ g = μ_q`, normalized: the mean of `g/q` is `(q-1)/(2q)`. -/
theorem mixedOrdRd_mean (q : ℕ) (hq : 1 ≤ q) :
    mFourierCoeff (mixedOrdRd q) 0 = ((((q : ℝ) - 1) / (2 * q) : ℝ) : ℂ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mixedOrdRd_coeff q hq]
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, neg_zero]
  have e0 : eR 0 = 1 := by unfold eR; simp
  have hint : ∀ k ∈ range (q - 1), ∫ s in Set.Ico (((k + 1 : ℕ) : ℝ) / q) 1, eR 0 =
      (((1 - ((k + 1 : ℕ) : ℝ) / q) : ℝ) : ℂ) := by
    intro k hk
    have hk' : ((k + 1 : ℕ) : ℝ) / q ≤ 1 := by
      rw [div_le_one hq0]; have := Finset.mem_range.1 hk; exact_mod_cast (by omega : k + 1 ≤ q)
    rw [e0, setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
    simp
  rw [Finset.sum_congr rfl fun k hk => by rw [hint k hk]]
  have hsum : ∑ k ∈ range (q - 1), ((k + 1 : ℕ) : ℝ) = (q : ℝ) * (q - 1) / 2 := by
    have h1 : ∑ k ∈ range (q - 1), ((k + 1 : ℕ) : ℝ) = ∑ k ∈ range q, (k : ℝ) := by
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      rw [Finset.sum_range_succ', Nat.add_sub_cancel]; simp
    have h2 := Finset.sum_range_id_mul_two q
    have h3 : (∑ k ∈ range q, (k : ℝ)) * 2 = (q : ℝ) * (q - 1) := by
      have : ((∑ k ∈ range q, k : ℕ) : ℝ) * 2 = ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      rw [Nat.cast_sub hq] at this
      push_cast at this
      linarith
    linarith
  have : ∑ k ∈ range (q - 1), (1 / (q : ℂ)) * (((1 - ((k + 1 : ℕ) : ℝ) / q) : ℝ) : ℂ) =
      (((1 / (q : ℝ)) * ∑ k ∈ range (q - 1), (1 - ((k + 1 : ℕ) : ℝ) / q) : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]
  rw [this]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_sub hq]
  field_simp
  ring

theorem mixedOrdRd_coeff_le (q : ℕ) (hq : 1 ≤ q) (c : Fin 1 → ℤ) :
    ‖mFourierCoeff (mixedOrdRd q) c‖ ≤ 2 / (1 + |(c 0 : ℝ)|) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mixedOrdRd_coeff q hq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ range (q - 1), ‖(1 / (q : ℂ)) *
      ∫ s in Set.Ico (((k + 1 : ℕ) : ℝ) / q) 1, eR (-(s * (c 0 : ℝ)))‖ ≤
        (1 / q) * (2 / (1 + |(c 0 : ℝ)|)) := by
    intro k hk
    have hk' : ((k + 1 : ℕ) : ℝ) / q ≤ 1 := by
      rw [div_le_one hq0]; have := Finset.mem_range.1 hk; exact_mod_cast (by omega : k + 1 ≤ q)
    have hk0 : 0 ≤ ((k + 1 : ℕ) : ℝ) / q := by positivity
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mixed_ico_integral_le hk' _).trans ?_
    set ℓ := 1 - ((k + 1 : ℕ) : ℝ) / q
    have hℓ0 : 0 ≤ ℓ := by linarith
    have hℓ1 : ℓ ≤ 1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg (c 0 : ℝ)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ((q - 1 : ℕ) : ℝ) * (1 / q) ≤ 1 := by
    rw [Nat.cast_sub hq, mul_one_div, div_le_one hq0]; simp
  calc ((q - 1 : ℕ) : ℝ) * ((1 / q) * (2 / (1 + |(c 0 : ℝ)|)))
      = (((q - 1 : ℕ) : ℝ) * (1 / q)) * (2 / (1 + |(c 0 : ℝ)|)) := by ring
    _ ≤ 1 * (2 / (1 + |(c 0 : ℝ)|)) := by gcongr
    _ = _ := one_mul _

theorem mixed_sum_torusBox_one {β : Type} [AddCommMonoid β] (K : ℕ) (F : (Fin 1 → ℤ) → β) :
    ∑ k ∈ torusBox (ι := Fin 1) K, F k = ∑ c ∈ Finset.Icc (-(K : ℤ)) K, F (fun _ => c) := by
  refine Finset.sum_nbij' (fun k => k 0) (fun c => fun _ => c) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [torusBox, Fintype.mem_piFinset] at hk ⊢
    exact hk 0
  · intro c hc
    simp only [torusBox, Fintype.mem_piFinset]
    exact fun _ => hc
  · intro k _; funext m; fin_cases m; rfl
  · intro c _; rfl
  · intro k _; congr 1; funext m; fin_cases m; rfl

/-- Paper: the absolute Fourier sum of the normalized ordinary readout is
`O(1 + log K)`. -/
theorem mixedOrdRd_mass (q : ℕ) (hq : 1 ≤ q) (K : ℕ) :
    ∑ k ∈ torusBox (ι := Fin 1) K, ‖mFourierCoeff (mixedOrdRd q) k‖ ≤
      4 * (1 + Real.log (K + 1)) := by
  rw [mixed_sum_torusBox_one K (fun k => ‖mFourierCoeff (mixedOrdRd q) k‖)]
  calc ∑ c ∈ Finset.Icc (-(K : ℤ)) K, ‖mFourierCoeff (mixedOrdRd q) (fun _ => c)‖
      ≤ ∑ c ∈ Finset.Icc (-(K : ℤ)) K, 2 * (1 / (1 + |(c : ℝ)|)) :=
        Finset.sum_le_sum fun c _ => by
          rw [mul_one_div]; exact mixedOrdRd_coeff_le q hq _
    _ = 2 * ∑ c ∈ Finset.Icc (-(K : ℤ)) K, 1 / (1 + |(c : ℝ)|) := by rw [Finset.mul_sum]
    _ ≤ 2 * (2 * (1 + Real.log (K + 1))) := by gcongr; exact mixed_sum_Icc_inv_le K
    _ = _ := by ring

/-! ### The model points `V/q^j` -/

theorem mixed_geom_eR_zero (N : ℕ) {θ : ℝ} (hθ : ∀ z : ℤ, θ ≠ z) (hN : ∃ z : ℤ, (N : ℝ) * θ = z) :
    ∑ V ∈ range N, eR ((V : ℝ) * θ) = 0 := by
  have hne : eR θ ≠ 1 := by
    intro h
    obtain ⟨z, hz⟩ := (mixed_eR_eq_one_iff θ).1 h
    exact hθ z hz
  have hpow : eR θ ^ N = 1 := by
    rw [← mixed_eR_nat_mul]
    obtain ⟨z, hz⟩ := hN
    rw [hz]; exact (mixed_eR_eq_one_iff _).2 ⟨z, rfl⟩
  simp_rw [mixed_eR_nat_mul]
  rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- Paper: "The model modes are zero: `q^j > D₁` on the ordinary side." -/
theorem mixedOrd_model_coeff (q : ℕ) (hq : 2 ≤ q) {j J : ℕ} (hjJ : j ≤ J) (c : Fin 1 → ℤ)
    (hc : c ≠ 0) (hcq : |c 0| < (q : ℤ) ^ j) :
    ∑ V ∈ range (q ^ J), (((q : ℝ) ^ J)⁻¹ : ℂ) *
      mFourier c (ostProj (fun _ : Fin 1 => (V : ℝ) / (q : ℝ) ^ j)) = 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [← Finset.mul_sum]
  have hc0 : c 0 ≠ 0 := by
    intro h; apply hc; funext m; fin_cases m; exact h
  have : ∑ V ∈ range (q ^ J), mFourier c (ostProj (fun _ : Fin 1 => (V : ℝ) / (q : ℝ) ^ j)) =
      ∑ V ∈ range (q ^ J), eR ((V : ℝ) * ((c 0 : ℝ) / (q : ℝ) ^ j)) := by
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [ost_mFourier_proj]; congr 1; simp only [Fin.sum_univ_one]; ring
  rw [this, mixed_geom_eR_zero, mul_zero]
  · intro z hz
    have hz' : (c 0 : ℝ) = z * (q : ℝ) ^ j := by
      rw [div_eq_iff (by positivity)] at hz; exact hz
    have hzi : c 0 = z * (q : ℤ) ^ j := by exact_mod_cast hz'
    rcases eq_or_ne z 0 with h | h
    · rw [h, zero_mul] at hzi; exact hc0 hzi
    · have h1 : (q : ℤ) ^ j ≤ |c 0| := by
        rw [hzi, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (q : ℤ) ^ j)]
        exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs h)
      linarith
  · refine ⟨c 0 * (q : ℤ) ^ (J - j), ?_⟩
    push_cast
    rw [show J = (J - j) + j by omega, pow_add]
    field_simp
    rw [Nat.add_sub_cancel]

end GelfondSarnak.LocalLaws
