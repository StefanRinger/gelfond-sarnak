import GelfondSarnak.PisotNumeration.COstResidue
import GelfondSarnak.PisotNumeration.COstUTorus

/-!
# The single-coordinate law of `G_c` (Paper, c:ostrowski-resonance)

For Haar `θ ∈ 𝕋`, with `{θ} = (k + t)/d`, `⌊d{θ} + α⌋ = k + ⌊t + α⌋` and `C(dθ) = C(t)`;
so `G_c(θ + 1/d) ≡ G_c(θ) + s_* (mod d)` (`costu_gres_shift`). Translation by `1/d` preserves
Haar measure, hence the classes `{G_c ≡ u (mod g)}` (`g ∣ d`) have equal measure along the
orbit `u + ℕ s_*`, which is all of `ℤ/g` when `(s_*, d) = 1`; they partition `𝕋`, so each has
measure `1/g` (`costu_single`).

Also: `cellIndex`, the circle digits, `C` and `G_c` are measurable.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open MeasureTheory Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Measurability -/

theorem costu_inCell_measurable (h u : ℕ) : MeasurableSet {x : ℝ | inCell a h u x} := by
  have : {x : ℝ | inCell a h u x} =
      ⋃ n : ℤ, (fun x : ℝ => x - alpha a * u - n) ⁻¹' J a h (cflag a h u) := by
    ext x; simp [inCell]
  rw [this]
  exact MeasurableSet.iUnion fun n =>
    ((measurable_id.sub_const _).sub_const _) measurableSet_Ico

theorem costu_cellIndex_measurable (hb : Bounded a A) (h : ℕ) : Measurable (cellIndex a h) := by
  refine measurable_to_countable' fun u => ?_
  by_cases hu : u < q a h
  · have : cellIndex a h ⁻¹' {u} = {x : ℝ | inCell a h u x} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; exact (cost_cellIndex_spec hb h x).2
      · exact cost_cellIndex_eq hb hu
    rw [this]; exact costu_inCell_measurable h u
  · have : cellIndex a h ⁻¹' {u} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact hu (cost_cellIndex_spec hb h x).1
    rw [this]; exact MeasurableSet.empty

theorem costu_circDigit_measurable (hb : Bounded a A) (i : ℕ) : Measurable (circDigit a i) :=
  (measurable_from_nat (f := digit a i)).comp (costu_cellIndex_measurable hb (i + 1))

theorem costu_Ccorr_measurable (hb : Bounded a A) (j₀ : ℕ) (r s : ℤ) :
    Measurable (Ccorr a j₀ r s) := by
  unfold Ccorr
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_const_mul _).comp
    ((measurable_from_nat (f := fun n : ℕ => (n : ℤ))).comp (costu_circDigit_measurable hb j))

theorem costu_Gres_measurable (hb : Bounded a A) (d j₀ : ℕ) (r s c : ℤ) :
    Measurable (Gres a d j₀ r s c) := by
  unfold Gres
  refine (measurable_const.add ?_).add ?_
  · exact (measurable_const_mul _).comp
      (Int.measurable_floor.comp ((measurable_fract.const_mul _).add_const _))
  · exact (costu_Ccorr_measurable hb j₀ r s).comp (measurable_id.const_mul _)

/-! ### The shift identity -/

theorem costu_Gres_periodic (hb : Bounded a A) {d j₀ : ℕ} {r s c : ℤ} (θ : ℝ) :
    Gres a d j₀ r s c (θ + 1) = Gres a d j₀ r s c θ := by
  unfold Gres
  rw [Int.fract_add_one, mul_add, mul_one, cost_Ccorr_add_nat hb]

/-- `G_c(θ + 1/d) ≡ G_c(θ) + s_* (mod d)`. -/
theorem costu_gres_shift (hb : Bounded a A) {d : ℕ} (hd : 1 ≤ d) (j₀ : ℕ) (r s c : ℤ)
    (θ : ℝ) :
    Gres a d j₀ r s c (θ + 1 / d) ≡ Gres a d j₀ r s c θ + s [ZMOD d] := by
  have hdR : (d : ℝ) ≠ 0 := by positivity
  set m : ℤ := ⌊θ + 1 / d⌋ - ⌊θ⌋ with hm
  have hfr : (d : ℝ) * Int.fract (θ + 1 / d) + alpha a =
      (d * Int.fract θ + alpha a) + ((1 - d * m : ℤ) : ℝ) := by
    simp only [Int.fract, hm]
    push_cast
    field_simp
    ring
  have hC : Ccorr a j₀ r s ((d : ℝ) * (θ + 1 / d)) = Ccorr a j₀ r s (d * θ) := by
    rw [show (d : ℝ) * (θ + 1 / d) = d * θ + 1 by field_simp, cost_Ccorr_periodic hb]
  unfold Gres
  rw [hfr, Int.floor_add_intCast, hC]
  refine Int.modEq_iff_dvd.mpr ⟨s * m, by ring⟩

/-! ### Translation invariance on periodic sets -/

theorem costu_volume_shift {E : Set ℝ} (hE : MeasurableSet E) (hper : ∀ θ, θ + 1 ∈ E ↔ θ ∈ E)
    (b : ℝ) :
    volume ((fun θ => θ + b) ⁻¹' E ∩ Set.Ico (0 : ℝ) 1) = volume (E ∩ Set.Ico (0 : ℝ) 1) := by
  have hE' : MeasurableSet ((fun θ => θ + b) ⁻¹' E) := (measurable_add_const b) hE
  have hper' : ∀ θ, θ + 1 ∈ (fun θ => θ + b) ⁻¹' E ↔ θ ∈ (fun θ => θ + b) ⁻¹' E := by
    intro θ
    simp only [Set.mem_preimage]
    rw [show θ + 1 + b = θ + b + 1 by ring, hper]
  rw [← costu_volume_Q hE hper, ← costu_volume_Q hE' hper']
  have : costuQ ((fun θ => θ + b) ⁻¹' E) =
      (fun z : UnitAddCircle => z + (b : UnitAddCircle)) ⁻¹' costuQ E := by
    ext z
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp only [Set.mem_preimage]
    rw [show ((θ : ℝ) : UnitAddCircle) + (b : UnitAddCircle) = ((θ + b : ℝ) : UnitAddCircle) from
      (AddCircle.coe_add _ _ _).symm]
    change ((θ : ℝ) : UnitAddCircle) ∈ _ ↔ ((θ + b : ℝ) : UnitAddCircle) ∈ _
    rw [costu_mem_Q hper', costu_mem_Q hper]
    rfl
  rw [this, measure_preimage_add_right]

/-! ### The single-coordinate law -/

/-- The event `G_c ≡ u (mod g)`. -/
def costuB (a : ℕ → ℕ) (d j₀ : ℕ) (r s c : ℤ) (g : ℕ) (u : ℤ) : Set ℝ :=
  {θ | Gres a d j₀ r s c θ ≡ u [ZMOD g]}

theorem costu_B_measurable (hb : Bounded a A) (d j₀ : ℕ) (r s c : ℤ) (g : ℕ) (u : ℤ) :
    MeasurableSet (costuB a d j₀ r s c g u) :=
  costu_Gres_measurable hb d j₀ r s c (MeasurableSet.of_discrete (s := {k : ℤ | k ≡ u [ZMOD g]}))

theorem costu_B_periodic (hb : Bounded a A) (d j₀ : ℕ) (r s c : ℤ) (g : ℕ) (u : ℤ) (θ : ℝ) :
    θ + 1 ∈ costuB a d j₀ r s c g u ↔ θ ∈ costuB a d j₀ r s c g u := by
  unfold costuB
  simp only [Set.mem_ofPred_eq]
  rw [costu_Gres_periodic hb]

theorem costu_B_congr {d j₀ : ℕ} {r s c : ℤ} {g : ℕ} {u u' : ℤ} (h : u ≡ u' [ZMOD g]) :
    costuB a d j₀ r s c g u = costuB a d j₀ r s c g u' := by
  ext θ
  simp only [costuB, Set.mem_ofPred_eq]
  exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

/-- Paper: c:ostrowski-resonance. If `(s_*, d) = 1` and `g ∣ d`, then `G_c (mod g)` is
uniform under Haar measure: each class has measure `1/g`. -/
theorem costu_single (hb : Bounded a A) {d : ℕ} (hd : 1 ≤ d) (j₀ : ℕ) (r s c : ℤ)
    (hcop : IsCoprime s (d : ℤ)) {g : ℕ} (hg1 : 1 ≤ g) (hgd : g ∣ d) (w : ℤ) :
    volume (costuB a d j₀ r s c g w ∩ Set.Ico (0 : ℝ) 1) = (g : ENNReal)⁻¹ := by
  set μ : ℤ → ENNReal := fun u => volume (costuB a d j₀ r s c g u ∩ Set.Ico (0 : ℝ) 1) with hμ
  have hgd' : (g : ℤ) ∣ (d : ℤ) := by exact_mod_cast hgd
  -- translation by `1/d`
  have hstep : ∀ u, μ (u + s) = μ u := by
    intro u
    have hpre : (fun θ => θ + 1 / (d : ℝ)) ⁻¹' costuB a d j₀ r s c g (u + s) =
        costuB a d j₀ r s c g u := by
      ext θ
      simp only [Set.mem_preimage, costuB, Set.mem_ofPred_eq]
      have hsh := (costu_gres_shift hb hd j₀ r s c θ).of_dvd hgd'
      constructor
      · intro h'
        exact Int.ModEq.add_right_cancel' s (hsh.symm.trans h')
      · intro h'
        exact hsh.trans (h'.add_right s)
    simp only [hμ]
    rw [← hpre, costu_volume_shift (costu_B_measurable hb d j₀ r s c g _)
      (costu_B_periodic hb d j₀ r s c g _)]
  have hiter : ∀ (n : ℕ) u, μ (u + n * s) = μ u := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [show u + ((n + 1 : ℕ) : ℤ) * s = (u + n * s) + s by push_cast; ring, hstep, ih]
  -- every class is in the orbit of `0`
  have hall : ∀ v, μ v = μ 0 := by
    intro v
    obtain ⟨x, y, hxy⟩ := hcop
    set n : ℕ := ((v * x) % g).toNat
    have hn : ((n : ℕ) : ℤ) = (v * x) % g := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hcong : (0 : ℤ) + n * s ≡ v [ZMOD g] := by
      rw [zero_add, hn]
      have h1 : (v * x) % g * s ≡ v * x * s [ZMOD g] := (Int.mod_modEq _ _).mul_right s
      refine h1.trans ?_
      have h2 : v * x * s = v - v * y * d := by linear_combination v * hxy
      rw [h2]
      refine Int.modEq_iff_dvd.mpr ?_
      rw [show v - (v - v * y * d) = v * y * d by ring]
      exact Dvd.dvd.mul_left hgd' _
    have := hiter n 0
    simp only [hμ] at this ⊢
    rw [← this, costu_B_congr hcong]
  -- the classes partition `[0, 1)`
  have hpart : Set.Ico (0 : ℝ) 1 =
      ⋃ u ∈ range g, costuB a d j₀ r s c g (u : ℤ) ∩ Set.Ico (0 : ℝ) 1 := by
    ext θ
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_range, exists_prop]
    constructor
    · intro hθ
      refine ⟨((Gres a d j₀ r s c θ) % g).toNat, ?_, ?_, hθ⟩
      · have := Int.emod_lt_of_pos (Gres a d j₀ r s c θ) (show (0 : ℤ) < g by omega)
        have h0 := Int.emod_nonneg (Gres a d j₀ r s c θ) (show (g : ℤ) ≠ 0 by omega)
        omega
      · simp only [costuB, Set.mem_ofPred_eq]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
        exact (Int.mod_modEq _ _).symm
    · rintro ⟨_, _, _, h⟩; exact h
  have hdisj : (↑(range g) : Set ℕ).PairwiseDisjoint
      fun u : ℕ => costuB a d j₀ r s c g (u : ℤ) ∩ Set.Ico (0 : ℝ) 1 := by
    intro u hu u' hu' huu'
    refine Set.disjoint_left.mpr fun θ h1 h2 => huu' ?_
    simp only [costuB, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
    have hc : (u : ℤ) ≡ u' [ZMOD g] := h1.1.symm.trans h2.1
    have hu1 := mem_range.mp hu
    have hu2 := mem_range.mp hu'
    unfold Int.ModEq at hc
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hc
    exact_mod_cast hc
  have hsum : (1 : ENNReal) = g * μ 0 := by
    have h := measure_biUnion_finset (μ := volume) hdisj fun u _ =>
      (costu_B_measurable hb d j₀ r s c g _).inter measurableSet_Ico
    rw [← hpart, Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at h
    rw [h]
    simp only [hμ] at hall
    simp_rw [hall]
    rw [sum_const, card_range, nsmul_eq_mul]
  have hw := hall w
  simp only [hμ] at hw
  rw [hw]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum.symm)

end GelfondSarnak.PisotNumeration.COst
