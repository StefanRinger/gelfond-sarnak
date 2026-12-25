import GelfondSarnak.LocalLaws.BlockModes
import GelfondSarnak.LocalLaws.FibLoc
import GelfondSarnak.LocalLaws.OstReadout

/-!
# Word readouts on `𝕋²` for Lemma `cllt:blockselected`

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockselected`: "each digit condition is
the membership of `p_h(P(n)) = L_h(φP(n))` in this cell … The boundary estimates below allow any
convention in either model, including an exact word assigned along the line to a point on an
edge." We use the Ostrowski cells `COst.torusCell` at `a ≡ 1` (Fibonacci digits shifted by one,
`fibInterface_holds`): along the whole line `x • l_h` they read the circle digits exactly
(`cost_cell_tiling`), so no boundary convention is needed on the line.
* `blkRd lo h M`: the readout (indicator of the periodic cell of the word `M` on `[lo, h)`);
* `blkRd_line`: exact reading along the line;
* `blkRd_jump`, `blkRd_thick`: the jump set lies on the cell boundaries, whose `δ`-thickening
  has area `O_m(δ)` (from `cost_det_cell_boundary`).
The proofs of `blkRd_jump` and `blkRd_thick` follow `ostDigitRd_jump` and
`ostDigitRd_thick` (`LocalLaws.OstReadout`), for word cells instead of digit cells.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio
open Classical

/-! ### Word readouts on `𝕋²` (Ostrowski cells at `a ≡ 1`) -/

/-- The lifted (periodic) cell of the word of value `M` on `[lo, h)` (Ostrowski indices). -/
def blkCell (lo h M : ℕ) (y : Fin 2 → ℝ) : Prop :=
  ∃ n : Fin 2 → ℤ, y - castZ2 n ∈ torusCell fibOneA lo h M

open Classical in
/-- The word readout on `𝕋²`: the indicator of the cell of `M` on `[lo, h)`. -/
def blkRd (lo h M : ℕ) (z : UnitAddTorus (Fin 2)) : ℂ :=
  if blkCell lo h M (ostLiftT z) then 1 else 0

lemma blkCell_shift (lo h M : ℕ) (y : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
    blkCell lo h M (y - castZ2 n) ↔ blkCell lo h M y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨n + k, ?_⟩
    have : y - castZ2 (n + k) = y - castZ2 n - castZ2 k := by funext i; simp [castZ2]; ring
    rw [this]; exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k - n, ?_⟩
    have : y - castZ2 n - castZ2 (k - n) = y - castZ2 k := by funext i; simp [castZ2]
    rw [this]; exact hk

lemma blkRd_proj (lo h M : ℕ) (y : Fin 2 → ℝ) :
    blkRd lo h M (ostProj y) = if blkCell lo h M y then 1 else 0 := by
  classical
  unfold blkRd
  rw [ostLiftT_proj]
  have : (fun m => Int.fract (y m)) = y - castZ2 (fun m => ⌊y m⌋) := by
    funext m; rfl
  rw [this, blkCell_shift]

lemma blkRd_norm_le (lo h M : ℕ) (z : UnitAddTorus (Fin 2)) : ‖blkRd lo h M z‖ ≤ 1 := by
  classical
  unfold blkRd; split_ifs <;> simp

lemma blk_torusCell_measurable (lo h M : ℕ) : MeasurableSet (torusCell fibOneA lo h M) := by
  have : torusCell fibOneA lo h M = {y | ((M : ℝ) - 1 / 2 ≤ Hform fibOneA h y ∧
      Hform fibOneA h y < M + lowerCount fibOneA lo M - 1 / 2) ∧
        Kform fibOneA h y ∈ J fibOneA h (cflag fibOneA h M)} := by
    ext y; exact cost_cell_iff y
  rw [this]
  have c1 := (cost_H_cont (a := fibOneA) h).measurable
  have c2 := (cost_K_cont (a := fibOneA) h).measurable
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · exact measurableSet_le measurable_const c1
  · exact measurableSet_lt c1 measurable_const
  · exact c2 measurableSet_Ico

lemma blkCell_measurable (lo h M : ℕ) : MeasurableSet {y | blkCell lo h M y} := by
  have : {y | blkCell lo h M y} = ⋃ n : Fin 2 → ℤ,
      (fun y : Fin 2 → ℝ => y - castZ2 n) ⁻¹' torusCell fibOneA lo h M := by
    ext y; simp [blkCell]
  rw [this]
  exact MeasurableSet.iUnion fun n => (measurable_id.sub_const _) (blk_torusCell_measurable lo h M)

lemma blkRd_measurable (lo h M : ℕ) : Measurable (blkRd lo h M) := by
  classical
  unfold blkRd
  exact Measurable.ite ((blkCell_measurable lo h M).preimage ostLiftT_measurable)
    measurable_const measurable_const

/-- The readout along the line `x • l_h` is exactly the circle reading. -/
lemma blkRd_line {lo h M : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h) (hM : M ∈ topWords fibOneA lo h)
    (x : ℝ) : blkRd lo h M (ostProj (x • lvec fibOneA h)) =
      if ∀ i, lo ≤ i → i < h → circDigit fibOneA i x = digit fibOneA i M then 1 else 0 := by
  classical
  rw [blkRd_proj]
  have := (cost_cell_tiling fibOneA_bounded hlo hloh).2 x M hM
  by_cases hc : ∀ i, lo ≤ i → i < h → circDigit fibOneA i x = digit fibOneA i M
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show blkCell lo h M _ from this.2 hc)),
      ite_eq_left_of_eq_true _ _ (eq_true hc)]
  · rw [ite_eq_right_of_eq_false _ _
      (eq_false (show ¬ blkCell lo h M _ from fun h' => hc (this.1 h'))),
      ite_eq_right_of_eq_false _ _ (eq_false hc)]

lemma blkRd_jump {lo h M : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h) (hM : M ∈ topWords fibOneA lo h)
    (y : Fin 2 → ℝ) (hy : ostProj y ∈ ostJump (blkRd lo h M)) :
    ∃ M' ∈ topWords fibOneA lo h, ∃ n : Fin 2 → ℤ,
      y - castZ2 n ∈ frontier (torusCell fibOneA lo h M') := by
  by_contra hcon
  push Not at hcon
  obtain ⟨M₀, ⟨hM₀, n, hn⟩, huniq⟩ := (cost_cell_tiling fibOneA_bounded hlo hloh).1 y
  have hint : y - castZ2 n ∈ interior (torusCell fibOneA lo h M₀) := by
    have h1 := hcon M₀ hM₀ n
    rw [frontier, Set.mem_sdiff, not_and, not_not] at h1
    exact h1 (subset_closure hn)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  refine ost_not_jump (F := fun y => if blkCell lo h M y then (1 : ℂ) else 0)
    (fun y => blkRd_proj lo h M y) y hε ?_ hy
  intro y' hy'
  have hmem : y' - castZ2 n ∈ torusCell fibOneA lo h M₀ := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : y' - castZ2 n - (y - castZ2 n) = y' - y := by abel
    rw [this, pi_norm_lt_iff hε]
    intro m; rw [Pi.sub_apply, Real.norm_eq_abs]; exact hy' m
  obtain ⟨M₁, -, huniq₁⟩ := (cost_cell_tiling fibOneA_bounded hlo hloh).1 y'
  have key : ∀ z : Fin 2 → ℝ, (∃ nz, z - castZ2 nz ∈ torusCell fibOneA lo h M₀) →
      (∀ M'', M'' ∈ topWords fibOneA lo h ∧ (∃ n, z - castZ2 n ∈ torusCell fibOneA lo h M'') →
        M'' = M₀) → (blkCell lo h M z ↔ M = M₀) := by
    intro z hz hu
    constructor
    · intro hc; exact hu M ⟨hM, hc⟩
    · rintro rfl; exact hz
  have k1 := key y' ⟨n, hmem⟩ (fun M'' hM'' => by
    have := huniq₁ M'' hM''; have := huniq₁ M₀ ⟨hM₀, n, hmem⟩; omega)
  have k2 := key y ⟨n, hn⟩ (fun M'' hM'' => huniq M'' hM'')
  simp only [k1, k2]

/-- The boundary estimate of the word readouts, uniformly for blocks of length at most `m`. -/
lemma blkRd_thick (m : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ lo h M, 1 ≤ lo → lo < h → h ≤ lo + m →
    M ∈ topWords fibOneA lo h → ∀ δ : ℝ, 0 < δ →
      volume (Metric.thickening δ (ostJump (blkRd lo h M))) ≤ ENNReal.ofReal (B * δ) := by
  obtain ⟨C, hC, hbd⟩ := cost_det_cell_boundary 1
  refine ⟨max 1 (C * 2 ^ m), le_max_left _ _, fun lo h M hlo hloh hhm hM δ hδ => ?_⟩
  set Γ := ostJump (blkRd lo h M)
  have hU : MeasurableSet (Metric.thickening δ Γ) := Metric.isOpen_thickening.measurableSet
  rw [ost_volume_torus hU]
  have hsub : ostProj ⁻¹' Metric.thickening δ Γ ∩
      (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) ⊆
      {y : Fin 2 → ℝ | (∀ m, y m ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ M ∈ topWords fibOneA lo h,
        ∃ n, y - castZ2 n ∈ Metric.thickening δ (frontier (torusCell fibOneA lo h M))} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨fun m => (Set.mem_univ_pi.mp hy2) m, ?_⟩
    obtain ⟨γ, hγ, hdist⟩ := Metric.mem_thickening_iff.mp hy1
    obtain ⟨γ', hγ'1, hγ'2⟩ := ost_near_lift y γ
    rw [← hγ'1] at hγ
    obtain ⟨M', hM', n, hfr⟩ := blkRd_jump hlo hloh hM γ' hγ
    refine ⟨M', hM', n, Metric.mem_thickening_iff.mpr ⟨_, hfr, ?_⟩⟩
    rw [dist_eq_norm]
    have : y - castZ2 n - (γ' - castZ2 n) = y - γ' := by abel
    rw [this, pi_norm_lt_iff hδ]
    intro m
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    refine lt_of_le_of_lt (hγ'2 m) ?_
    rw [dist_comm]; exact hdist
  refine (measure_mono hsub).trans ((hbd fibOneA fibOneA_bounded lo h hlo hloh δ hδ).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hq0 := cost_q_pos_real fibOneA_bounded lo
  have hqk : ∀ k, (q fibOneA (lo + k) : ℝ) ≤ 2 ^ k * q fibOneA lo := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := cost_q_succ_le fibOneA_bounded (lo + k)
      have h2 : (q fibOneA (lo + k + 1) : ℝ) ≤ 2 * q fibOneA (lo + k) := by exact_mod_cast this
      rw [← add_assoc]
      calc (q fibOneA (lo + k + 1) : ℝ) ≤ 2 * q fibOneA (lo + k) := h2
        _ ≤ 2 * (2 ^ k * q fibOneA lo) := by linarith
        _ = 2 ^ (k + 1) * q fibOneA lo := by ring
  have hq : (q fibOneA h : ℝ) / q fibOneA lo ≤ 2 ^ m := by
    rw [div_le_iff₀ hq0]
    have := hqk (h - lo)
    rw [show lo + (h - lo) = h by omega] at this
    have h2 : (2 : ℝ) ^ (h - lo) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have h1 : C * (q fibOneA h / q fibOneA lo) * δ ≤ C * 2 ^ m * δ := by gcongr
  have h2 : C * 2 ^ m * δ ≤ max 1 (C * 2 ^ m) * δ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  linarith

end GelfondSarnak.LocalLaws
