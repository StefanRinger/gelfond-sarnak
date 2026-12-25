import GelfondSarnak.PisotNumeration.CMatReduce
import GelfondSarnak.PisotNumeration.CCubeKExist

/-!
# `c:matrix-cube` for the canonical window word from its selection form

Paper, Theorem `c:matrix-cube`. The lower elimination reads the retained window with the
canonical word `cmatCan W` (`CMatCubeStatementCan`, the form used as for `c:cube`). This file
derives that form from `CMatCubeTheorem` (any measurable selection of coding words):

* `cflocSel W`: a measurable selection of window words: the window of a coding whose window has
  the least code (`Encodable`), `cfloc_sel_ok : CMatWordSel β W (cflocSel W)`;
* `cfloc_can_of_sel`: `CMatCubeStatement β` implies `CMatCubeStatementCan β`, because the two
  words agree off the exceptional set of `c:window-reading` (a) (`cmat_integral_replace`, the
  argument of `cmat_reduce` with the roles exchanged);
* `cfloc_can_of_theorem`: `CMatCubeTheorem` gives `CMatCubeStatementCan β` for every
  nonintegral Pisot number, under Barge's weak finiteness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory ProbabilityTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The codes of the window words of the codings of depth `2W` of `q`. -/
def CFLocSelCode (W : ℕ) (q : CTorV β) (n : ℕ) : Prop :=
  ∃ u ∈ ccubeWords (2 * W) q, Encodable.encode (u.drop W) = n

open Classical in
/-- The least code of a window word of a coding (`0` if there is no coding). -/
def cflocSelN (W : ℕ) (q : CTorV β) : ℕ :=
  if h : ∃ n, CFLocSelCode W q n then Nat.find h else 0

/-- A selection of window words: the window word with the least code. -/
def cflocSel (W : ℕ) (q : CTorV β) : List ℕ :=
  ((Encodable.decode (cflocSelN W q) : Option (List ℕ))).getD []

theorem cfloc_selCode_measurable (W n : ℕ) :
    MeasurableSet {q : CTorV β | CFLocSelCode W q n} :=
  ccube_measurableSet_exists (2 * W) (fun u => Encodable.encode (u.drop W) = n)

theorem cfloc_selN_fibre (W n : ℕ) : MeasurableSet {q : CTorV β | cflocSelN W q = n} := by
  classical
  have : {q : CTorV β | cflocSelN W q = n} =
      ({q | CFLocSelCode W q n} ∩ ⋂ m : Fin n, {q | CFLocSelCode W q m}ᶜ) ∪
        ((⋂ m : ℕ, {q | CFLocSelCode W q m}ᶜ) ∩ {_q | 0 = n}) := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    unfold cflocSelN
    by_cases h : ∃ n, CFLocSelCode W q n
    · rw [dif_pos h, Nat.find_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, fun m => h2 m m.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
        · exact ⟨h1, fun m hm => h2 ⟨m, hm⟩⟩
        · obtain ⟨k, hk⟩ := h
          exact absurd hk (h1 k)
    · rw [dif_neg h]
      push Not at h
      constructor
      · intro h0
        exact Or.inr ⟨h, h0⟩
      · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · exact absurd h1 (h n)
        · exact h2
  rw [this]
  exact ((cfloc_selCode_measurable (β := β) W n).inter (MeasurableSet.iInter fun m : Fin n =>
    (cfloc_selCode_measurable (β := β) W m).compl)).union
      ((MeasurableSet.iInter fun m => (cfloc_selCode_measurable (β := β) W m).compl).inter
        (MeasurableSet.const _))

/-- The selection is a measurable selection of coding words (`CMatWordSel`). -/
theorem cfloc_sel_ok (hP : IsPisot β) (W : ℕ) : CMatWordSel β W (cflocSel W) := by
  classical
  refine ⟨fun w => ?_, fun q => ?_⟩
  · have : {q : CTorV β | cflocSel W q = w} =
        ⋃ n : ℕ, ⋃ (_ : ((Encodable.decode n : Option (List ℕ))).getD [] = w),
          {q | cflocSelN W q = n} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨n, hn, hq⟩ => by unfold cflocSel; rw [hq]; exact hn⟩
    rw [this]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => cfloc_selN_fibre (β := β) W n
  · obtain ⟨u, hu⟩ := ccubeK_codings_exist hP (2 * W) q
    have h : ∃ n, CFLocSelCode W q n := ⟨_, u, hu, rfl⟩
    obtain ⟨u', hu', hcode⟩ := Nat.find_spec h
    obtain ⟨κ, hκ⟩ := hu'
    refine ⟨κ, ?_⟩
    unfold cflocSel cflocSelN
    rw [dif_pos h, ← hcode, Encodable.encodek, Option.getD_some, hκ]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- Paper: c:matrix-cube. The statement for every selection implies the statement for the
canonical window word, via `c:window-reading` (a). -/
theorem cfloc_can_of_sel (hP : IsPisot β) (hwin : CTorWindowStatement β)
    (hsel : CMatCubeStatement β) : CMatCubeStatementCan β := by
  intro Q _ _ Nm F r J hr hJ η hη hη' Cdom C₁ CF M
  obtain ⟨c₀, C₀, hc₀, hmain⟩ := hsel Q Nm F r J hr hJ η hη hη' Cdom C₁ CF M
  obtain ⟨c₁, C₁', hc₁, W₀, hE⟩ := hwin.1 0 le_rfl
  have hβ : 1 < β := hP.2.1
  set M' := max M 0
  set c := min c₀ c₁
  set K := 2 * 2 ^ J * (r : ℝ) * M' * max C₁' 0
  have hc0 : 0 < c := lt_min hc₀ hc₁
  refine ⟨c, max C₀ 0 + K + M' * ((β : ℝ) ^ W₀) ^ c, hc0, ?_⟩
  intro W E E₀ μ ν hE₀ hcen hok hμ hν
  have := hμ.1
  have : ∀ i, IsMarkovKernel (ν i) := hν.1
  have hQ : (1 : ℝ) ≤ (β : ℝ) ^ W := one_le_pow₀ hβ.le
  have hQpos : (0 : ℝ) < (β : ℝ) ^ W := by linarith
  have hRpos : 0 < ((β : ℝ) ^ W) ^ (-c) := Real.rpow_pos_of_pos hQpos _
  have hμM : μ.real Set.univ ≤ M' := by
    have := hμ.2.1
    rw [Measure.real]
    exact (ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (this.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  have hs := cfloc_sel_ok hP W
  set Fs : (Fin r → CTorV β) → ℝ := fun c' =>
    ∫ y, ‖∫ x, cmatProd F E (cmatCan W) c' y x‖ ∂(Measure.pi fun i => ν i c')
  have hFb := fun c' => cmat_outer_bounds F E (cmatCan W) ν c'
  have hFint : Integrable Fs μ :=
    Integrable.of_bound (cmat_outer_sm F E (cmatCan_fibre W) ν).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun c' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFb c').1]; exact (hFb c').2)
  have hFle : ∫ c', Fs c' ∂μ ≤ M' := by
    calc ∫ c', Fs c' ∂μ ≤ ∫ _c', (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun c' => (hFb c').1)
            (integrable_const _) (Filter.Eventually.of_forall fun c' => (hFb c').2)
      _ = μ.real Set.univ := by simp
      _ ≤ M' := hμM
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hK0 : 0 ≤ K := by positivity
  by_cases hW : W₀ ≤ W
  · obtain ⟨B, hBv, hBq⟩ := hE W hW
    have hselB : ∀ q ∉ B, cmatCan W q = cflocSel W q := by
      intro q hq
      obtain ⟨w, hw⟩ := hBq q hq
      obtain ⟨κ₀, hκ₀⟩ := hs.2 q
      have hall : ∀ κ : CTorCoding β q (2 * W), κ.word.drop W = w :=
        fun κ => hw q (fun i => by simp) κ
      rw [hκ₀, hall κ₀, cmatCan_eq κ₀ hall]
    have hvol : (volume B).toReal ≤ max C₁' 0 * ((β : ℝ) ^ W) ^ (-c₁) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hBv.trans
        (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)
    set Gs : (Fin r → CTorV β) → ℝ := fun c' =>
      ∫ y, ‖∫ x, cmatProd F E (cflocSel W) c' y x‖ ∂(Measure.pi fun i => ν i c')
    have hGb := fun c' => cmat_outer_bounds F E (cflocSel W) ν c'
    have hGint : Integrable Gs μ :=
      Integrable.of_bound (cmat_outer_sm F E hs.1 ν).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun c' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hGb c').1]; exact (hGb c').2)
    set err := 2 * 2 ^ J * (r : ℝ) * (volume B).toReal
    have hFG : ∀ c', Fs c' ≤ Gs c' + err := by
      intro c'
      calc Fs c' ≤ ∫ y, (‖∫ x, cmatProd F E (cflocSel W) c' y x‖ + err)
            ∂(Measure.pi fun i => ν i c') :=
            integral_mono (cmat_inner_integrable F E (cmatCan_fibre W) c' _)
              ((cmat_inner_integrable F E hs.1 c' _).add (integrable_const _))
              fun y => cmat_integral_replace F E (cmatCan_fibre W) hs.1 hselB c' y
        _ = Gs c' + err := by
            rw [integral_add (cmat_inner_integrable F E hs.1 c' _) (integrable_const _)]
            simp [Gs]
    have h1 : ∫ c', Fs c' ∂μ ≤ ∫ c', Gs c' ∂μ + M' * err := by
      calc ∫ c', Fs c' ∂μ ≤ ∫ c', (Gs c' + err) ∂μ :=
            integral_mono hFint (hGint.add (integrable_const _)) hFG
        _ = ∫ c', Gs c' ∂μ + μ.real Set.univ * err := by
            rw [integral_add hGint (integrable_const _)]; simp
        _ ≤ ∫ c', Gs c' ∂μ + M' * err := by
            have : 0 ≤ err := by positivity
            gcongr
    have h2 := hmain W E E₀ μ ν (cflocSel W) hE₀ hcen hok hμ hν hs
    have h2' : ∫ c', Gs c' ∂μ ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-c) := by
      refine h2.trans ?_
      calc C₀ * ((β : ℝ) ^ W) ^ (-c₀) ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-c₀) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)
        _ ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-c) :=
            mul_le_mul_of_nonneg_left (ccube_rpow_neg_mono hQ (min_le_left _ _))
              (le_max_right _ _)
    have h3 : M' * err ≤ K * ((β : ℝ) ^ W) ^ (-c) := by
      have hc1 : ((β : ℝ) ^ W) ^ (-c₁) ≤ ((β : ℝ) ^ W) ^ (-c) :=
        ccube_rpow_neg_mono hQ (min_le_right _ _)
      calc M' * err ≤ M' * (2 * 2 ^ J * (r : ℝ) * (max C₁' 0 * ((β : ℝ) ^ W) ^ (-c₁))) := by
            gcongr
            simp only [err]
            gcongr
        _ ≤ M' * (2 * 2 ^ J * (r : ℝ) * (max C₁' 0 * ((β : ℝ) ^ W) ^ (-c))) := by
            gcongr
        _ = K * ((β : ℝ) ^ W) ^ (-c) := by simp only [K]; ring
    have h4 : 0 ≤ M' * ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W) ^ (-c) := by positivity
    show ∫ c', Fs c' ∂μ ≤ _
    nlinarith
  · push Not at hW
    have hlow : 1 ≤ ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W) ^ (-c) := by
      have e1 : ((β : ℝ) ^ W₀) ^ (-c) ≤ ((β : ℝ) ^ W) ^ (-c) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hQpos _)
          (Real.rpow_le_rpow hQpos.le (pow_le_pow_right₀ hβ.le hW.le) hc0.le)
      have e2 : ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W₀) ^ (-c) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      have : 0 ≤ ((β : ℝ) ^ W₀) ^ c := Real.rpow_nonneg (by positivity) _
      nlinarith
    have hC0 : 0 ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-c) :=
      mul_nonneg (le_max_right _ _) hRpos.le
    show ∫ c', Fs c' ∂μ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hlow hM'0]

/-- Paper: c:matrix-cube. `CMatCubeTheorem` gives the canonical form for every nonintegral
Pisot number (window reading (a), `ctor_strandB`). -/
theorem cfloc_can_of_theorem (h : CMatCubeTheorem) (hW : WeakFiniteness) (β : ℝ)
    [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hβ : ∀ m : ℤ, β ≠ m) : CMatCubeStatementCan β :=
  cfloc_can_of_sel hP (ctor_strandB hW hP).2.2.2.2.2.2.2 (h hW β hP hβ)

end GelfondSarnak.PisotNumeration
