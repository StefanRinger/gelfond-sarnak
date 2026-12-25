import GelfondSarnak.PisotNumeration.CMatStatement
import GelfondSarnak.PisotNumeration.CCubeMeas

/-!
# Basic facts on the centred finite-state cube (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, Lemma `c:frame-projection` ("All entries are bounded by one")
and Theorem `c:matrix-cube`.

* `cmat_corr_mem`: the orbit average `cmatCorr` lies in `[0, 1]`;
* `cmat_entryVal_abs_le`, `cmat_factor_abs_le`, `cmatF_norm_le`, `cmatProd_norm_le`: all entries,
  hence `F` and the cube product, are bounded by one;
* `cmat_measurable_sel`: a function of a selection with measurable fibres is measurable;
  `cmatProd_measurable`;
* `cmatCan_fibre`: the canonical word has measurable fibres; `cmatCan_eq`: it is the common
  window word whenever all codings agree on the window.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

theorem cmat_corr_mem (F : PisotFrame Nm β) (u' s : Q) :
    0 ≤ cmatCorr F u' s ∧ cmatCorr F u' s ≤ 1 := by
  classical
  unfold cmatCorr
  have hpos : (0 : ℝ) < (Fintype.card F.frameK : ℕ) := by exact_mod_cast Fintype.card_pos
  refine ⟨by positivity, ?_⟩
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_univ).le

theorem cmat_entryVal_abs_le (F : PisotFrame Nm β) (E : CMatEntry Q) (w : List (Dig β)) :
    |cmatEntryVal F E w| ≤ 1 := by
  classical
  unfold cmatEntryVal
  have hc := cmat_corr_mem F E.out.u (Nm.run w E.inp.u)
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [hc.1, hc.2]

theorem cmat_factor_abs_le (F : PisotFrame Nm β) (E : Option (CMatEntry Q))
    (w : List (Dig β)) : |cmatFactor F E w| ≤ 1 := by
  cases E with
  | none => simp [cmatFactor]
  | some E => exact cmat_entryVal_abs_le F E w

variable [Fact (IsIntegral ℤ β)]

theorem cmatF_norm_le (F : PisotFrame Nm β) {r : ℕ} (E : Fin r → Option (CMatEntry Q))
    (sel : CTorV β → List ℕ) (c : Fin r → CTorV β) (x : CTorV β) :
    ‖cmatF F E sel c x‖ ≤ 1 := by
  unfold cmatF
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact cmat_factor_abs_le F (E j) _

theorem cmatProd_norm_le (F : PisotFrame Nm β) {r J : ℕ} (E : Fin r → Option (CMatEntry Q))
    (sel : CTorV β → List ℕ) (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x : CTorV β) :
    ‖cmatProd F E sel c y x‖ ≤ 1 := by
  unfold cmatProd
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
  rw [ccubeConj_norm]
  exact cmatF_norm_le F E sel c _

/-! ### Measurability -/

/-- A function of a selection with measurable fibres is measurable. -/
theorem cmat_measurable_sel {X : Type*} [MeasurableSpace X] {sel : X → List ℕ}
    (hsel : ∀ w : List ℕ, MeasurableSet {q | sel q = w}) {Y : Type*} [MeasurableSpace Y]
    (f : List ℕ → Y) : Measurable fun q => f (sel q) := by
  intro S _
  have : (fun q => f (sel q)) ⁻¹' S = ⋃ w : List ℕ, ⋃ (_ : f w ∈ S), {q | sel q = w} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨sel q, h, rfl⟩, fun ⟨w, hw, hq⟩ => hq ▸ hw⟩
  rw [this]
  exact MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ => hsel w

theorem cmatProd_measurable (F : PisotFrame Nm β) {P : Type*} [MeasurableSpace P] {r J : ℕ}
    (E : Fin r → Option (CMatEntry Q)) {sel : CTorV β → List ℕ}
    (hsel : ∀ w : List ℕ, MeasurableSet {q | sel q = w}) {C : P → Fin r → CTorV β}
    {X : P → CTorV β} {Y : P → Fin J → CTorV β} (hC : Measurable C) (hX : Measurable X)
    (hY : Measurable Y) : Measurable fun p => cmatProd F E sel (C p) (Y p) (X p) := by
  unfold cmatProd
  refine Finset.measurable_prod _ fun ω _ => (ccubeConj_measurable _).comp ?_
  unfold cmatF
  refine Finset.measurable_prod _ fun j _ => ?_
  have h1 : Measurable fun q : CTorV β =>
      ((cmatFactor F (E j) (cmatLetters β (sel q)) : ℝ) : ℂ) :=
    cmat_measurable_sel hsel (fun w => ((cmatFactor F (E j) (cmatLetters β w) : ℝ) : ℂ))
  exact h1.comp ((ccubeVertex_measurable hX hY ω).add ((measurable_pi_apply j).comp hC))

/-! ### The canonical word -/

theorem cmatCan_length (W : ℕ) (q : CTorV β) : (cmatCan W q).length = W := by
  simp [cmatCan]

theorem cmatCan_fibre (W : ℕ) (w : List ℕ) :
    MeasurableSet {q : CTorV β | cmatCan W q = w} := by
  classical
  by_cases hw : w.length = W
  · have : {q : CTorV β | cmatCan W q = w} =
        ⋂ i : Fin W, {q | ccubeDig (ccubeWords (2 * W) q) (W + i) = w.getD i 0} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro rfl i
        simp [cmatCan, List.getD_eq_getElem?_getD]
      · intro h
        refine List.ext_getElem (by rw [cmatCan_length, hw]) fun i h1 h2 => ?_
        have := h ⟨i, by rwa [cmatCan_length] at h1⟩
        simp only [cmatCan, List.getElem_map, List.getElem_range] at this ⊢
        rw [this, List.getD_eq_getElem _ _ h2]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (ccubeDig_measurable (2 * W) (W + i)) measurable_const
  · have : {q : CTorV β | cmatCan W q = w} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hw (h ▸ cmatCan_length W q)
    rw [this]
    exact MeasurableSet.empty

/-- If all codings of `q` have the window word `w`, the canonical word is `w`. -/
theorem cmatCan_eq {W : ℕ} {q : CTorV β} (κ₀ : CTorCoding β q (2 * W)) {w : List ℕ}
    (hq : ∀ κ : CTorCoding β q (2 * W), κ.word.drop W = w) : cmatCan W q = w := by
  have hlen : w.length = W := by
    rw [← hq κ₀, List.length_drop, κ₀.length_word]; omega
  refine List.ext_getElem (by rw [cmatCan_length, hlen]) fun i h1 h2 => ?_
  simp only [cmatCan, List.getElem_map, List.getElem_range]
  rw [cmatCan_length] at h1
  refine ccubeDig_eq ⟨_, κ₀, rfl⟩ ?_
  rintro _ ⟨κ, rfl⟩
  have e := hq κ
  have hl : W + i < κ.word.length := by rw [κ.length_word]; omega
  unfold ccubeAt
  rw [List.getD_eq_getElem _ _ hl]
  have : (κ.word.drop W)[i]'(by rw [List.length_drop]; omega) = w[i] := by
    simp only [e]
  rw [← this, List.getElem_drop]

end GelfondSarnak.PisotNumeration
