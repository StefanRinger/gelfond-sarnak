import GelfondSarnak.LocalLaws.BlockTransferDefs
import GelfondSarnak.PisotNumeration.COstLCube

/-!
# Retained first-window functions: the multi-stream cube product

Paper, Section `cllt:block-transfer` ("keep the retained factor through the upper elimination
and lower pairings. Only its modulus bound and `O(Q)` endpoints are used until the final cube")
in the proof of Theorem `c:ostrowski-local`.

The retained characters `e(θ_j Z_h(y + c_j))` of `c:ostrowski-cube` (`PisotNumeration.COst.costcB`) are
replaced by arbitrary bounded functions `G_j` of the word `w_{[0,h)}(y + c_j)`:

* `brlB a h G c y = ∏_j G_j(w_{[0,h)}(y + c_j))`, the cube product `brlCubeProd` and the
  retained cube `brlCubeA` (as `costcCubeA`);
* the facts used by the lower elimination: periodicity, measurability, modulus at most one, the
  identification with `complexCube` along a flow, periodicity in the increments and the
  Lipschitz bound in the increments (only the `O(q_h)` endpoints of the level-`h` cells enter);
* `brl_cubeA_eq_costrCubeM`: for the streams `𝒞^{s_j} R` this is the cube `costrCubeM` of the
  statement.

Adapted from `PisotNumeration/COstLCube.lean` and `PisotNumeration/COstKRedA.lean` (the digit sum `Z_h` is
replaced by the word, `costl_Z_of_cell` by `costl_word_of_cell`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Definitions -/

/-- `B(y) = ∏_j G_j(w_{[0,h)}(y + c_j))`. -/
def brlB (a : ℕ → ℕ) (h : ℕ) {r : ℕ} (G : Fin r → List ℕ → ℂ) (c : Fin r → ℝ) (y : ℝ) : ℂ :=
  ∏ j, G j (costlWord a 0 h (y + c j))

/-- The cube product `∏_{ξ ∈ {0,1}^J} 𝒞^{|ξ|} B(y + ξ·z)`. -/
def brlCubeProd (a : ℕ → ℕ) (h : ℕ) {r J : ℕ} (G : Fin r → List ℕ → ℂ) (c : Fin r → ℝ)
    (z : Fin J → ℝ) (y : ℝ) : ℂ :=
  ∏ ξ : Fin J → Bool, ccubeConj (ccubeWeight ξ) (brlB a h G c (y + ∑ l, if ξ l then z l else 0))

/-- The retained cube `𝒜(c) = ∫_{𝕋^J} |∫_𝕋 ∏_ξ 𝒞^{|ξ|} B(y + ξ·z) dy| dz`. -/
def brlCubeA (a : ℕ → ℕ) (h : ℕ) {r : ℕ} (G : Fin r → List ℕ → ℂ) (c : Fin r → ℝ) (J : ℕ) :
    ℝ :=
  ∫ z in Set.pi Set.univ (fun _ : Fin J => Set.Ico (0 : ℝ) 1),
    ‖∫ y in Set.Ico (0 : ℝ) 1, brlCubeProd a h G c z y‖

/-! ### Words: periodicity, cells, measurability -/

lemma brl_word_add_int (hb : Bounded a A) (lo hi : ℕ) (x : ℝ) (m : ℤ) :
    costlWord a lo hi (x + m) = costlWord a lo hi x := by
  unfold costlWord
  refine List.map_congr_left fun j _ => ?_
  exact costk_circDigit_add_int hb _ x m

lemma brl_word_eq_ofFn (lo hi : ℕ) (x : ℝ) :
    costlWord a lo hi x = List.ofFn (fun j : Fin (hi - lo) => circDigit a (lo + j) x) := by
  unfold costlWord
  apply List.ext_getElem <;> simp

/-- Functions of a word are measurable. -/
lemma brl_word_measurable (hb : Bounded a A) (lo hi : ℕ) (Φ : List ℕ → ℂ) :
    Measurable fun x : ℝ => Φ (costlWord a lo hi x) := by
  have e : (fun x : ℝ => Φ (costlWord a lo hi x)) =
      (fun t : Fin (hi - lo) → ℕ => Φ (List.ofFn t)) ∘
        (fun x : ℝ => fun j : Fin (hi - lo) => circDigit a (lo + j) x) := by
    funext x
    simp only [Function.comp, brl_word_eq_ofFn]
  rw [e]
  exact (measurable_of_countable _).comp
    (measurable_pi_iff.mpr fun j => costk_circDigit_measurable hb _)

/-! ### The product `B` -/

lemma brl_B_add_int (hb : Bounded a A) (h : ℕ) {r : ℕ} (G : Fin r → List ℕ → ℂ)
    (c : Fin r → ℝ) (x : ℝ) (m : ℤ) : brlB a h G c (x + m) = brlB a h G c x := by
  unfold brlB
  refine prod_congr rfl fun j _ => ?_
  rw [show x + m + c j = (x + c j) + m by ring, brl_word_add_int hb]

lemma brl_B_norm_le (h : ℕ) {r : ℕ} {G : Fin r → List ℕ → ℂ} (hG : ∀ j w, ‖G j w‖ ≤ 1)
    (c : Fin r → ℝ) (y : ℝ) : ‖brlB a h G c y‖ ≤ 1 := by
  unfold brlB
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hG j _

lemma brl_ccubeConj_norm (n : ℕ) (z : ℂ) : ‖ccubeConj n z‖ = ‖z‖ := by
  unfold ccubeConj
  split_ifs
  · rfl
  · exact Complex.norm_conj z

lemma brl_cubeProd_norm_le (h : ℕ) {r J : ℕ} {G : Fin r → List ℕ → ℂ}
    (hG : ∀ j w, ‖G j w‖ ≤ 1) (c : Fin r → ℝ) (z : Fin J → ℝ) (y : ℝ) :
    ‖brlCubeProd a h G c z y‖ ≤ 1 := by
  unfold brlCubeProd
  rw [norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun ξ _ => ?_
  rw [brl_ccubeConj_norm]
  exact brl_B_norm_le h hG c _

/-! ### Measurability of the cube -/

lemma brl_cubeProd_measurable (hb : Bounded a A) {r J : ℕ} (h : ℕ) (G : Fin r → List ℕ → ℂ)
    (c : Fin r → ℝ) :
    Measurable fun p : (Fin J → ℝ) × ℝ => brlCubeProd a h G c p.1 p.2 := by
  unfold brlCubeProd
  refine Finset.measurable_prod _ fun ξ _ => (costk_ccubeConj_measurable _).comp ?_
  unfold brlB
  refine Finset.measurable_prod _ fun j _ => ?_
  refine (brl_word_measurable hb 0 h (G j)).comp ?_
  refine (measurable_snd.add (Finset.measurable_sum _ fun l _ => ?_)).add_const _
  by_cases hl : ξ l
  · simp only [hl, ite_true]; exact (measurable_pi_apply l).comp measurable_fst
  · simp only [hl, Bool.false_eq_true, ite_false]; exact measurable_const

lemma brl_cubeProd_meas (hb : Bounded a A) (h : ℕ) {r J : ℕ} (G : Fin r → List ℕ → ℂ)
    (c : Fin r → ℝ) (z : Fin J → ℝ) : Measurable (brlCubeProd a h G c z) :=
  Measurable.of_uncurry_left (f := brlCubeProd a h G c) (brl_cubeProd_measurable hb (J := J) h G c)

lemma brl_cubeInt_measurable (hb : Bounded a A) {r J : ℕ} (h : ℕ) (G : Fin r → List ℕ → ℂ)
    (c : Fin r → ℝ) :
    Measurable fun z : Fin J → ℝ => ‖∫ y in Set.Ico (0 : ℝ) 1, brlCubeProd a h G c z y‖ := by
  have h1 := (brl_cubeProd_measurable hb (J := J) h G c).stronglyMeasurable
  exact (h1.integral_prod_right' (ν := costkLam)).measurable.norm

lemma brl_cubeInt_le {r J : ℕ} (h : ℕ) {G : Fin r → List ℕ → ℂ} (hG : ∀ j w, ‖G j w‖ ≤ 1)
    (c : Fin r → ℝ) (z : Fin J → ℝ) :
    ‖∫ y in Set.Ico (0 : ℝ) 1, brlCubeProd a h G c z y‖ ≤ 1 := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (0 : ℝ) 1) (C := 1)
    (f := brlCubeProd a h G c z) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
    (fun y _ => brl_cubeProd_norm_le h hG c z y)
  have hv : (volume : Measure ℝ).real (Set.Ico (0 : ℝ) 1) = 1 := by simp [Measure.real]
  rw [hv, one_mul] at this
  exact this

lemma brl_cubeA_nonneg (h : ℕ) {r : ℕ} (G : Fin r → List ℕ → ℂ) (c : Fin r → ℝ) (J : ℕ) :
    0 ≤ brlCubeA a h G c J :=
  setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun _ _ => norm_nonneg _

/-! ### The cube along a flow -/

/-- Paper, c:ostrowski-local (proof): the differenced retained functions along the flow form
the cube product. -/
lemma brl_cube_eq (h : ℕ) {r J : ℕ} (G : Fin r → List ℕ → ℂ) (c : Fin r → ℝ) (b : Fin J → ℤ)
    (y₀ v : ℝ) (t : ℤ) :
    complexCube (fun τ : ℤ => brlB a h G c (y₀ + τ * v)) b t =
      brlCubeProd a h G c (fun l => (b l : ℝ) * v) (y₀ + t * v) := by
  unfold complexCube brlCubeProd
  refine Fintype.prod_equiv (clowFBoolEquiv J).symm _ _ fun ω => ?_
  rw [clowF_conjugatePow_eq]
  have hw : ccubeWeight ((clowFBoolEquiv J).symm ω) = ω.card := by
    unfold ccubeWeight; congr 1; ext i; simp [clowFBoolEquiv]
  have hs : ∑ l, (if (clowFBoolEquiv J).symm ω l then (b l : ℝ) * v else 0) =
      ∑ i ∈ ω, (b i : ℝ) * v := by
    rw [← sum_filter]; congr 1; ext i; simp [clowFBoolEquiv]
  have harg : y₀ + (((t + ∑ i ∈ ω, b i : ℤ) : ℝ)) * v =
      y₀ + (t : ℝ) * v + ∑ i ∈ ω, (b i : ℝ) * v := by
    push_cast
    rw [← sum_mul]; ring
  dsimp only
  rw [hw, hs, harg]

/-- The cube product is periodic in the increments. -/
lemma brl_cubeProd_fract (hb : Bounded a A) (h : ℕ) {r J : ℕ} (G : Fin r → List ℕ → ℂ)
    (c : Fin r → ℝ) (z : Fin J → ℝ) (y : ℝ) :
    brlCubeProd a h G c (fun l => Int.fract (z l)) y = brlCubeProd a h G c z y := by
  unfold brlCubeProd
  refine prod_congr rfl fun ξ _ => ?_
  congr 1
  have e : ∀ l, (if ξ l then Int.fract (z l) else 0) =
      (if ξ l then z l else 0) + (((if ξ l then -⌊z l⌋ else 0 : ℤ)) : ℝ) := by
    intro l
    split_ifs
    · rw [Int.fract]; push_cast; ring
    · simp
  simp_rw [e, sum_add_distrib, ← add_assoc]
  rw [← Int.cast_sum, brl_B_add_int hb]

/-- Paper, c:ostrowski-local (proof): the base integral of the cube product is Lipschitz in the
increments; only the endpoints of the level-`h` cells enter. -/
lemma brl_cubeInt_lip (hb : Bounded a A) (h : ℕ) {r J : ℕ} {G : Fin r → List ℕ → ℂ}
    (hG : ∀ j w, ‖G j w‖ ≤ 1) (c : Fin r → ℝ)
    {z z' : Fin J → ℝ} {ρ : ℝ} (hρ : J * ρ ≤ 1) (hzz : ∀ l, |z l - z' l| < ρ) :
    ‖∫ y in Set.Ico (0 : ℝ) 1, brlCubeProd a h G c z' y‖ ≤
      ‖∫ y in Set.Ico (0 : ℝ) 1, brlCubeProd a h G c z y‖ +
        2 * (2 ^ J * r * (2 * q a h) * (J * ρ)) := by
  set f := brlCubeProd a h G c z with hf
  set f' := brlCubeProd a h G c z' with hf'
  have hfm := brl_cubeProd_meas hb h G c z
  have hfm' := brl_cubeProd_meas hb h G c z'
  have hint : ∀ g : ℝ → ℂ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      Integrable g (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun g hg hg1 =>
    Measure.integrableOn_of_bounded (M := 1) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      hg.aestronglyMeasurable (ae_of_all _ fun y => hg1 y)
  have hsub : ∫ y in Set.Ico (0 : ℝ) 1, f' y = (∫ y in Set.Ico (0 : ℝ) 1, f y) +
      ∫ y in Set.Ico (0 : ℝ) 1, (f' y - f y) := by
    rw [integral_sub (hint f' hfm' (brl_cubeProd_norm_le h hG c z'))
      (hint f hfm (brl_cubeProd_norm_le h hG c z))]
    ring
  rw [hsub]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  set Bad := Set.Ico (0 : ℝ) 1 ∩ {y | f' y ≠ f y} with hBad
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Bad) measurableSet_Ico
    Set.inter_subset_left (fun y hy => by
      have : ¬ (f' y ≠ f y) := fun hne => hy.2 ⟨hy.1, hne⟩
      push Not at this
      rw [this, sub_self])]
  have hBfin : volume Bad < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
  refine (norm_setIntegral_le_of_norm_le_const hBfin (C := 2) fun y _ => ?_).trans ?_
  · refine (norm_sub_le _ _).trans ?_
    have h1 := brl_cubeProd_norm_le (a := a) h hG c z' y
    have h2 := brl_cubeProd_norm_le (a := a) h hG c z y
    linarith
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  -- the bad set lies in the union of the cell-change sets
  set s : (Fin J → Bool) → Fin r → (Fin J → ℝ) → ℝ := fun ξ j w =>
    (∑ l, if ξ l then w l else 0) + c j with hs
  have hcov : Bad ⊆ ⋃ ξ ∈ (univ : Finset (Fin J → Bool)), ⋃ j ∈ (univ : Finset (Fin r)),
      {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a h (y + s ξ j z') ≠ cellIndex a h (y + s ξ j z)}
      := by
    rintro y ⟨hy, hne⟩
    by_contra hc
    simp only [Set.mem_iUnion, mem_univ, exists_true_left, Set.mem_ofPred_eq, not_exists,
      not_and, not_not] at hc
    apply hne
    simp only [hf, hf', brlCubeProd, brlB]
    refine prod_congr rfl fun ξ _ => ?_
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have := costl_word_of_cell (lo := 0) (hi := h) hb le_rfl (hc ξ j hy)
    simp only [hs, ← add_assoc] at this
    rw [this]
  have hpiece : ∀ ξ j, volume {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
      cellIndex a h (y + s ξ j z') ≠ cellIndex a h (y + s ξ j z)} ≤
        ENNReal.ofReal (2 * q a h * (J * ρ)) := by
    intro ξ j
    have hd : |s ξ j z' - s ξ j z| ≤ J * ρ := by
      simp only [hs]
      rw [show (∑ l, if ξ l then z' l else 0) + c j - ((∑ l, if ξ l then z l else 0) + c j) =
        ∑ l, ((if ξ l then z' l else 0) - if ξ l then z l else 0) by
          rw [sum_sub_distrib]; ring]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l, |(if ξ l then z' l else 0) - if ξ l then z l else 0| ≤ ∑ _l : Fin J, ρ :=
            sum_le_sum fun l _ => by
              split_ifs
              · rw [abs_sub_comm]; exact (hzz l).le
              · simp only [sub_self, abs_zero]
                exact le_trans (abs_nonneg _) (hzz l).le
        _ = J * ρ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hconv : ∀ u : ℝ, 0 ≤ u → ((2 * q a h : ℕ) : ENNReal) * ENNReal.ofReal u =
        ENNReal.ofReal (2 * q a h * u) := by
      intro u hu
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast; ring_nf
    rcases le_total (s ξ j z) (s ξ j z') with hle | hle
    · refine (costl_vol_cell_ne hb h hle (by
        linarith [le_abs_self (s ξ j z' - s ξ j z)])).trans ?_
      rw [hconv _ (by linarith)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (le_abs_self _).trans hd
    · have heq : {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
          cellIndex a h (y + s ξ j z') ≠ cellIndex a h (y + s ξ j z)} =
          {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
          cellIndex a h (y + s ξ j z) ≠ cellIndex a h (y + s ξ j z')} := by
        ext y; simp only [Set.mem_ofPred_eq, ne_comm]
      rw [heq]
      refine (costl_vol_cell_ne hb h hle (by
        rw [abs_sub_comm] at hd; linarith [le_abs_self (s ξ j z - s ξ j z')])).trans ?_
      rw [hconv _ (by linarith)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [abs_sub_comm] at hd
      exact (le_abs_self _).trans hd
  have hvol : volume Bad ≤ ENNReal.ofReal (2 ^ J * r * (2 * q a h) * (J * ρ)) := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (sum_le_sum fun ξ _ => measure_biUnion_finset_le _ _).trans ?_
    refine (sum_le_sum fun ξ _ => sum_le_sum fun j _ => hpiece ξ j).trans (le_of_eq ?_)
    rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast; ring
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by
    have : (0 : ℝ) ≤ J * ρ := by
      by_cases hJ : J = 0
      · simp [hJ]
      · have hρ0 : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) (hzz ⟨0, by omega⟩)
        positivity
    positivity) hvol

/-! ### The cube of the statement -/

/-- For the streams `𝒞^{s_j} R` the retained cube is `costrCubeM a h R s c J`. -/
lemma brl_cubeA_eq_costrCubeM (h : ℕ) (R : List ℕ → ℂ) {r : ℕ} (sgn : Fin r → Bool)
    (c : Fin r → ℝ) (J : ℕ) :
    brlCubeA a h (fun j w => ccubeConj (if sgn j then 1 else 0) (R w)) c J =
      costrCubeM a h R sgn c J := by
  unfold brlCubeA costrCubeM brlCubeProd brlB
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun z _ => ?_
  dsimp only
  congr 2
  funext y
  refine prod_congr rfl fun ξ _ => ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [show y + (∑ l, if ξ l then z l else 0) + c j = y + c j + ∑ l, if ξ l then z l else 0 by
    ring]

end GelfondSarnak.LocalLaws
