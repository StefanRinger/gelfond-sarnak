import GelfondSarnak.PisotNumeration.CQLocTail
import GelfondSarnak.PisotNumeration.CQNegComb
import GelfondSarnak.PisotNumeration.CSmp4Grid

/-!
# Paired quadratic words: reading the mirror words from the upper grid

Paper, proof of Proposition `c:quadratic-sampling` (with Lemma `c:quadratic-reflection`): for
an integer `v ≥ 0` the mirror word of the window `[rW − W, rW)`, i.e. the digits of `v` on
`[1 − rW, 1 − rW + W)`, is a function of the grid cell of the upper point
`p_b(v) = π(−β^{−b} v, 0)`, `b = (r+1)W`, outside a set of cells of Haar measure `O(Q^{−c})`.

The mirror digits are the digits of `y = v β^{rW−1}` on `[0, W)`; they are read from the points
`p_{2W₁}(y)` (low half, `W₁ = ⌊W/2⌋`) and `p_{W+W₂}(y)` (high half, `W₂ = W − W₁`) by
Lemma `c:window-reading` (a) at the widths `W₁, W₂`. Since `βγ = −1`, these points are the images
`T_{e,n} p_b(v)` with the integer matrices `T_{e,n} = (−1)^{e+n} M^{−n} 𝓡` (`e + n = b`), which
preserve Haar measure and expand by `O(β^n)`, `n ≤ 2.5 W + 2` (`CQuadData.cqloc_T_point`,
`CQuadData.cqloc_T_lip`). A cell is good if some point of it is mapped outside the exceptional
sets; the bad cells lie in `T⁻¹E` (`cqloc_read_robust`).

* `CQuadData.cqlocT`, `CQuadData.cqloc_T_mp`, `CQuadData.cqloc_T_point`,
  `CQuadData.cqloc_T_lip`, `CQuadData.cqloc_cell_close`;
* `cqloc_read_robust`: the abstract good-cell reading through a torus endomorphism.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Polynomial

/-! ### The abstract reading through an endomorphism -/

section abstract

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper: c:quadratic-sampling. If the words of depth-`2n` codings are determined on
`ρ`-neighbourhoods of the points outside `E`, and the endomorphism `M` maps each grid cell into a
set of coordinatewise diameter `≤ ρ`, then the word at `M x` is a function of the cell of `x`,
outside the cells contained in `M⁻¹ E`. -/
theorem cqloc_read_robust {R n : ℕ} (M : Matrix (Fin (dimP β)) (Fin (dimP β)) ℤ) {ρ : ℝ}
    (E : Set (CTorV β))
    (hE : ∀ x ∉ E, ∃ w : List ℕ, ∀ x' : CTorV β, (∀ i, dist (x' i) (x i) ≤ ρ) →
      ∀ κ : CTorCoding β x' (2 * n), κ.word.drop n = w)
    (hlip : ∀ g (x₁ x₂ : CTorV β), x₁ ∈ ctorCell R g → x₂ ∈ ctorCell R g →
      ∀ i, dist (ctorEndo M x₁ i) (ctorEndo M x₂ i) ≤ ρ) :
    ∃ (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R)),
      (⋃ g ∈ bad, ctorCell R g) ⊆ ctorEndo M ⁻¹' E ∧
      ∀ g ∉ bad, ∀ x ∈ ctorCell R g, ∀ κ : CTorCoding β (ctorEndo M x) (2 * n),
        κ.word.drop n = read g := by
  set bad : Set (Fin (dimP β) → Fin R) := {g | ∀ x ∈ ctorCell R g, ctorEndo M x ∈ E} with hbad
  set read : (Fin (dimP β) → Fin R) → List ℕ := fun g =>
    if h : ∃ x ∈ ctorCell R g, ctorEndo M x ∉ E then
      Classical.choose (hE _ (Classical.choose_spec h).2)
    else [] with hread
  refine ⟨read, bad, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 hx
    exact hg x hxg
  · intro g hg x hx κ
    have h : ∃ x ∈ ctorCell R g, ctorEndo M x ∉ E := by
      by_contra hc
      push Not at hc
      exact hg hc
    have hspec := Classical.choose_spec (hE _ (Classical.choose_spec h).2)
    have hr : read g = Classical.choose (hE _ (Classical.choose_spec h).2) := by
      simp only [hread, h, ↓reduceDIte]
    rw [hr]
    exact hspec _ (hlip g _ _ hx (Classical.choose_spec h).1) κ

end abstract

namespace CQuadData

variable (q : CQuadData)

/-! ### The mirror maps -/

/-- The mirror map `T_{e,n} = (−1)^{e+n} M^{−n} 𝓡` (an integer matrix). -/
def cqlocT (e n : ℕ) : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ :=
  ((-1 : ℤ) ^ (e + n)) • (calgAinvN q.β ^ n * cqnRefl q)

theorem cqloc_T_det (e n : ℕ) : (q.cqlocT e n).det ≠ 0 := by
  unfold cqlocT
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_pow]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))
    (mul_ne_zero (pow_ne_zero _ (cqn_ainv_det q)) (cqn_refl_det q))

/-- The mirror maps preserve Haar measure. -/
theorem cqloc_T_mp (e n : ℕ) : MeasurePreserving (ctorEndo (q.cqlocT e n)) volume volume :=
  ctorTor_endo_measurePreserving _ (q.cqloc_T_det e n)

theorem cqloc_phys_T (e n : ℕ) (l : Fin (dimP q.β) → ℝ) :
    phys q.β (cqnAct q (q.cqlocT e n) l) = -((-1 : ℝ) ^ (e + n)) * cqnC q l / q.β ^ n := by
  unfold cqlocT
  rw [cqnAct_smul, cqn_phys_smul, cqnAct_mul, cqn_phys_Ainv_pow, cqn_phys_refl]
  push_cast
  ring

theorem cqloc_cqnC_T (e n : ℕ) (l : Fin (dimP q.β) → ℝ) :
    cqnC q (cqnAct q (q.cqlocT e n) l) = -((-1 : ℝ) ^ (e + n)) * phys q.β l / q.γ ^ n := by
  unfold cqlocT
  rw [cqnAct_smul, cqnC_smul, cqnAct_mul, cqnC_Ainv_pow, cqnC_refl]
  push_cast
  ring

/-- The lattice vector of `v β^e ∈ ℤ[β]`: value `v β^e`, conjugate `v γ^e`. -/
theorem cqloc_lattice (v : ℕ) (e : ℕ) : ∃ c : Fin (dimP q.β) → ℤ,
    phys q.β (fun i => (c i : ℝ)) = v * q.β ^ e ∧ cqnC q (fun i => (c i : ℝ)) = v * q.γ ^ e := by
  obtain ⟨m, k, h1, h2⟩ := q.pair (C (v : ℤ) * X ^ e)
  simp only [map_mul, map_natCast, map_pow, aeval_X] at h1 h2
  refine ⟨fun i => if i = cqnI0 q then m else k, ?_, ?_⟩
  · rw [cqn_phys]
    simp only [↓reduceIte, (cqn_ne q).symm]
    linarith
  · unfold cqnC
    simp only [↓reduceIte, (cqn_ne q).symm]
    linarith

/-- Paper: c:quadratic-reflection. For an integer `v ≥ 0` and `e + n = b`,
`T_{e,n} p_b(v) = p_0(v β^e)`: `T_{e,n} π(−β^{−b}v, 0) = π(−β^e v, 0)`. -/
theorem cqloc_T_point (h : q.σ = -1) (v : ℕ) (e n : ℕ) :
    ctorEndo (q.cqlocT e n) (ctorProj (physPoint q.β (-((v : ℝ) / q.β ^ (e + n))))) =
      ctorProj (physPoint q.β (-((v : ℝ) * q.β ^ e))) := by
  obtain ⟨c, hc1, hc2⟩ := q.cqloc_lattice v e
  have hb0 := q.beta_pos
  rw [cqn_endo_proj]
  have key : cqnAct q (q.cqlocT e n) (physPoint q.β (-((v : ℝ) / q.β ^ (e + n)))) =
      physPoint q.β (-((v : ℝ) * q.β ^ e)) + fun i => (c i : ℝ) := by
    apply cqn_vec_ext q
    · rw [cqloc_phys_T, cqnC_physPoint, phys_add, phys_physPoint, hc1]
      ring
    · rw [cqloc_cqnC_T, phys_physPoint, cqnC_add, cqnC_physPoint, hc2, q.neg_gamma h, div_pow,
        div_pow, pow_add]
      have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
      have hs0 : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hbn : q.β ^ n ≠ 0 := pow_ne_zero _ hb0.ne'
      have hbe : q.β ^ e ≠ 0 := pow_ne_zero _ hb0.ne'
      field_simp
      ring
  rw [key, ctorProj_add_intVec]

/-! ### Expansion of the mirror maps -/

/-- The expansion constant of the mirror maps. -/
def cqlocLip : ℝ := (q.β * (1 + q.β) + 2) / (q.β - q.γ)

theorem cqloc_beta_sub_gamma (h : q.σ = -1) : 0 < q.β - q.γ := by
  obtain ⟨-, -, -, -, hg⟩ := q.neg_range h
  linarith [q.beta_pos]

theorem cqloc_Lip_pos (h : q.σ = -1) : 0 < q.cqlocLip := by
  unfold cqlocLip
  have := q.beta_pos
  exact div_pos (by positivity) (q.cqloc_beta_sub_gamma h)

/-- `|(T_{e,n} δ)_i| ≤ L β^n m` for `|δ_i| ≤ m`. -/
theorem cqloc_T_lip (h : q.σ = -1) (e n : ℕ) {δ : Fin (dimP q.β) → ℝ} {m : ℝ}
    (hδ : ∀ i, |δ i| ≤ m) (i : Fin (dimP q.β)) :
    |cqnAct q (q.cqlocT e n) δ i| ≤ q.cqlocLip * q.β ^ n * m := by
  have hb := q.one_lt
  have hb0 := q.beta_pos
  have hbg := q.cqloc_beta_sub_gamma h
  obtain ⟨-, -, -, hg1, hg0⟩ := q.neg_range h
  have hga : |q.γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hm : 0 ≤ m := le_trans (abs_nonneg _) (hδ i)
  have hbn : 1 ≤ q.β ^ n := one_le_pow₀ hb.le
  set u := cqnAct q (q.cqlocT e n) δ with hu
  have hpu := q.cqloc_phys_T e n δ
  have hcu := q.cqloc_cqnC_T e n δ
  rw [← hu] at hpu hcu
  have hs : |(-1 : ℝ) ^ (e + n)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have hδ0 := hδ (cqnI0 q)
  have hδ1 := hδ (cqnI1 q)
  have hpδ : |phys q.β δ| ≤ (1 + q.β) * m := by
    rw [cqn_phys]
    calc |δ (cqnI0 q) + δ (cqnI1 q) * q.β| ≤ |δ (cqnI0 q)| + |δ (cqnI1 q)| * q.β := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hb0]
      _ ≤ m + m * q.β := by gcongr
      _ = (1 + q.β) * m := by ring
  have hcδ : |cqnC q δ| ≤ 2 * m := by
    unfold cqnC
    calc |δ (cqnI0 q) + δ (cqnI1 q) * q.γ| ≤ |δ (cqnI0 q)| + |δ (cqnI1 q)| * |q.γ| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
      _ ≤ m + m * 1 := by gcongr
      _ = 2 * m := by ring
  have hpu' : |phys q.β u| ≤ 2 * m := by
    rw [hpu, abs_div, abs_mul, abs_neg, hs, one_mul, abs_of_pos (pow_pos hb0 n)]
    rw [div_le_iff₀ (pow_pos hb0 n)]
    nlinarith
  have hcu' : |cqnC q u| ≤ (1 + q.β) * m * q.β ^ n := by
    rw [hcu, abs_div, abs_mul, abs_neg, hs, one_mul, abs_pow, q.cqloc_abs_gamma, div_pow,
      one_pow, div_div_eq_mul_div, div_one]
    exact mul_le_mul_of_nonneg_right hpδ (pow_nonneg hb0.le n)
  have hu0 : u (cqnI0 q) = (q.β * cqnC q u - q.γ * phys q.β u) / (q.β - q.γ) := by
    rw [cqn_phys]; unfold cqnC; field_simp; ring
  have hu1 : u (cqnI1 q) = (phys q.β u - cqnC q u) / (q.β - q.γ) := by
    rw [cqn_phys]; unfold cqnC; field_simp; ring
  have hLip : q.cqlocLip * q.β ^ n * m = (q.β * (1 + q.β) + 2) * q.β ^ n * m / (q.β - q.γ) := by
    unfold cqlocLip; ring
  rw [hLip, le_div_iff₀ hbg]
  rcases cqn_cases q i with rfl | rfl
  · rw [hu0, abs_div, abs_of_pos hbg, div_mul_cancel₀ _ hbg.ne']
    calc |q.β * cqnC q u - q.γ * phys q.β u| ≤ q.β * |cqnC q u| + |q.γ| * |phys q.β u| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hb0]
      _ ≤ q.β * ((1 + q.β) * m * q.β ^ n) + 1 * (2 * m) := by
          gcongr
      _ ≤ (q.β * (1 + q.β) + 2) * q.β ^ n * m := by nlinarith
  · rw [hu1, abs_div, abs_of_pos hbg, div_mul_cancel₀ _ hbg.ne']
    calc |phys q.β u - cqnC q u| ≤ |phys q.β u| + |cqnC q u| := abs_sub _ _
      _ ≤ 2 * m + (1 + q.β) * m * q.β ^ n := add_le_add hpu' hcu'
      _ ≤ (q.β * (1 + q.β) + 2) * q.β ^ n * m := by
          nlinarith [mul_nonneg hm (sub_nonneg.2 hbn), mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + q.β)
            (mul_nonneg hm (pow_nonneg hb0.le n))) (sub_nonneg.2 hb.le)]

/-- Two points of one grid cell are mapped by `T_{e,n}` to points within `L β^n / R`. -/
theorem cqloc_cell_close (h : q.σ = -1) {R : ℕ} (hR : 0 < R) (e n : ℕ)
    {g : Fin (dimP q.β) → Fin R} {x₁ x₂ : CTorV q.β} (h₁ : x₁ ∈ ctorCell R g)
    (h₂ : x₂ ∈ ctorCell R g) (i : Fin (dimP q.β)) :
    dist (ctorEndo (q.cqlocT e n) x₁ i) (ctorEndo (q.cqlocT e n) x₂ i) ≤
      q.cqlocLip * q.β ^ n / R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨y₁, hy₁, rfl⟩ := h₁
  obtain ⟨y₂, hy₂, rfl⟩ := h₂
  have hδ : ∀ k, |(y₁ - y₂) k| ≤ 1 / R := by
    intro k
    obtain ⟨a1, a2⟩ := hy₁ k
    obtain ⟨b1, b2⟩ := hy₂ k
    have e1 : ((g k : ℕ) + 1 : ℝ) / R = ((g k : ℕ) : ℝ) / R + 1 / R := by ring
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith
  rw [cqn_endo_proj, cqn_endo_proj, dist_eq_norm]
  simp only [ctorProj]
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  have hlin : cqnAct q (q.cqlocT e n) y₁ i - cqnAct q (q.cqlocT e n) y₂ i =
      cqnAct q (q.cqlocT e n) (y₁ - y₂) i := by
    unfold cqnAct
    rw [Matrix.mulVec_sub]
    rfl
  rw [hlin]
  have h1 := round_le (cqnAct q (q.cqlocT e n) (y₁ - y₂) i) 0
  rw [Int.cast_zero, sub_zero] at h1
  refine h1.trans ?_
  have := q.cqloc_T_lip h e n hδ i
  rw [mul_one_div] at this
  exact this

end CQuadData

end GelfondSarnak.PisotNumeration
