import GelfondSarnak.PisotNumeration.CLowHaar
import GelfondSarnak.PisotNumeration.CLowShell
import GelfondSarnak.PisotNumeration.CCubeStatement

/-!
# The retained cube as a cube product, and Haar replacement along a flow

Paper, c:pisot-lower-elimination (proof): "What remains is the retained cube. At height `R`,
its linear base can be replaced by Haar measure with a power error."

* `clowF_conjugatePow_eq`: the conjugation powers of the differencing agree with `ccubeConj`;
* `clowFBoolEquiv`: vertices `ω ∈ {0,1}^a` versus subsets of `[a]`;
* `clowF_complexCube_eq`: the differenced product `complexCube V δ t` of a product of digit
  characters is the cube product `ccubeProd Z θ c y x` of `c:cube` as soon as every vertex reads
  the digit sums of `Z` at the translated points;
* `clowF_flow_replace`: the flow mean of a sequence that agrees with a function `F` along the
  flow on all good cells (where `F` is constant) is close to the Haar integral of `F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Finset
open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem clowF_conjugatePow_eq (n : ℕ) (z : ℂ) : conjugatePow n z = ccubeConj n z := by
  induction n with
  | zero => simp [conjugatePow, ccubeConj]
  | succ n ih =>
    rw [conjugatePow, ih]
    unfold ccubeConj
    rcases Nat.even_or_odd n with h | h
    · rw [if_pos h, if_neg (Nat.not_even_iff_odd.2 (Even.add_one h))]
    · rw [if_neg (Nat.not_even_iff_odd.2 h), if_pos (Odd.add_one h), Complex.conj_conj]

/-- Vertices of the cube versus subsets. -/
def clowFBoolEquiv (a : ℕ) : (Fin a → Bool) ≃ Finset (Fin a) where
  toFun ω := Finset.univ.filter fun i => ω i = true
  invFun S i := decide (i ∈ S)
  left_inv ω := by funext i; simp
  right_inv S := by ext i; simp

/-- Paper, c:pisot-lower-elimination (proof): the differenced product of digit characters is
the cube product of `c:cube` when every vertex reads the digit sums `Z` at its point. -/
theorem clowF_complexCube_eq {a r : ℕ} (V : ℤ → ℂ) (δ : Fin a → ℤ) (t : ℤ)
    (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β) (y : Fin a → CTorV β)
    (x : CTorV β) (Dg : Fin r → ℤ → ℤ) (hV : ∀ s, V s = ∏ j, eR (θ j * (Dg j s : ℝ)))
    (hread : ∀ (S : Finset (Fin a)) (j : Fin r),
      Dg j (t + ∑ i ∈ S, δ i) = Z (x + ∑ i ∈ S, y i + c j)) :
    complexCube V δ t = ccubeProd Z θ c y x := by
  unfold complexCube ccubeProd
  rw [← Equiv.prod_comp (clowFBoolEquiv a)]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [clowF_conjugatePow_eq, hV]
  have hw : ccubeWeight ω = ((clowFBoolEquiv a) ω).card := rfl
  rw [hw]
  congr 1
  unfold ccubeF
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hread]
  congr 4
  unfold ccubeVertex
  congr 1
  simp only [clowFBoolEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_filter]

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): Haar replacement for a sequence which agrees
along the flow with a function `F` on all good cells of denominator `N_g`. -/
theorem clowF_flow_replace {ι : Type} [Fintype ι] [DecidableEq ι] {Ng T K : ℕ} (hNg : 0 < Ng)
    (hT : 0 < T) {δr : ℝ} (hδr : 0 < δr) (θ γ : ι → ℝ)
    (hres : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → δr ≤ dZ (dotR k θ))
    (F : UnitAddTorus ι → ℂ) (hFm : Measurable F) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (Gs : ℕ → ℂ) (hG1 : ∀ n, ‖Gs n‖ ≤ 1) (B : Finset (ι → Fin Ng))
    (hconst : ∀ g ∉ B, ∀ x ∈ clowCell Ng g, ∀ x' ∈ clowCell Ng g, F x = F x')
    (hagree : ∀ n < T, ∀ g ∉ B, ctorProj (fun i => γ i + n * θ i) ∈ clowCell Ng g →
      Gs n = F (ctorProj fun i => γ i + n * θ i)) :
    ‖(T : ℂ)⁻¹ * ∑ n ∈ range T, Gs n - ∫ x, F x‖ ≤
      4 * (B.card * (1 / (Ng : ℝ)) ^ Fintype.card ι) + 3 * ((Ng : ℝ) ^ Fintype.card ι *
        (18 * Fintype.card ι / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * Fintype.card ι) / (δr * T))) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set err := 18 * Fintype.card ι / Real.sqrt (K + 1) +
    ((K : ℝ) + 1) ^ (2 * Fintype.card ι) / (δr * T) with herr
  set v := (1 / (Ng : ℝ)) ^ Fintype.card ι with hv
  have hv0 : 0 ≤ v := by positivity
  have herr0 : 0 ≤ err := by positivity
  set x : ℕ → UnitAddTorus ι := fun n => ctorProj fun i => γ i + n * θ i with hx
  have hH := clow_haar_replace hNg hT hδr θ γ hres F hFm hF1 B hconst
  -- the sequence against `F` along the flow
  have hpt : ∀ n ∈ range T, ‖Gs n - F (x n)‖ ≤
      if clowIdx Ng hNg (x n) ∈ B then 2 else 0 := by
    intro n hn
    by_cases h : clowIdx Ng hNg (x n) ∈ B
    · rw [if_pos h]
      refine (norm_sub_le _ _).trans ?_
      linarith [hG1 n, hF1 (x n)]
    · rw [if_neg h, hagree n (Finset.mem_range.1 hn) _ h (clow_mem_cell_idx hNg _), sub_self,
        norm_zero]
  have hcnt : ∀ g, (((range T).filter fun n => x n ∈ clowCell Ng g).card : ℝ) / T ≤ v + err :=
    fun g => by
      have := clow_cell_count hNg hT hδr θ γ hres g
      linarith [(abs_le.1 this).2]
  have hsub : (range T).filter (fun n => clowIdx Ng hNg (x n) ∈ B) ⊆
      B.biUnion fun g => (range T).filter fun n => x n ∈ clowCell Ng g := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_biUnion]
    exact ⟨_, hn.2, Finset.mem_filter.2 ⟨hn.1, clow_mem_cell_idx hNg _⟩⟩
  have hBcard : (B.card : ℝ) ≤ (Ng : ℝ) ^ Fintype.card ι := by
    have := Finset.card_le_univ B
    rw [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  have hfirst : ‖(T : ℂ)⁻¹ * ∑ n ∈ range T, (Gs n - F (x n))‖ ≤ 2 * (B.card * (v + err)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    rw [div_le_iff₀ hT0]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : (((range T).filter fun n => clowIdx Ng hNg (x n) ∈ B).card : ℝ) ≤
        ∑ g ∈ B, (((range T).filter fun n => x n ∈ clowCell Ng g).card : ℝ) := by
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast this
    have h2 : ∑ g ∈ B, (((range T).filter fun n => x n ∈ clowCell Ng g).card : ℝ) ≤
        ∑ _g ∈ B, (v + err) * T := Finset.sum_le_sum fun g _ => by
      have := hcnt g
      rwa [div_le_iff₀ hT0] at this
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    nlinarith
  have hsplit : (T : ℂ)⁻¹ * ∑ n ∈ range T, Gs n - ∫ y, F y =
      (T : ℂ)⁻¹ * ∑ n ∈ range T, (Gs n - F (x n)) +
        ((T : ℂ)⁻¹ * ∑ n ∈ range T, F (x n) - ∫ y, F y) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hH' : ‖(T : ℂ)⁻¹ * ∑ n ∈ range T, F (x n) - ∫ y, F y‖ ≤
      2 * (B.card * v) + (Ng : ℝ) ^ Fintype.card ι * err := hH
  have h3 : (B.card : ℝ) * err ≤ (Ng : ℝ) ^ Fintype.card ι * err :=
    mul_le_mul_of_nonneg_right hBcard herr0
  nlinarith

end GelfondSarnak.PisotNumeration
