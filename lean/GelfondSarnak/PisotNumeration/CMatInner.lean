import GelfondSarnak.PisotNumeration.CMatCycleMP
import GelfondSarnak.PisotNumeration.CMatAlg

/-!
# The bound at fixed offsets and directions (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube` ("Class averaging" and the last
paragraph): independently cycle at all centres and average in low-to-high order; the product of
class averages and intervening permutations has norm at most `(1 − ε)^{c₄W}` when `c₄W`
centres succeed; the failures are integrated.

`cmat_inner_bound` (abstract form, the analogue of `ccubeK_inner_bound` for `c:cube`): let the
class cycling of `CMatCycle` act on a probability space with translation-invariant measure, and
let `Reg` be a measurable set of good points at which the integrand along every move is a
*framed chain*: `G(shift x m) = c · Φ(comp_m s)` with `|c| ≤ 1`, `Φ ∈ 𝓗 ⊗ ℂ^{V₂}`, `‖Φ‖ ≤ B`,
stages normalizing `K`, and successful classes (`CMatGen`) at the positioned centres. Then
`‖∫ G‖ ≤ B (1 − ε)^{N₀} + μ(Regᶜ) + μ{x ∈ Reg : fewer than N₀ positioned centres}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open MeasureTheory GelfondSarnak.Pisot

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] {N n : ℕ}
  {t : Fin N → Fin n → X} {pos : Fin N → X → Option (Fin n)}

open Classical in
/-- The number of positioned centres. -/
def cmatActive (pos : Fin N → X → Option (Fin n)) (x : X) : ℕ :=
  (Finset.univ.filter fun v => pos v x ≠ none).card

theorem cmat_active_measurable (hpos : ∀ v o, MeasurableSet {x | pos v x = o}) :
    Measurable (cmatActive pos) := by
  classical
  refine measurable_to_countable' fun k => ?_
  have : cmatActive pos ⁻¹' {k} = ⋃ s : Finset (Fin N), ⋃ (_ : s.card = k),
      ⋂ v, {x | (v ∈ s) = (pos v x ≠ none)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq, exists_prop, cmatActive]
    constructor
    · intro h
      refine ⟨_, h, fun v => ?_⟩
      simp
    · rintro ⟨s, hs, hv⟩
      rw [← hs]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hv v]
  rw [this]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun v => ?_
  by_cases hv : v ∈ s
  · have : {x : X | (v ∈ s) = (pos v x ≠ none)} = {x | pos v x = none}ᶜ := by
      ext x; simp [hv]
    rw [this]; exact (hpos v none).compl
  · have : {x : X | (v ∈ s) = (pos v x ≠ none)} = {x | pos v x = none} := by
      ext x; simp [hv]
    rw [this]; exact hpos v none

theorem cmat_avgFun_measurable (hpos : ∀ v o, MeasurableSet {x | pos v x = o}) {G : X → ℂ}
    (hG : Measurable G) : Measurable (cmatAvgFun t pos G) := by
  classical
  unfold cmatAvgFun
  exact Measurable.ite (cmat_good_measurable hpos)
    (measurable_const.mul (Finset.measurable_sum _ fun m _ =>
      hG.comp (cmat_shift_measurable hpos m))) hG

theorem cmat_avgFun_norm_le [NeZero n] {G : X → ℂ} (hG1 : ∀ x, ‖G x‖ ≤ 1) (x : X) :
    ‖cmatAvgFun t pos G x‖ ≤ 1 := by
  classical
  unfold cmatAvgFun
  split_ifs
  · have hn : (0 : ℝ) < (n : ℝ) ^ N := pow_pos (by exact_mod_cast NeZero.pos n) _
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hn, mul_one]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m : Fin N → Fin n, ‖G (cmatShift t pos x m)‖ ≤ ∑ _m : Fin N → Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => hG1 _
      _ = (n : ℝ) ^ N := by simp [Fintype.card_fun]
  · exact hG1 x

variable {V V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₂] [DecidableEq V₂]

/-- A framed chain at `x`: the integrand along every move is `c · Φ(comp_m s)`. -/
def CMatFramed (K : Subgroup (Equiv.Perm V)) (t : Fin N → Fin n → X)
    (pos : Fin N → X → Option (Fin n)) (G : X → ℂ) (B : ℝ) (x : X) : Prop :=
  ∃ (S : Fin N → Fin n → Equiv.Perm V × Equiv.Perm V₂) (Φ : EuclideanSpace ℂ (V × V₂))
    (s : V × V₂) (c : ℂ), ‖c‖ ≤ 1 ∧ Φ ∈ perpSub (V₂ := V₂) K ∧ ‖Φ‖ ≤ B ∧
      (∀ v a, ∀ k ∈ K, (S v a).1 * k * (S v a).1⁻¹ ∈ K) ∧
      (∀ v, pos v x ≠ none → CMatGen K (fun a => (S v a).1⁻¹) (fun a => (S v a).2⁻¹)) ∧
      ∀ m, G (cmatShift t pos x m) = c * Φ (cmatComp N S m s)

/-- Paper: c:matrix-cube (the bound at fixed offsets and directions). -/
theorem cmat_inner_bound {μ : Measure X} [IsProbabilityMeasure μ]
    (htr : ∀ s : X, MeasurePreserving (· + s) μ μ) (K : Subgroup (Equiv.Perm V)) [NeZero n]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hcon : ∀ (σ : Fin n → Equiv.Perm V) (τ : Fin n → Equiv.Perm V₂),
      CMatGen K σ τ → ∀ v ∈ perpSub (V₂ := V₂) K,
        ‖((n : ℂ))⁻¹ • ∑ a, permOp (σ a) (τ a) v‖ ≤ (1 - ε) * ‖v‖)
    (hpos : ∀ v o, MeasurableSet {x | pos v x = o}) {G : X → ℂ} (hG : Measurable G)
    (hG1 : ∀ x, ‖G x‖ ≤ 1) {Reg : Set X} (hReg : MeasurableSet Reg)
    (hRegG : ∀ x ∈ Reg, CMatCycGood t pos x) {B : ℝ} (hB : 0 ≤ B)
    (hfr : ∀ x ∈ Reg, CMatFramed (V₂ := V₂) K t pos G B x) (N₀ : ℕ) :
    ‖∫ x, G x ∂μ‖ ≤ B * (1 - ε) ^ N₀ + μ.real Regᶜ +
      μ.real {x | x ∈ Reg ∧ cmatActive pos x < N₀} := by
  classical
  have hn : 0 < n := NeZero.pos n
  rw [cmat_cycle_avg hn hpos htr G hG hG1]
  set Bad : Set X := Regᶜ ∪ {x | x ∈ Reg ∧ cmatActive pos x < N₀} with hBad
  have hBadm : MeasurableSet Bad := hReg.compl.union (hReg.inter
    (measurableSet_lt (cmat_active_measurable hpos) measurable_const))
  have hpt : ∀ x, ‖cmatAvgFun t pos G x‖ ≤ B * (1 - ε) ^ N₀ + Bad.indicator 1 x := by
    intro x
    by_cases hx : x ∈ Bad
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have := cmat_avgFun_norm_le (t := t) (pos := pos) hG1 x
      have : 0 ≤ B * (1 - ε) ^ N₀ := mul_nonneg hB (pow_nonneg (by linarith) _)
      linarith
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hxR : x ∈ Reg := by
        by_contra h; exact hx (Or.inl h)
      have hact : N₀ ≤ cmatActive pos x := by
        by_contra h; exact hx (Or.inr ⟨hxR, by omega⟩)
      obtain ⟨S, Φ, s, c, hc, hΦ, hΦB, hS, hgen, heq⟩ := hfr x hxR
      have hval : cmatAvgFun t pos G x = c * cmatChainFun N S Φ s := by
        unfold cmatAvgFun
        rw [if_pos (hRegG x hxR)]
        simp only [heq, cmatChainFun, PiLp.toLp_apply]
        rw [← Finset.mul_sum]; ring
      set act : Finset (Fin N) := Finset.univ.filter fun v => pos v x ≠ none
      obtain ⟨-, hnorm⟩ := cmat_chain_bound hε1 hcon N S hS act
        (fun v hv => hgen v (Finset.mem_filter.1 hv).2) Φ hΦ
      rw [hval, norm_mul]
      have h1 : ‖cmatChainFun N S Φ s‖ ≤ (1 - ε) ^ act.card * ‖Φ‖ :=
        (cmat_norm_apply_le _ s).trans hnorm
      have h2 : (1 - ε) ^ act.card ≤ (1 - ε) ^ N₀ :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hact
      calc ‖c‖ * ‖cmatChainFun N S Φ s‖ ≤ 1 * ((1 - ε) ^ act.card * ‖Φ‖) :=
            mul_le_mul hc h1 (norm_nonneg _) zero_le_one
        _ ≤ (1 - ε) ^ N₀ * B := by
            rw [one_mul]
            exact mul_le_mul h2 hΦB (norm_nonneg _) (pow_nonneg (by linarith) _)
        _ = B * (1 - ε) ^ N₀ := mul_comm _ _
  have hAm := cmat_avgFun_measurable (t := t) hpos hG
  have hInd : Integrable (Bad.indicator (1 : X → ℝ)) μ :=
    (integrable_const 1).indicator hBadm
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_const (B * (1 - ε) ^ N₀)).add hInd) (Filter.Eventually.of_forall hpt)).trans ?_
  rw [show (fun x => B * (1 - ε) ^ N₀) + Bad.indicator 1 = fun x =>
      B * (1 - ε) ^ N₀ + Bad.indicator (1 : X → ℝ) x from rfl,
    integral_add (integrable_const _) hInd, integral_const, integral_indicator_one hBadm]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have : μ.real Bad ≤ μ.real Regᶜ + μ.real {x | x ∈ Reg ∧ cmatActive pos x < N₀} :=
    measureReal_union_le _ _
  linarith

end GelfondSarnak.PisotNumeration
