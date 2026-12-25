import GelfondSarnak.PisotNumeration.CCubeLInt

/-!
# The bound at fixed offsets and directions, with the joint hit set (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: at an active centre (base point and
directions in their chart boxes, all external offsets in the success set) the base point is a
forward point (`ccubeL_fw`). Hence the number of forward centres is at least the number of joint
hits, and `ccubeK_inner_bound` gives
`‖∫G‖ ≤ exp(−2N₀‖θ₀m‖²) + vol E + vol{x : fewer than N₀ joint hits}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
variable (β) in
/-- The joint failure set: fewer than `δL` of the trial depths `m + e_j` see the base point in
`box(ξ)` and every direction in `box(υ)`. -/
def ccubeLJointBad {J L : ℕ} (ξ υ : Fin (dimP β) → ℝ) (r₀ δ : ℝ) (m : ℕ) (e : Fin L → ℕ) :
    Set ((Fin J → CTorV β) × CTorV β) :=
  {p | ((Finset.univ.filter fun j : Fin L =>
    (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
    ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀).card : ℝ) < δ * L}

theorem ccubeL_iterate_measurable (m : ℕ) : Measurable ((ctorA β)^[m]) := by
  unfold ctorA; exact ((ctorEndo_continuous _).iterate m).measurable

theorem ccubeL_jointBad_measurable {J L : ℕ} (ξ υ : Fin (dimP β) → ℝ) (r₀ δ : ℝ) (m : ℕ)
    (e : Fin L → ℕ) : MeasurableSet (ccubeLJointBad β (J := J) ξ υ r₀ δ m e) := by
  classical
  have hBξ : MeasurableSet (ctorProj '' ctorBox ξ r₀ : Set (CTorV β)) :=
    (ctorTor_box_isOpen ξ r₀).measurableSet
  have hBυ : MeasurableSet (ctorProj '' ctorBox υ r₀ : Set (CTorV β)) :=
    (ctorTor_box_isOpen υ r₀).measurableSet
  have hS : ∀ j : Fin L, MeasurableSet {p : (Fin J → CTorV β) × CTorV β |
      (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
      ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀} := by
    intro j
    refine MeasurableSet.inter ((ccubeL_iterate_measurable _).comp measurable_snd hBξ) ?_
    have hset : {p : (Fin J → CTorV β) × CTorV β |
        ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀} =
        ⋂ i, {p : (Fin J → CTorV β) × CTorV β |
          (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀} := by
      ext p; simp
    show MeasurableSet {p : (Fin J → CTorV β) × CTorV β |
        ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀}
    rw [hset]
    exact MeasurableSet.iInter fun i =>
      ((ccubeL_iterate_measurable _).comp ((measurable_pi_apply i).comp measurable_fst)) hBυ
  have hf : Measurable fun p : (Fin J → CTorV β) × CTorV β =>
      ((Finset.univ.filter fun j : Fin L =>
        (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
        ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀).card : ℝ) := by
    have : (fun p : (Fin J → CTorV β) × CTorV β =>
        ((Finset.univ.filter fun j : Fin L =>
          (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
          ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀).card : ℝ)) =
        fun p => ∑ j : Fin L, ({p : (Fin J → CTorV β) × CTorV β |
          (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
          ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀}).indicator
            (fun _ => (1 : ℝ)) p := by
      funext p
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
          ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀
      · rw [ite_eq_left_iff.2 (fun h' => absurd hj h'), Set.indicator_of_mem (show p ∈ {p : (Fin J → CTorV β) × CTorV β |
          (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
          ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀} from hj)]
        simp
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' hj), Set.indicator_of_notMem (show p ∉ {p : (Fin J → CTorV β) × CTorV β |
          (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
          ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀} from hj)]
        simp
    rw [this]
    exact Finset.measurable_sum _ fun j _ => (measurable_const.indicator (hS j))
  exact measurableSet_lt hf measurable_const

/-- Paper: c:cube (the bound at fixed offsets and directions). -/
theorem ccubeL_inner (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {W N J r : ℕ}
    {L : CCubeLLoc J} {b : Fin N → ℕ} (hD : CCubeKValid β W (ccubeLData β L N b))
    (hr : 0 < r) (hJ : 1 ≤ J) (θ : Fin r → ℝ) (mph : ℝ)
    (hm : ∀ v, ccubeKPh (θ ⟨0, hr⟩) (ccubeLData β L N b) v = θ ⟨0, hr⟩ * mph)
    {ξ υ : Fin (dimP β) → ℝ} {r₀ σ : ℝ} {h n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)}
    {O : Set (CTorV β)} (hext : L.ext = E₀.image (ccubeLSh h))
    (hO : ∀ p ∈ O, ∃ e ∈ E₀, ∀ p' : CTorV β, (∀ i, dist (p' i) (p i) < σ) →
      ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w)
    (hE₀ : ∀ e ∈ E₀, e.1 + e.2.1.length ≤ n₀) (hn₀ : ∀ v, b v + h + n₀ ≤ 2 * W)
    (href : ∀ i : Fin (J + 1), ∀ (q : CTorV β) (m n : ℕ) (yy : Fin (dimP β) → ℝ),
      (∀ k, |yy k - (ξ k + ((i : ℕ) • υ) k)| < (J + 1) * r₀) →
      (ctorA β)^[m] q = ctorProj yy → m + L.len ≤ n →
      ∀ w ∈ ccubeWords n q, CCubeHas (m + (L.ref i).1) (L.ref i).2.1 w)
    (hlen : ∀ v, b v + L.len ≤ 2 * W)
    (hmargin : ∀ e : Fin (dimP β) → ℝ, (∀ k, |e k| < (J + 1) * r₀) → ∀ n : ℕ, n ≤ J →
      ∀ k, |(Amul^[h] (e + n • υ)) k| < σ)
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) (hc0 : ∀ j : Fin r, j.val = 0 → c j = 0)
    (E : Set (CTorV β)) (hE : MeasurableSet E)
    (hreg : ∀ x ∉ E, CCubeKReg β J₀ a ε c₀ W (ccubeLData β L N b) c y x)
    {Lt : ℕ} (f : Fin Lt → Fin N) (hf : Function.Injective f)
    (hS : ∀ j, ∀ j' : Fin r, j'.val ≠ 0 →
      (ctorA β)^[b (f j) + h] (c j') + ctorProj (Amul^[h] ξ) ∈ O)
    (m₀ : ℕ) (e : Fin Lt → ℕ) (hme : ∀ j, m₀ + e j = b (f j)) {δ : ℝ} (N₀ : ℕ)
    (hN₀ : (N₀ : ℝ) ≤ δ * Lt) :
    ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ≤
      Real.exp (-2 * N₀ * distZ (θ ⟨0, hr⟩ * mph) ^ 2) + (volume E).toReal +
        (volume (Prod.mk y ⁻¹' ccubeLJointBad β ξ υ r₀ δ m₀ e)).toReal := by
  classical
  refine (ccubeK_inner_bound hP hmark hD hr hJ θ mph hm c y E hE hreg N₀).trans ?_
  gcongr
  · exact measure_ne_top _ _
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_preimage, ccubeLJointBad, Set.mem_ofPred_eq]
    by_contra hge
    push Not at hge
    have hcnt : N₀ ≤ ccubeKCount W (ccubeLData β L N b) c y x := by
      have h1 : (N₀ : ℝ) ≤ ((Finset.univ.filter fun j : Fin Lt =>
          (ctorA β)^[m₀ + e j] x ∈ ctorProj '' ctorBox ξ r₀ ∧
          ∀ i, (ctorA β)^[m₀ + e j] (y i) ∈ ctorProj '' ctorBox υ r₀).card : ℝ) :=
        hN₀.trans hge
      have h2 : N₀ ≤ (Finset.univ.filter fun j : Fin Lt =>
          (ctorA β)^[m₀ + e j] x ∈ ctorProj '' ctorBox ξ r₀ ∧
          ∀ i, (ctorA β)^[m₀ + e j] (y i) ∈ ctorProj '' ctorBox υ r₀).card := by
        exact_mod_cast h1
      refine h2.trans ?_
      unfold ccubeKCount
      refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun i _ j _ hij => hf hij)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨⟨X, hX, hXe⟩, hyj⟩ := hj
      choose Y hY hYe using hyj
      rw [hme j] at hXe hYe
      refine ccubeL_fw hP (f j) hext hO hE₀ (hn₀ _) href (hlen _) hmargin c y x hc0
        (X - ξ) (fun k => by simpa using hX k) ?_ (fun i => Y i - υ)
        (fun i k => by simpa using hY i k) (fun i => ?_) (hS j)
      · rw [← hXe]; congr 1; abel
      · rw [← hYe i]; congr 1; abel
    omega

end GelfondSarnak.PisotNumeration
