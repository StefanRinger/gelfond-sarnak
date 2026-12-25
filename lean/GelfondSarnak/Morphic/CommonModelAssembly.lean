import GelfondSarnak.Morphic.CommonModel

/-!
# The common model with projected flatness, assembled

Paper, proof of Theorem `d:weight-spectrum`, subsection "A common model and removal of a moving
twist". The construction of the model at height one (`CommonModel.lean`) is combined with two
statements:

* `TwistChoice`: the choice of the twists `t_j` with `t_j/N_j → τ` along a subsequence such that
  `a_j = u_j n^{-it_j}` satisfies equation (d:unique-twist) (the dichotomy of the paper together
  with MRT Lemma C.1);
* `ProjectedFlatnessModel`: Proposition d:projected-flatness in the model at height one, i.e.
  `E[1_{x ≤ c} conj(A°) S^h A°] = 0` for `h ≥ 1`, `c > 0`.

The case of identically vanishing weights ("discard a subsequence of identically zero functions
if necessary, so `u_j(1) = 1`") is handled by a trivial model. This proves
`OneBoundedCommonModel` from `TwistChoice` and `ProjectedFlatnessModel`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

/-! ### Pretentious distances and equation (d:unique-twist) -/

/-- The squared pretentious distance `𝔻_X(f, n^{it})² = ∑_{p ≤ X} (1 − Re(f(p) p^{−it}))/p`. -/
def pretDistSq (X : ℝ) (f : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime,
    (1 - (f p * Complex.exp (((-(t * Real.log p)) : ℝ) * Complex.I)).re) / p

/-- One-bounded multiplicative functions agreeing at all but finitely many primes with a
Dirichlet character (the multipliers `b` of equation (d:unique-twist)). -/
def IsCharLike (b : ℕ → ℂ) : Prop :=
  (∀ n, ‖b n‖ ≤ 1) ∧ CoprimeMultiplicative b ∧
    ∃ q : ℕ, 1 ≤ q ∧ ∃ (χ : DirichletCharacter ℂ q) (S : Finset ℕ),
      ∀ p, p.Prime → p ∉ S → b p = χ (p : ZMod q)

/-- Paper, equation (d:unique-twist): for every fixed `c, C₂ > 0` and every fixed `b` as above,
`inf_{1 ≤ |t| ≤ C₂N_j} 𝔻_{cN_j}(a_j b, n^{it}) → ∞` (stated for the squared distance, which is
equivalent since distances are nonnegative). -/
def UniqueTwist (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ C₂ : ℝ, 0 < C₂ → ∀ b : ℕ → ℂ, IsCharLike b → ∀ B : ℝ, ∀ᶠ j in atTop,
    ∀ t : ℝ, 1 ≤ |t| → |t| ≤ C₂ * N j → B ≤ pretDistSq (c * N j) (fun n => a j n * b n) t

theorem UniqueTwist.comp {N : ℕ → ℕ} {a : ℕ → ℕ → ℂ} (h : UniqueTwist N a) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : UniqueTwist (fun j => N (ψ j)) (fun j => a (ψ j)) :=
  fun c hc C₂ hC₂ b hb B => hψ.tendsto_atTop.eventually (h c hc C₂ hC₂ b hb B)

/-! ### The statements -/

/-- Statement, proved (`twistChoice_holds` in `TwistChoiceProof.lean`, from MRT Lemma C.1 for
`f = 1`, `MorphicInputs.mrtLemmaC1Unit_holds`). Paper, proof of d:weight-spectrum, "A common
model and removal of a moving twist", first two paragraphs: "After a subsequence, either there are
a fixed character `χ`, a fixed `C₁`, and `|t_j| ≤ C₁N_j` for which `𝔻_{N_j}(u_j, χn^{it_j})` stays
bounded, or the corresponding infimum tends to infinity for every fixed `χ, C₁`; in the latter case
set `t_j = 0`. Arrange `t_j/N_j → τ`, and put `a_j(n) = u_j(n)n^{-it_j}`." together with the
derivation of equation (d:unique-twist) from MRT Lemma C.1. -/
def TwistChoice : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ), Tendsto N atTop atTop → (∀ j, 1 ≤ N j) →
    (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) → (∀ j, u j 1 = 1) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (t : ℕ → ℝ) (τ : ℝ),
      Tendsto (fun j => t j / N (φ j)) atTop (𝓝 τ) ∧
      UniqueTwist (fun j => N (φ j)) (fun j => aArr (u (φ j)) (t j))

/-- Statement, proved (`projectedFlatnessModel_of` in `ModelHeights.lean`) from the paper's form
`ProjectedFlatnessAtHeight`. Paper: d:projected-flatness ("For every `c > 0` and every fixed
`h ≥ 1`,
`E_c(conj(A°) S^h A°) = 0`"), in the form used in "Restoring the twist": in the common model at
height one (`IsModelLimit`, data `u_j` one-bounded multiplicative with `u_j(1) = 1`, twists `t_j`
with `t_j/N_j → τ` and equation (d:unique-twist)), the integrals of `conj(A°) S^h A°` over every
initial height interval `x ≤ c` vanish, where `A° = A − 𝓡A` and `𝓡` is the projection onto the
rational eigenspaces of the model (`η_{c'}` is the normalized restriction of `η_c`, and `𝓡_c`
commutes with height restriction). The proof of the paper uses d:short-projected, d:short-arcs and
(d:projected-multiplicativity). -/
def ProjectedFlatnessModel : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ N j) → (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    (∀ j, u j 1 = 1) → Tendsto (fun j => t j / N j) atTop (𝓝 τ) →
    UniqueTwist N (fun j => aArr (u j) (t j)) →
    ∀ ξ : Measure ModelPt, IsModelLimit N u t ξ →
      ∀ h : IsTwistModel ξ modelShift modelX modelA modelZ τ, h.ProjectedFlat

/-! ### The trivial model -/

/-- The trivial twist model on `(0, 1]` with `A = 0`, `Z = 1`, `τ = 0`. -/
theorem trivialTwistModel :
    IsTwistModel ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) id id (fun _ => (0 : ℂ))
      (fun _ => (1 : ℂ)) 0 where
  prob := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  mp := MeasurePreserving.id _
  meas_x := measurable_id
  x_inv := fun _ => rfl
  x_pos := (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hω => hω.1)
  x_ac := by
    rw [Measure.map_id]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  meas_A := measurable_const
  norm_A := fun _ => by simp
  meas_Z := measurable_const
  norm_Z := fun _ => norm_one
  twist := Eventually.of_forall fun _ => by simp

theorem trivialTwistModel_flat : trivialTwistModel.ProjectedFlat := by
  intro k _ c _
  have h0 : trivialTwistModel.projCoord = 0 := by
    rw [IsTwistModel.projCoord]
    have : trivialTwistModel.memLp_A.toLp (fun _ => (0 : ℂ)) = 0 :=
      MemLp.toLp_zero trivialTwistModel.memLp_A
    rw [this, map_zero, sub_zero]
  rw [h0]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero (E := ℂ) (p := 2)
    (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)))] with ω hω
  rw [Function.iterate_id, id, hω]
  simp

/-! ### Assembly -/

theorem IsWeightLimit.ae_mem_weightBall_one {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {η : Measure Seq2}
    (hη : IsWeightLimit (fun _ => 1) N u η) (hN : Tendsto N atTop atTop)
    (hb : ∀ j n, ‖u j n‖ ≤ 1) : ∀ᵐ y ∂η, y ∈ weightBall 1 := by
  haveI := hη.1
  have hne : ∀ᶠ j in atTop, (Finset.Icc ((fun _ => 1) j) (N j)).Nonempty := by
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
    exact Finset.nonempty_Icc.mpr hj
  have h1 := hη.measure_closed_eq_one hne (isClosed_weightBall 1) fun j n =>
    weightPoint_mem_weightBall zero_le_one (hb j) n
  rw [ae_iff]
  have := prob_compl_eq_one_sub (μ := η) (isClosed_weightBall 1).measurableSet
  rw [h1, tsub_self] at this
  exact this

/-- Weight limits of a frequently vanishing sequence have vanishing autocorrelations. -/
theorem IsWeightLimit.corr_eq_zero_of_frequently {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ}
    {η : Measure Seq2} (hη : IsWeightLimit (fun _ => 1) N u η) (hN : Tendsto N atTop atTop)
    (hb : ∀ j n, ‖u j n‖ ≤ 1) (hu : ∀ j, CoprimeMultiplicative (u j))
    (hzero : ∃ᶠ j in atTop, u j 1 = 0) (n : ℕ) : ∫ y, conj (y 0) * y n ∂η = 0 := by
  obtain ⟨φ, hφ, hφ0⟩ := Filter.extraction_of_frequently_atTop hzero
  have hball := hη.ae_mem_weightBall_one hN hb
  have hweight : ∫ y, conj (y 0) * y n ∂η = ∫ y, corrTest 1 zero_le_one n y ∂η :=
    integral_congr_ae (hball.mono fun y hy => (corrTest_apply_of_mem zero_le_one n hy).symm)
  rw [hweight]
  refine tendsto_nhds_unique ((hη.2 (corrTest 1 zero_le_one n)).comp hφ.tendsto_atTop) ?_
  refine tendsto_const_nhds.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_eq_zero fun m hm => ?_, mul_zero]
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [corrTest_apply_of_mem zero_le_one n (weightPoint_mem_weightBall zero_le_one (hb _) m)]
  have h0 : weightPoint (u (φ j)) m 0 = 0 := by
    rw [show weightPoint (u (φ j)) m 0 = coord0 (weightPoint (u (φ j)) m) from rfl,
      coord0_weightPoint (u (φ j)) hm1]
    exact (hu (φ j)).eq_zero_of_one (hφ0 j) (by omega)
  rw [h0, map_zero, zero_mul]

/-- Paper: the common model with projected flatness for one-bounded weights, from the choice of
twists and Proposition d:projected-flatness. This proves `OneBoundedCommonModel` from `TwistChoice`
and `ProjectedFlatnessModel`. -/
theorem oneBoundedCommonModel_of (hT : TwistChoice) (hF : ProjectedFlatnessModel) :
    OneBoundedCommonModel := by
  intro N u hN hb hu η hη _
  by_cases hzero : ∃ᶠ j in atTop, u j 1 = 0
  · refine ⟨ℝ, inferInstance, (volume : Measure ℝ).restrict (Set.Ioc 0 1), id, id,
      fun _ => (0 : ℂ), fun _ => (1 : ℂ), 0, trivialTwistModel, trivialTwistModel_flat,
      fun n => ?_⟩
    rw [hη.corr_eq_zero_of_frequently hN hb hu hzero n]
    simp
  · have h1 : ∀ᶠ j in atTop, u j 1 = 1 := by
      rw [Filter.not_frequently] at hzero
      filter_upwards [hzero] with j hj
      exact (hu j).map_one_eq.resolve_left hj
    obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
      (h1.and (hN.eventually (eventually_ge_atTop 1)))
    have hsh : StrictMono fun j => j + j₀ := fun a b hab => Nat.add_lt_add_right hab j₀
    have hN' : Tendsto (fun j => N (j + j₀)) atTop atTop := hN.comp hsh.tendsto_atTop
    obtain ⟨φ, hφ, t, τ, ht, hU⟩ := hT (fun j => N (j + j₀)) (fun j => u (j + j₀)) hN'
      (fun j => (hj₀ (j + j₀) (by omega)).2) (fun j => hb _) (fun j => hu _)
      (fun j => (hj₀ (j + j₀) (by omega)).1)
    obtain ⟨ψ, hψ, ξ, hξ⟩ := exists_modelLimit (fun j => N (φ j + j₀))
      (fun j => u (φ j + j₀)) t (fun j => (hj₀ (φ j + j₀) (by omega)).2) (fun j n => hb _ _)
    have hN'' : Tendsto (fun j => N (φ (ψ j) + j₀)) atTop atTop :=
      hN'.comp (hφ.comp hψ).tendsto_atTop
    have hN1'' : ∀ j, 1 ≤ N (φ (ψ j) + j₀) := fun j => (hj₀ _ (by omega)).2
    have hb'' : ∀ j n, ‖u (φ (ψ j) + j₀) n‖ ≤ 1 := fun j n => hb _ _
    have ht'' : Tendsto (fun j => t (ψ j) / N (φ (ψ j) + j₀)) atTop (𝓝 τ) :=
      ht.comp hψ.tendsto_atTop
    have hTM : IsTwistModel ξ modelShift modelX modelA modelZ τ :=
      IsModelLimit.isTwistModel hξ hN'' hN1'' hb'' ht''
    have hflat := hF (fun j => N (φ (ψ j) + j₀)) (fun j => u (φ (ψ j) + j₀)) (fun j => t (ψ j))
      τ hN'' hN1'' hb'' (fun j => hu _) (fun j => (hj₀ _ (by omega)).1) ht'' (hU.comp hψ) ξ hξ
      hTM
    have hη'' : IsWeightLimit (fun _ => 1) (fun j => N (φ (ψ j) + j₀))
        (fun j => u (φ (ψ j) + j₀)) η :=
      hη.comp_subseq (hsh.comp (hφ.comp hψ))
    exact ⟨ModelPt, inferInstance, ξ, modelShift, modelX, modelA, modelZ, τ, hTM, hflat,
      fun n => IsModelLimit.integral_corr hξ hη'' hN1'' hb'' n⟩

end
end GelfondSarnak.Morphic
