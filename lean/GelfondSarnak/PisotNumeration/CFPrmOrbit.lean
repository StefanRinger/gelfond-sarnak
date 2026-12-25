import GelfondSarnak.PisotNumeration.CFPrmStatement
import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Analysis.Normed.Group.Basic

/-!
# The orbit closure, density over shifts and continuous extension

Paper, end of the proof of Theorem `c:finite-state-primes`: "Finite prime averages are
continuous in the orbit point. The power bound makes them uniformly Cauchy on all shifts
`T^b a`; their supremum distances are unchanged on the closure, giving a continuous uniform
limit there. Uniform cylinder approximation extends the qualitative claim since normalized
positive prime mass is bounded." (The same density argument as in the closing paragraph of
`c:residue-orbits`; the definitions agree with `cfOrbShift`, `cfOrbClosure`.)

For a sequence `a : ℕ → ℂ` with finitely many values:

* `cfprm_prefix`: every prefix of a point of `X_a` occurs in `a`;
* `cfprm_continuousOn_of_det`: a function on `ℕ → ℂ` determined by a finite prefix is continuous
  on `X_a` (the coordinates are locally constant there);
* `cfprm_extend`: if prefix-determined functions `G_n` satisfy `|G_n(T^b a) − C(b)| ≤ ε_n` with
  `ε_n → 0`, they converge uniformly on `X_a` to a function `Ψ` continuous on `X_a` with
  `Ψ(T^b a) = C(b)`, and `|G_n(x) − Ψ(x)| ≤ ε_n` on `X_a`; bounds `|H(T^b a) − κC(b)| ≤ B` for
  prefix-determined `H` pass to `|H(x) − κΨ(x)| ≤ B` on `X_a`;
* `cfprm_isCompact`, `cfprm_cyl_approx`: `X_a` is compact and every `F` continuous on `X_a` is a
  uniform limit there of cylinder readouts.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology

variable {a : ℕ → ℂ}

theorem cfprm_shift_shift (m b : ℕ) (x : ℕ → ℂ) :
    cfprmShift m (cfprmShift b x) = cfprmShift (b + m) x := by
  funext i; simp only [cfprmShift, Nat.add_assoc]

theorem cfprm_continuous_shift (m : ℕ) : Continuous (cfprmShift m) :=
  continuous_pi fun i => continuous_apply (m + i)

/-- The orbit closure is shift invariant. -/
theorem cfprm_shift_mem {x : ℕ → ℂ} (hx : x ∈ cfprmClosure a) (m : ℕ) :
    cfprmShift m x ∈ cfprmClosure a := by
  have h := image_closure_subset_closure_image (cfprm_continuous_shift m) ⟨x, hx, rfl⟩
  refine closure_mono ?_ h
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact ⟨b + m, (cfprm_shift_shift m b a).symm⟩

theorem cfprm_self_mem (b : ℕ) : cfprmShift b a ∈ cfprmClosure a := subset_closure ⟨b, rfl⟩

/-- Every prefix of a point of the orbit closure of a finitely-valued sequence occurs in it. -/
theorem cfprm_prefix (ha : (Set.range a).Finite) {x : ℕ → ℂ} (hx : x ∈ cfprmClosure a)
    (N : ℕ) : ∃ b : ℕ, ∀ i < N, x i = a (b + i) := by
  let f : (ℕ → ℂ) → (Fin N → ℂ) := fun y i => y i
  have hf : Continuous f := continuous_pi fun i => continuous_apply (i : ℕ)
  have himg : f '' Set.range (fun b : ℕ => cfprmShift b a) ⊆
      Set.pi Set.univ fun _ => Set.range a := by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩ i _
    exact ⟨b + i, rfl⟩
  have hfin : (f '' Set.range (fun b : ℕ => cfprmShift b a)).Finite :=
    (Set.Finite.pi (t := fun _ : Fin N => Set.range a) fun _ => ha).subset himg
  have hx' : f x ∈ f '' Set.range (fun b : ℕ => cfprmShift b a) := by
    have := image_closure_subset_closure_image hf ⟨x, hx, rfl⟩
    rwa [hfin.isClosed.closure_eq] at this
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hx'
  refine ⟨b, fun i hi => ?_⟩
  have := congrFun hb ⟨i, hi⟩
  simpa [f, cfprmShift] using this.symm

theorem cfprm_mem_range (ha : (Set.range a).Finite) {x : ℕ → ℂ} (hx : x ∈ cfprmClosure a)
    (i : ℕ) : x i ∈ Set.range a := by
  obtain ⟨b, hb⟩ := cfprm_prefix ha hx (i + 1)
  exact ⟨b + i, (hb i (by omega)).symm⟩

/-- A function determined by the coordinates below `m`. -/
def CFPrmDet (G : (ℕ → ℂ) → ℂ) (m : ℕ) : Prop := ∀ x y : ℕ → ℂ, (∀ i < m, x i = y i) → G x = G y

/-- A prefix-determined function takes at a point of `X_a` its value at some shift `T^b a`. -/
theorem cfprm_det_shift (ha : (Set.range a).Finite) {G : (ℕ → ℂ) → ℂ} {m : ℕ}
    (hG : CFPrmDet G m) {x : ℕ → ℂ} (hx : x ∈ cfprmClosure a) :
    ∃ b : ℕ, G x = G (cfprmShift b a) := by
  obtain ⟨b, hb⟩ := cfprm_prefix ha hx m
  exact ⟨b, hG _ _ fun i hi => hb i hi⟩

/-- Two prefix-determined functions take their values at a common shift. -/
theorem cfprm_det_shift₂ (ha : (Set.range a).Finite) {G G' : (ℕ → ℂ) → ℂ} {m m' : ℕ}
    (hG : CFPrmDet G m) (hG' : CFPrmDet G' m') {x : ℕ → ℂ} (hx : x ∈ cfprmClosure a) :
    ∃ b : ℕ, G x = G (cfprmShift b a) ∧ G' x = G' (cfprmShift b a) := by
  obtain ⟨b, hb⟩ := cfprm_prefix ha hx (m + m')
  exact ⟨b, hG _ _ fun i hi => hb i (by omega), hG' _ _ fun i hi => hb i (by omega)⟩

/-- A prefix-determined function is continuous on the orbit closure of a finitely-valued
sequence: the coordinates are locally constant there. -/
theorem cfprm_continuousOn_of_det (ha : (Set.range a).Finite) {G : (ℕ → ℂ) → ℂ} {m : ℕ}
    (hG : CFPrmDet G m) : ContinuousOn G (cfprmClosure a) := by
  intro x hx
  set V : Set (ℕ → ℂ) := ⋂ i ∈ Finset.range m, (fun y : ℕ → ℂ => y i) ⁻¹' (Set.range a \ {x i})ᶜ
  have hV : IsOpen V := by
    refine isOpen_biInter_finset fun i _ => ?_
    refine IsOpen.preimage (continuous_apply i) ?_
    exact ((ha.subset Set.sdiff_subset).isClosed).isOpen_compl
  have hxV : x ∈ V := by
    simp [V]
  have hev : G =ᶠ[𝓝[cfprmClosure a] x] fun _ => G x := by
    have : cfprmClosure a ∩ V ∈ 𝓝[cfprmClosure a] x :=
      inter_mem_nhdsWithin _ (hV.mem_nhds hxV)
    filter_upwards [this] with y hy
    refine hG _ _ fun i hi => ?_
    have hyV := hy.2
    simp only [V, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, not_and, not_not] at hyV
    exact hyV i (Finset.mem_range.2 hi) (cfprm_mem_range ha hy.1 i)
  exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

/-- Paper, proof of c:finite-state-primes: the continuous extension to the orbit closure.
Prefix-determined functions `G_n` with `|G_n(T^b a) − C(b)| ≤ ε_n → 0` converge uniformly on
`X_a`, with the same bounds, to a function `Ψ` continuous on `X_a` with `Ψ(T^b a) = C(b)`. -/
theorem cfprm_extend (ha : (Set.range a).Finite) (G : ℕ → (ℕ → ℂ) → ℂ) (m : ℕ → ℕ)
    (hG : ∀ n, CFPrmDet (G n) (m n)) (C : ℕ → ℂ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ n b, ‖G n (cfprmShift b a) - C b‖ ≤ ε n) :
    ∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure a) ∧
      (∀ b, Ψ (cfprmShift b a) = C b) ∧
      (∀ n, ∀ x ∈ cfprmClosure a, ‖G n x - Ψ x‖ ≤ ε n) ∧
      ∀ (H : (ℕ → ℂ) → ℂ) (mH : ℕ), CFPrmDet H mH → ∀ (κ : ℂ) (B : ℝ),
        (∀ b, ‖H (cfprmShift b a) - κ * C b‖ ≤ B) →
        ∀ x ∈ cfprmClosure a, ‖H x - κ * Ψ x‖ ≤ B := by
  -- pairwise bounds on the closure
  have hpair : ∀ x ∈ cfprmClosure a, ∀ n n', ‖G n x - G n' x‖ ≤ ε n + ε n' := by
    intro x hx n n'
    obtain ⟨b, h1, h2⟩ := cfprm_det_shift₂ ha (hG n) (hG n') hx
    rw [h1, h2]
    calc ‖G n (cfprmShift b a) - G n' (cfprmShift b a)‖
        = ‖(G n (cfprmShift b a) - C b) - (G n' (cfprmShift b a) - C b)‖ := by ring_nf
      _ ≤ ‖G n (cfprmShift b a) - C b‖ + ‖G n' (cfprmShift b a) - C b‖ := norm_sub_le _ _
      _ ≤ ε n + ε n' := add_le_add (hb n b) (hb n' b)
  have hcauchy : ∀ x ∈ cfprmClosure a, CauchySeq fun n => G n x := by
    intro x hx
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    have hev := hε.eventually (gt_mem_nhds (half_pos hδ))
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have := hpair x hx n N
    have h1 := hN n hn
    have h2 := hN N le_rfl
    linarith
  set Ψ : (ℕ → ℂ) → ℂ := fun x => limUnder atTop fun n => G n x with hΨ
  have hlim : ∀ x ∈ cfprmClosure a, Tendsto (fun n => G n x) atTop (𝓝 (Ψ x)) := fun x hx =>
    (hcauchy x hx).tendsto_limUnder
  have hbound : ∀ n, ∀ x ∈ cfprmClosure a, ‖G n x - Ψ x‖ ≤ ε n := by
    intro n x hx
    have ht : Tendsto (fun n' => ‖G n x - G n' x‖) atTop (𝓝 ‖G n x - Ψ x‖) :=
      ((hlim x hx).const_sub (G n x)).norm
    have ht2 : Tendsto (fun n' => ε n + ε n') atTop (𝓝 (ε n + 0)) := hε.const_add _
    rw [add_zero] at ht2
    exact le_of_tendsto_of_tendsto ht ht2 (Eventually.of_forall fun n' => hpair x hx n n')
  have hshift : ∀ b, Ψ (cfprmShift b a) = C b := by
    intro b
    have h1 := hlim _ (cfprm_self_mem b)
    have h2 : Tendsto (fun n => G n (cfprmShift b a)) atTop (𝓝 (C b)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hb n b) hε
    exact tendsto_nhds_unique h1 h2
  have hunif : TendstoUniformlyOn G Ψ atTop (cfprmClosure a) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [hε.eventually (gt_mem_nhds hδ)] with n hn x hx
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hbound n x hx) hn
  have hcont : ContinuousOn Ψ (cfprmClosure a) :=
    hunif.continuousOn (Frequently.of_forall fun n => cfprm_continuousOn_of_det ha (hG n))
  refine ⟨Ψ, hcont, hshift, hbound, ?_⟩
  intro H mH hH κ B hHb x hx
  -- for every `n`: `|H x − κΨ x| ≤ B + |κ|(ε_n + ε_n)`
  have hn : ∀ n, ‖H x - κ * Ψ x‖ ≤ B + ‖κ‖ * (ε n + ε n) := by
    intro n
    obtain ⟨b, h1, h2⟩ := cfprm_det_shift₂ ha hH (hG n) hx
    have hΨb : ‖C b - Ψ x‖ ≤ ε n + ε n := by
      calc ‖C b - Ψ x‖ = ‖(G n x - Ψ x) - (G n (cfprmShift b a) - C b)‖ := by rw [h2]; ring_nf
        _ ≤ ‖G n x - Ψ x‖ + ‖G n (cfprmShift b a) - C b‖ := norm_sub_le _ _
        _ ≤ ε n + ε n := add_le_add (hbound n x hx) (hb n b)
    calc ‖H x - κ * Ψ x‖ = ‖(H (cfprmShift b a) - κ * C b) + κ * (C b - Ψ x)‖ := by
          rw [h1]; ring_nf
      _ ≤ ‖H (cfprmShift b a) - κ * C b‖ + ‖κ * (C b - Ψ x)‖ := norm_add_le _ _
      _ ≤ B + ‖κ‖ * (ε n + ε n) := by
          rw [norm_mul]; exact add_le_add (hHb b) (mul_le_mul_of_nonneg_left hΨb (norm_nonneg _))
  have ht : Tendsto (fun n => B + ‖κ‖ * (ε n + ε n)) atTop (𝓝 (B + ‖κ‖ * (0 + 0))) :=
    ((hε.add hε).const_mul _).const_add _
  simp only [add_zero, mul_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall hn)

/-! ### Compactness and cylinder approximation -/

theorem cfprm_isCompact (ha : (Set.range a).Finite) : IsCompact (cfprmClosure a) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.range a) :=
    isCompact_univ_pi fun _ => ha.isCompact
  exact hK.of_isClosed_subset isClosed_closure fun x hx i _ => cfprm_mem_range ha hx i

/-- Uniform cylinder approximation on the orbit closure: a function continuous on `X_a` is a
uniform limit there of cylinder readouts bounded by any bound of the function on `X_a`. -/
theorem cfprm_cyl_approx (ha : (Set.range a).Finite) {F : (ℕ → ℂ) → ℂ}
    (hF : ContinuousOn F (cfprmClosure a)) {B : ℝ} (hB : ∀ x ∈ cfprmClosure a, ‖F x‖ ≤ B)
    (hB0 : 0 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∃ (H : ℕ) (Φ : (Fin H → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ B) ∧
      ∀ x ∈ cfprmClosure a, ‖F x - cfprmObs Φ x‖ ≤ η := by
  classical
  set K := cfprmClosure a with hKdef
  let Φ : (H : ℕ) → (Fin H → ℂ) → ℂ := fun H u =>
    if h : ∃ y ∈ K, (fun j : Fin H => y j) = u then F h.choose else 0
  have hΦb : ∀ H u, ‖Φ H u‖ ≤ B := by
    intro H u
    simp only [Φ]
    split_ifs with h
    · exact hB _ h.choose_spec.1
    · simpa using hB0
  by_contra hcon
  push Not at hcon
  have hbad : ∀ H, ∃ x ∈ K, η < ‖F x - cfprmObs (Φ H) x‖ := fun H => hcon H (Φ H) (hΦb H)
  choose xs hxsK hxs using hbad
  have hex : ∀ H, ∃ y ∈ K, (fun j : Fin H => y j) = (fun j : Fin H => xs H j) :=
    fun H => ⟨xs H, hxsK H, rfl⟩
  set ys : ℕ → ℕ → ℂ := fun H => (hex H).choose with hysdef
  have hysK : ∀ H, ys H ∈ K := fun H => (hex H).choose_spec.1
  have hys : ∀ H, cfprmObs (Φ H) (xs H) = F (ys H) := fun H => by
    simp only [cfprmObs, Φ, hex H, ↓reduceDIte]
    rfl
  have hagree : ∀ H, ∀ j < H, ys H j = xs H j := fun H j hj =>
    congrFun (hex H).choose_spec.2 ⟨j, hj⟩
  have hcK := cfprm_isCompact ha
  obtain ⟨x, hxK, φ, hφ, hx⟩ := hcK.tendsto_subseq hxsK
  obtain ⟨y, hyK, ψ, hψ, hy⟩ := hcK.tendsto_subseq (x := ys ∘ φ) fun n => hysK _
  have hxψ : Tendsto (fun k => xs (φ (ψ k))) atTop (𝓝 x) := hx.comp hψ.tendsto_atTop
  have hxy : x = y := by
    funext j
    have h1 : Tendsto (fun k => xs (φ (ψ k)) j) atTop (𝓝 (x j)) :=
      ((continuous_apply j).tendsto x).comp hxψ
    have h2 : Tendsto (fun k => ys (φ (ψ k)) j) atTop (𝓝 (y j)) :=
      ((continuous_apply j).tendsto y).comp hy
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [eventually_gt_atTop j] with k hk
    exact (hagree _ j (lt_of_lt_of_le hk ((hφ.comp hψ).id_le k))).symm
  have hFx : Tendsto (fun k => F (xs (φ (ψ k)))) atTop (𝓝 (F x)) :=
    (hF x hxK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxψ, Eventually.of_forall fun k => hxsK _⟩)
  have hFy : Tendsto (fun k => F (ys (φ (ψ k)))) atTop (𝓝 (F y)) :=
    (hF y hyK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hy, Eventually.of_forall fun k => hysK _⟩)
  have hF1 := hFx.sub hFy
  rw [hxy, sub_self] at hF1
  have hev := hF1.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < η by simpa using hη))
  obtain ⟨k, hk⟩ := hev.exists
  have h := hxs (φ (ψ k))
  rw [hys] at h
  exact absurd hk (not_lt.mpr h.le)

/-- A continuous function on the compact orbit closure is bounded there. -/
theorem cfprm_bounded (ha : (Set.range a).Finite) {F : (ℕ → ℂ) → ℂ}
    (hF : ContinuousOn F (cfprmClosure a)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cfprmClosure a, ‖F x‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((cfprm_isCompact ha).image_of_continuousOn hF).isBounded.exists_norm_le
  refine ⟨max B 0, le_max_right _ _, fun x hx => le_trans (hB _ ⟨x, hx, rfl⟩) (le_max_left _ _)⟩

/-- The sequence of case 1 takes finitely many values. -/
theorem cfprm_creadSeq_finite {β : ℝ} (c : ℝ) {S : Type} [Finite S]
    (A : Automata.Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir) (z : Option ℂ) :
    (Set.range (creadSeq β c A o dir z)).Finite := by
  refine ((Set.finite_range o).union (Set.finite_singleton (z.getD (o A.initial)))).subset ?_
  rintro _ ⟨v, rfl⟩
  unfold creadSeq creadOutput
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl ⟨_, rfl⟩

end GelfondSarnak.PisotNumeration
