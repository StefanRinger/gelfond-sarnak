import GelfondSarnak.MorphicSystems.BlockUniform

/-!
# The two-sided language subshift and its one-sided tails

Paper, appendices/integer-automata (after `b:z1-scalar`): "In a two-sided subshift whose finite
words occur in the original sequence, a cylinder on `[-H,H]` is evaluated on the one-sided tail
starting at coordinate `-H`, with indices shifted to `[0,2H]`. This tail belongs to the one-sided
closure."

Contents: integer shifts (`twoShift_twoShift`, `iterate_twoShift_one`), compactness of
`TwoSided P`, the cylinder modulus of a continuous function on `[-H,H]`
(`exists_twoSided_modulus`, after `Morphic.MorphicPresentation.exists_cylinder_modulus`), the
tail map `proj H : X_w^± → X_w`, `(proj H x)_i = x_{i-H}` (`proj`), which intertwines the shifts
(`iterate_orbitShift_proj`), and the window function `windowObs F H ∈ C(X_w)` with
`|F(x) - windowObs F H (proj H x)| ≤ δ` (`exists_window_approx`).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicSystems

open Filter Topology GelfondSarnak.Morphic
open scoped BigOperators

noncomputable section

variable {P : MorphicPresentation}

/-! ### Integer shifts -/

theorem twoShift_twoShift (k l : ℤ) (x : TwoSided P) :
    twoShift P k (twoShift P l x) = twoShift P (k + l) x := by
  apply Subtype.ext
  funext n
  show x.1 (n + k + l) = x.1 (n + (k + l))
  rw [add_assoc]

theorem twoShift_zero (x : TwoSided P) : twoShift P 0 x = x := by
  apply Subtype.ext
  funext n
  show x.1 (n + 0) = x.1 n
  rw [add_zero]

theorem iterate_twoShift_one (m : ℕ) (x : TwoSided P) :
    (twoShift P 1)^[m] x = twoShift P m x := by
  induction m generalizing x with
  | zero => simp only [Function.iterate_zero, id, Nat.cast_zero, twoShift_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, twoShift_twoShift]
    congr 1
    push_cast
    ring

/-! ### Compactness -/

theorem twoSided_mem_alphabet {x : ℤ → ℂ} (hx : x ∈ twoSidedSet P) (n : ℤ) :
    x n ∈ P.outputAlphabet := by
  obtain ⟨p, hp⟩ := hx n 1
  have h := hp 0 one_pos
  simp only [Nat.cast_zero, add_zero] at h
  rw [h]
  exact P.word_mem_outputAlphabet _

theorem isClosed_twoSidedSet : IsClosed (twoSidedSet P) := by
  have e : twoSidedSet P = ⋂ (m : ℤ) (L : ℕ),
      (fun x : ℤ → ℂ => fun i : Fin L => x (m + (i : ℕ))) ⁻¹'
        (Set.range fun p : ℕ => fun i : Fin L => P.word (p + i)) := by
    ext x
    simp only [twoSidedSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_range]
    constructor
    · intro hx m L
      obtain ⟨p, hp⟩ := hx m L
      exact ⟨p, funext fun i => (hp i i.2).symm⟩
    · intro hx m L
      obtain ⟨p, hp⟩ := hx m L
      exact ⟨p, fun i hi => (congrFun hp ⟨i, hi⟩).symm⟩
  rw [e]
  refine isClosed_iInter fun m => isClosed_iInter fun L => ?_
  refine IsClosed.preimage (continuous_pi fun i => continuous_apply _) ?_
  refine Set.Finite.isClosed ?_
  refine (Set.Finite.pi (t := fun _ : Fin L => (P.outputAlphabet : Set ℂ))
    fun _ => P.outputAlphabet.finite_toSet).subset ?_
  rintro _ ⟨p, rfl⟩ i _
  exact P.word_mem_outputAlphabet _

theorem isCompact_twoSidedSet : IsCompact (twoSidedSet P) := by
  have hK : IsCompact (Set.univ.pi fun _ : ℤ => (P.outputAlphabet : Set ℂ)) :=
    isCompact_univ_pi fun _ => P.outputAlphabet.finite_toSet.isCompact
  exact hK.of_isClosed_subset isClosed_twoSidedSet fun x hx n _ => twoSided_mem_alphabet hx n

instance (P : MorphicPresentation) : CompactSpace (TwoSided P) :=
  isCompact_iff_compactSpace.mp isCompact_twoSidedSet

/-! ### The cylinder modulus on `[-H, H]` -/

/-- Continuous functions on the two-sided system depend uniformly on finitely many coordinates
(copy of `Morphic.MorphicPresentation.exists_cylinder_modulus` for the index set `ℤ`). -/
theorem exists_twoSided_modulus (F : C(TwoSided P, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ x y : TwoSided P, (∀ i : ℤ, -(H : ℤ) ≤ i → i ≤ H → x.1 i = y.1 i) →
      dist (F x) (F y) < ε := by
  have hu : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous F.continuous
  have hmem := hu (Metric.dist_mem_uniformity hε)
  rw [uniformity_subtype, Filter.mem_map, Filter.mem_comap] at hmem
  obtain ⟨t, ht, hts⟩ := hmem
  rw [Pi.uniformity, Filter.mem_iInf] at ht
  obtain ⟨I, hI, V, hV, rfl⟩ := ht
  obtain ⟨B, hB⟩ := (hI.image Int.natAbs).bddAbove
  refine ⟨B, fun x y hxy => ?_⟩
  have hin : ((x.1, y.1) : (ℤ → ℂ) × (ℤ → ℂ)) ∈ ⋂ i, V i := by
    rw [Set.mem_iInter]
    intro i
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp (hV i)
    apply hUV
    have hi : ((i : ℤ)).natAbs ≤ B := hB ⟨i, i.2, rfl⟩
    have habs : |(i : ℤ)| ≤ B := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    show ((x.1 i, y.1 i) : ℂ × ℂ) ∈ U
    rw [hxy i h1 h2]
    exact refl_mem_uniformity hU
  exact hts (show ((x, y) : TwoSided P × TwoSided P) ∈
    (fun q => ((q.1 : ℤ → ℂ), (q.2 : ℤ → ℂ))) ⁻¹' ⋂ i, V i from hin)

/-! ### One-sided tails -/

theorem proj_mem (H : ℕ) (x : TwoSided P) :
    (fun i : ℕ => x.1 ((i : ℤ) - H)) ∈ P.orbitClosure := by
  have hw : ∀ L : ℕ, ∃ p : ℕ, ∀ i : ℕ, i < L → x.1 (-(H : ℤ) + i) = P.word (p + i) :=
    fun L => x.2 (-(H : ℤ)) L
  choose p hp using hw
  have hlim : Tendsto (fun L => MorphicPresentation.seqShift^[p L] P.word) atTop
      (𝓝 fun i : ℕ => x.1 ((i : ℤ) - H)) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop i] with L hL
    rw [MorphicPresentation.seqShift_iterate]
    show P.word (i + p L) = x.1 ((i : ℤ) - H)
    rw [add_comm i, ← hp L i hL]
    exact congrArg x.1 (by ring)
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun L => ⟨p L, rfl⟩)

/-- The one-sided tail from coordinate `-H`: `(proj H x)_i = x_{i-H}`. -/
def proj (H : ℕ) (x : TwoSided P) : P.OrbitClosure :=
  ⟨fun i => x.1 ((i : ℤ) - H), proj_mem H x⟩

theorem iterate_orbitShift_proj (H m : ℕ) (x : TwoSided P) :
    P.orbitShift^[m] (proj H x) = proj H (twoShift P m x) := by
  apply Subtype.ext
  rw [MorphicPresentation.orbitShift_iterate_val, MorphicPresentation.seqShift_iterate]
  funext i
  show x.1 (((i + m : ℕ) : ℤ) - H) = x.1 ((i : ℤ) - H + m)
  exact congrArg x.1 (by push_cast; ring)

theorem proj_twoShift_add (H m : ℕ) (s : ℤ) (x : TwoSided P) :
    proj H (twoShift P ((m : ℤ) + s) x) = P.orbitShift^[m] (proj H (twoShift P s x)) := by
  rw [iterate_orbitShift_proj, twoShift_twoShift]

/-! ### Window functions -/

theorem orbitClosure_mem_alphabet {y : ℕ → ℂ} (hy : y ∈ P.orbitClosure) (i : ℕ) :
    y i ∈ P.outputAlphabet := by
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => (P.outputAlphabet : Set ℂ)) :=
    isCompact_univ_pi fun _ => P.outputAlphabet.finite_toSet.isCompact
  have hsub : P.orbitClosure ⊆ Set.univ.pi fun _ : ℕ => (P.outputAlphabet : Set ℂ) := by
    refine closure_minimal ?_ hK.isClosed
    rintro _ ⟨m, rfl⟩ n _
    show (MorphicPresentation.seqShift^[m] P.word) n ∈ (P.outputAlphabet : Set ℂ)
    rw [MorphicPresentation.seqShift_iterate]
    exact P.word_mem_outputAlphabet _
  exact hsub hy i (Set.mem_univ i)

theorem isOpen_coord_eq (i : ℕ) (c : ℂ) : IsOpen {y : P.OrbitClosure | y.1 i = c} := by
  have e : {y : P.OrbitClosure | y.1 i = c} =
      (fun y : P.OrbitClosure => y.1 i) ⁻¹' ((↑(P.outputAlphabet.erase c) : Set ℂ)ᶜ) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe,
      Finset.mem_erase, not_and]
    constructor
    · intro h hne
      exact absurd h hne
    · intro h
      by_contra hne
      exact h hne (orbitClosure_mem_alphabet y.2 i)
  rw [e]
  exact (Finset.finite_toSet _).isClosed.isOpen_compl.preimage
    ((continuous_apply i).comp continuous_subtype_val)

open Classical in
/-- The value of `F` at a chosen two-sided point with window `v` on `[-H, H]` (zero if there is
none). -/
def winVal (F : C(TwoSided P, ℂ)) (H : ℕ) (v : Fin (2 * H + 1) → ℂ) : ℂ :=
  if h : ∃ z : TwoSided P, ∀ i : Fin (2 * H + 1), z.1 (((i : ℕ) : ℤ) - H) = v i then
    F (Classical.choose h) else 0

/-- The window function on the one-sided system: `F` read from the first `2H+1` coordinates. -/
def windowFun (F : C(TwoSided P, ℂ)) (H : ℕ) (y : P.OrbitClosure) : ℂ :=
  winVal F H fun i => y.1 i

theorem windowFun_congr (F : C(TwoSided P, ℂ)) (H : ℕ) {y y' : P.OrbitClosure}
    (h : ∀ i : ℕ, i ≤ 2 * H → y.1 i = y'.1 i) : windowFun F H y = windowFun F H y' := by
  unfold windowFun
  congr 1
  funext i
  exact h i (by have := i.2; omega)

theorem continuous_windowFun (F : C(TwoSided P, ℂ)) (H : ℕ) : Continuous (windowFun F H) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hopen : IsOpen (⋂ i ∈ Finset.range (2 * H + 1), {y' : P.OrbitClosure | y'.1 i = y.1 i}) :=
    isOpen_biInter_finset fun i _ => isOpen_coord_eq i _
  have hmem : y ∈ ⋂ i ∈ Finset.range (2 * H + 1), {y' : P.OrbitClosure | y'.1 i = y.1 i} := by
    simp
  have hev : windowFun F H =ᶠ[𝓝 y] fun _ => windowFun F H y := by
    filter_upwards [hopen.mem_nhds hmem] with y' hy'
    apply windowFun_congr
    intro i hi
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_range] at hy'
    exact hy' i (by omega)
  exact continuousAt_const.congr hev.symm

/-- The window function as a continuous observable on `X_w`. -/
def windowObs (F : C(TwoSided P, ℂ)) (H : ℕ) : C(P.OrbitClosure, ℂ) :=
  ⟨windowFun F H, continuous_windowFun F H⟩

theorem dist_windowObs_proj (F : C(TwoSided P, ℂ)) (H : ℕ) {δ : ℝ}
    (hmod : ∀ x y : TwoSided P, (∀ i : ℤ, -(H : ℤ) ≤ i → i ≤ H → x.1 i = y.1 i) →
      dist (F x) (F y) < δ) (x : TwoSided P) :
    dist (windowObs F H (proj H x)) (F x) < δ := by
  show dist (winVal F H fun i => (proj H x).1 i) (F x) < δ
  unfold winVal
  have hex : ∃ z : TwoSided P, ∀ i : Fin (2 * H + 1),
      z.1 (((i : ℕ) : ℤ) - H) = (proj H x).1 i := ⟨x, fun i => rfl⟩
  rw [dite_eq_left hex]
  have hz := Classical.choose_spec hex
  apply hmod
  intro j hj1 hj2
  have h := hz ⟨(j + H).toNat, by omega⟩
  simp only [proj] at h
  have e : (((j + H).toNat : ℕ) : ℤ) - H = j := by omega
  rw [e] at h
  exact h

/-- Uniform approximation of a continuous function on the two-sided system by a continuous
function of the one-sided tail from `-H`. -/
theorem exists_window_approx (F : C(TwoSided P, ℂ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (H : ℕ) (F' : C(P.OrbitClosure, ℂ)), ∀ x : TwoSided P, ‖F x - F' (proj H x)‖ ≤ δ := by
  obtain ⟨H, hH⟩ := exists_twoSided_modulus F δ hδ
  refine ⟨H, windowObs F H, fun x => ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact (dist_windowObs_proj F H hH x).le

end

end GelfondSarnak.MorphicSystems
