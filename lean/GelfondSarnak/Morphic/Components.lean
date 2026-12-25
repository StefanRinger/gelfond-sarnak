import GelfondSarnak.Morphic.Decorated

/-!
# Components, tiles and the finite ergodic list (`d:components`)

Paper, Appendix E, subsection `d:components`: on the decorated system the ergodic
invariant probabilities are located by components of the incidence graph.

* Lemma `d:dominant-component` and the first sentence of `d:bounded-components`: an
  ergodic probability giving positive mass to a growing letter has a component of positive
  slot mass without strict predecessor of positive mass, with Perron value `Λ > 1`.
* Proposition `d:tile-frequencies`, first sentence: the internal average of every fixed
  cylinder in the tile `U_m(a)` of an active letter, divided by `L_m(a)`, tends to the
  measure of the cylinder.
* Lemma `d:bounded-components`, second sentence: the ergodic probabilities without mass on
  growing letters belong to a fixed finite list.

The second sentence of `d:tile-frequencies` ("There are finitely many ergodic invariant
probabilities") follows: the frequencies of a component determine the measure, and the
component is chosen among the finitely many letters. This file states the first two items
as `TileFrequencies` and the third as `BoundedComponents` and proves
`FinitelyManyErgodicDecorated` from them (`finitelyManyErgodicDecorated_of`). The cylinder
sets form a generating π-system of the Borel sets of the orbit closure
(`measurableSpace_eq_generateFrom_cyl`), so cylinder measures determine a probability
(`eq_of_cyl`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-! ### Tiles, growth and the predecessor order -/

/-- The `m`-tile `U_m(a) = π σ^m(a)`, an actual word (no recognizable tiling assumed). -/
def tile (m : ℕ) (a : D.Letter) : List ℂ := (D.letterIter m a).flatMap D.out

/-- A letter is growing when the lengths `L_m(a) = |U_m(a)|` of its tiles are unbounded. -/
def Growing (a : D.Letter) : Prop := ¬ BddAbove (Set.range fun m : ℕ => (D.tile m a).length)

/-- `c` is a strict predecessor of `a`: it reaches `a` by a directed path, but lies in a
different component. -/
def StrictPred (c a : D.Letter) : Prop := D.Reaches c a ∧ ¬ D.Reaches a c

theorem reaches_trans {a b c : D.Letter} (h1 : D.Reaches a b) (h2 : D.Reaches b c) :
    D.Reaches a c := by
  obtain ⟨m, hm, hmem⟩ := h1
  obtain ⟨m', hm', hmem'⟩ := h2
  refine ⟨m' + m, by omega, ?_⟩
  rw [letterIter, iterate_substWord_add_single, List.mem_flatMap]
  exact ⟨b, hmem, hmem'⟩

theorem strictPred_trans {a b c : D.Letter} (h1 : D.StrictPred a b) (h2 : D.StrictPred b c) :
    D.StrictPred a c :=
  ⟨D.reaches_trans h1.1 h2.1, fun h => h2.2 (D.reaches_trans h h1.1)⟩

theorem strictPred_irrefl (a : D.Letter) : ¬ D.StrictPred a a := fun h => h.2 h.1

theorem tile_add (n m : ℕ) (a : D.Letter) :
    D.tile (n + m) a = (D.letterIter m a).flatMap fun c => D.tile n c :=
  D.flatMap_out_letterIter_add n m a

/-- Every predecessor of a growing letter is growing. -/
theorem growing_of_reaches {b g : D.Letter} (h : D.Reaches b g) (hg : D.Growing g) :
    D.Growing b := by
  obtain ⟨m, -, hmem⟩ := h
  intro ⟨B, hB⟩
  apply hg
  refine ⟨B, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : (D.tile n g).length ≤ (D.tile (n + m) b).length := by
    rw [tile_add, List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨g, hmem, rfl⟩)
  exact h1.trans (hB ⟨n + m, rfl⟩)

/-! ### Slot masses and cylinders -/

/-- The slot mass of a letter: the probability that the origin is one of its slots. -/
def letterMass (μ : Measure D.OrbitClosure) (a : D.Letter) : ENNReal :=
  μ {x | x.1 0 ∈ D.out a}

/-- The cylinder of the word `w` at the origin. -/
def cyl (k : ℕ) (w : Fin k → ℂ) : Set D.OrbitClosure := {x | ∀ i : Fin k, x.1 i = w i}

/-- The number of occurrences of the word `w` wholly inside the word `U`. -/
def wordCount {k : ℕ} (w : Fin k → ℂ) (U : List ℂ) : ℕ :=
  ((Finset.range (U.length + 1 - k)).filter fun j => ∀ i : Fin k, U.getD (j + i) 0 = w i).card

theorem measurable_coord (i : ℕ) : Measurable fun x : D.OrbitClosure => x.1 i :=
  (measurable_pi_apply i).comp measurable_subtype_coe

theorem measurableSet_cyl (k : ℕ) (w : Fin k → ℂ) : MeasurableSet (D.cyl k w) := by
  have : D.cyl k w = ⋂ i : Fin k, (fun x : D.OrbitClosure => x.1 i) ⁻¹' {w i} := by
    ext x; simp [cyl]
  rw [this]
  exact MeasurableSet.iInter fun i => D.measurable_coord i (measurableSet_singleton _)

/-- The cylinders form a π-system. -/
theorem isPiSystem_cyl : IsPiSystem {S : Set D.OrbitClosure | ∃ k w, S = D.cyl k w} := by
  rintro _ ⟨k, w, rfl⟩ _ ⟨k', w', rfl⟩ ⟨x, hx, hx'⟩
  refine ⟨max k k', fun j => x.1 j, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, cyl, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hy, hy'⟩ j
    rcases lt_max_iff.mp j.2 with hj | hj
    · rw [hy ⟨j, hj⟩, hx ⟨j, hj⟩]
    · rw [hy' ⟨j, hj⟩, hx' ⟨j, hj⟩]
  · intro hy
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← hx i]
      exact hy ⟨i, lt_max_of_lt_left i.2⟩
    · rw [← hx' i]
      exact hy ⟨i, lt_max_of_lt_right i.2⟩

/-- The cylinders generate the Borel σ-algebra of the orbit closure. -/
theorem measurableSpace_eq_generateFrom_cyl :
    (inferInstance : MeasurableSpace D.OrbitClosure) =
      MeasurableSpace.generateFrom {S : Set D.OrbitClosure | ∃ k w, S = D.cyl k w} := by
  set C := {S : Set D.OrbitClosure | ∃ k w, S = D.cyl k w} with hC
  apply le_antisymm
  · letI : MeasurableSpace D.OrbitClosure := MeasurableSpace.generateFrom C
    have hcoord : ∀ i : ℕ, Measurable fun x : D.OrbitClosure => x.1 i := by
      intro i
      let g : D.OrbitClosure → (D.outputAlphabet : Set ℂ) :=
        fun x => ⟨x.1 i, D.mem_outputAlphabet_of_mem_orbitClosure x.2 i⟩
      have hg : Measurable g := by
        apply measurable_to_countable'
        intro a
        set W : Set (Fin (i + 1) → ℂ) :=
          {w | (∀ j, w j ∈ (D.outputAlphabet : Set ℂ)) ∧ w (Fin.last i) = a.1} with hW
        have hWfin : W.Finite := by
          refine (Set.Finite.pi (t := fun _ : Fin (i + 1) => (D.outputAlphabet : Set ℂ))
            fun _ => D.outputAlphabet.finite_toSet).subset ?_
          intro w hw j _
          exact hw.1 j
        have heq : g ⁻¹' {a} = ⋃ w ∈ W, D.cyl (i + 1) w := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
          constructor
          · intro hx
            refine ⟨fun j => x.1 j, ⟨fun j => D.mem_outputAlphabet_of_mem_orbitClosure x.2 j, ?_⟩,
              fun j => rfl⟩
            have := congrArg Subtype.val hx
            simpa [g] using this
          · rintro ⟨w, ⟨-, hwl⟩, hxw⟩
            apply Subtype.ext
            have := hxw (Fin.last i)
            simp only [Fin.val_last] at this
            simp only [g]
            rw [this, hwl]
        rw [heq]
        exact MeasurableSet.biUnion hWfin.countable fun w _ =>
          MeasurableSpace.measurableSet_generateFrom ⟨i + 1, w, rfl⟩
      exact (measurable_subtype_coe).comp hg
    have hval : Measurable (Subtype.val : D.OrbitClosure → ℕ → ℂ) :=
      measurable_pi_iff.mpr hcoord
    exact hval.comap_le
  · exact MeasurableSpace.generateFrom_le fun S ⟨k, w, hS⟩ => hS ▸ D.measurableSet_cyl k w

/-- Two probabilities on the orbit closure with the same cylinder measures are equal. -/
theorem eq_of_cyl (μ ν : Measure D.OrbitClosure) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ k w, μ.real (D.cyl k w) = ν.real (D.cyl k w)) : μ = ν := by
  refine ext_of_generate_finite _ D.measurableSpace_eq_generateFrom_cyl D.isPiSystem_cyl ?_
    (by simp)
  rintro _ ⟨k, w, rfl⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h k w)

end MorphicPresentation

/-! ### The statements and the finite ergodic list -/

/-- Statement, proved (`tileFrequencies_of` in `TileFrequenciesProof.lean`). Paper:
d:dominant-component, the first sentence of d:bounded-components and the first sentence of
d:tile-frequencies, on the one-sided decorated system. Let `a` be a growing letter of
positive slot mass with no strict predecessor of positive slot mass. Its component is a
component as in d:dominant-component; it has Perron value `Λ > 1` (d:bounded-components),
so `a` is active, and the internal frequency of every fixed cylinder word in the tile
`U_m(a)`, divided by `L_m(a)`, tends to the measure of the cylinder (d:tile-frequencies, at
the active letter `a`). -/
def TileFrequencies : Prop :=
  ∀ D : MorphicPresentation, D.Decorated →
  ∀ (μ : Measure D.OrbitClosure) [IsProbabilityMeasure μ], Ergodic D.orbitShift μ →
  ∀ a : D.Letter, D.Growing a → 0 < D.letterMass μ a →
    (∀ c, D.StrictPred c a → D.letterMass μ c = 0) →
    ∀ (k : ℕ) (w : Fin k → ℂ),
      Tendsto (fun m => (MorphicPresentation.wordCount w (D.tile m a) : ℝ) /
        (D.tile m a).length) atTop (𝓝 (μ.real (D.cyl k w)))

/-- Statement, proved (`boundedComponents_of` in `BoundedComponentsProof.lean`). Paper:
d:bounded-components, second sentence, on the one-sided decorated system: the ergodic
probabilities giving no mass to growing letters belong to a fixed finite list of periodic
orbit measures (each is carried by the points of some period `p ≥ 1`). -/
def BoundedComponents : Prop :=
  ∀ D : MorphicPresentation, D.Decorated →
    ∃ S : Set (Measure D.OrbitClosure), S.Finite ∧
      ∀ μ : Measure D.OrbitClosure, IsProbabilityMeasure μ → Ergodic D.orbitShift μ →
        (∀ a, D.Growing a → D.letterMass μ a = 0) →
          μ ∈ S ∧ ∃ p : ℕ, 1 ≤ p ∧ ∀ᵐ x ∂μ, D.orbitShift^[p] x = x

/-- Choice of a dominant letter: an ergodic probability with mass on a growing letter has a
growing letter of positive mass without strict predecessor of positive mass (the choice
before d:bounded-components: "a maximal positive-mass predecessor of a positive-mass growing
letter"). -/
theorem exists_dominant_letter (D : MorphicPresentation) (μ : Measure D.OrbitClosure) {g : D.Letter}
    (hg : D.Growing g) (hμg : 0 < D.letterMass μ g) :
    ∃ b, D.Growing b ∧ 0 < D.letterMass μ b ∧ ∀ c, D.StrictPred c b → D.letterMass μ c = 0 := by
  classical
  set T : Finset D.Letter :=
    Finset.univ.filter fun b => (b = g ∨ D.Reaches b g) ∧ 0 < D.letterMass μ b with hT
  have hgT : g ∈ T := by simp [hT, hμg]
  set f : D.Letter → ℕ := fun b => (Finset.univ.filter fun c => D.StrictPred c b).card with hf
  obtain ⟨b, hbT, hbmin⟩ := T.exists_min_image f ⟨g, hgT⟩
  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hbT
  obtain ⟨hbg, hbpos⟩ := hbT
  have hbgrow : D.Growing b := by
    rcases hbg with rfl | hr
    · exact hg
    · exact D.growing_of_reaches hr hg
  refine ⟨b, hbgrow, hbpos, fun c hc => ?_⟩
  by_contra hne
  have hcpos : 0 < D.letterMass μ c := pos_iff_ne_zero.mpr hne
  have hcg : c = g ∨ D.Reaches c g := by
    rcases hbg with rfl | hr
    · exact Or.inr hc.1
    · exact Or.inr (D.reaches_trans hc.1 hr)
  have hcT : c ∈ T := by simp [hT, hcg, hcpos]
  have hlt : f c < f b := by
    apply Finset.card_lt_card
    refine ⟨fun d hd => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact D.strictPred_trans hd hc
    · have : c ∈ Finset.univ.filter fun d => D.StrictPred d b := by simp [hc]
      have := hsub this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact D.strictPred_irrefl c this
  exact absurd (hbmin c hcT) (not_le.mpr hlt)

/-- Paper: d:tile-frequencies, second sentence ("There are finitely many ergodic invariant
probabilities on `X`"), on the one-sided decorated system: the frequencies of a dominant
letter determine the measure ("It determines at most one measure for each eligible
component"), and d:bounded-components supplies the finite remaining list. Proves
`FinitelyManyErgodicDecorated` from `TileFrequencies` and `BoundedComponents`. -/
theorem finitelyManyErgodicDecorated_of (hT : TileFrequencies) (hB : BoundedComponents) :
    FinitelyManyErgodicDecorated := by
  intro D hD
  obtain ⟨S, hSfin, hS⟩ := hB D hD
  set M : D.Letter → Set (Measure D.OrbitClosure) := fun b =>
    {μ | IsProbabilityMeasure μ ∧ Ergodic D.orbitShift μ ∧ D.Growing b ∧
      0 < D.letterMass μ b ∧ ∀ c, D.StrictPred c b → D.letterMass μ c = 0} with hM
  have hMsub : ∀ b, (M b).Subsingleton := by
    rintro b μ ⟨hμ, hμe, hb, hμb, hμc⟩ ν ⟨hν, hνe, -, hνb, hνc⟩
    refine D.eq_of_cyl μ ν fun k w => ?_
    exact tendsto_nhds_unique (hT D hD μ hμe b hb hμb hμc k w) (hT D hD ν hνe b hb hνb hνc k w)
  refine ⟨S ∪ ⋃ b, M b, hSfin.union (Set.finite_iUnion fun b => (hMsub b).finite),
    fun μ hμ herg => ?_⟩
  by_cases h0 : ∀ a, D.Growing a → D.letterMass μ a = 0
  · exact Or.inl (hS μ hμ herg h0).1
  · push Not at h0
    obtain ⟨g, hg, hμg⟩ := h0
    obtain ⟨b, hb, hbpos, hbmin⟩ := exists_dominant_letter D μ hg (pos_iff_ne_zero.mpr hμg)
    exact Or.inr (Set.mem_iUnion.mpr ⟨b, hμ, herg, hb, hbpos, hbmin⟩)

end

end GelfondSarnak.Morphic
