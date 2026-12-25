import GelfondSarnak.Morphic.ActiveGaps
import GelfondSarnak.Morphic.PisotPower

/-!
# The measure part of Proposition d:return-recoding

Paper, proof of d:return-recoding: "Therefore the new name-image means tend to `ν` on every
cylinder. A primitive nonerasing output system is uniquely ergodic … Hence its invariant measure
is exactly `ν`." We reach the same conclusion through supports. The recoded system `P'` has the
same factors as the images `φ(U_m(a₀))` of the tiles of the dominant letter
(`ReturnWordSystem`, the combinatorial part). Then

* the word of `P'` lies in `X_w`, so the orbit closure of `P'` is a closed invariant subset of
  `X_w` and the inclusion is the embedding `e`;
* every window of positive `ν`-measure occurs in some tile of `a₀` (d:tile-frequencies, proved),
  so `μ`-almost every point of `X_w` lies in the orbit closure of `P'`;
* `μ` restricted to that closed invariant subset is an invariant probability `ν'` of `P'` with
  `ν'.map e = μ`.

* `ReturnWordSystem`: the combinatorial and algebraic part of d:return-recoding, proved by
  `returnWordSystem_of` and `returnWordSystemFixed_holds`.
* `returnRecodingGaps_of : ReturnWordSystem → ReturnRecodingGaps`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Polynomial

/-- A sequence that agrees on every initial segment with a point of a closed set lies in it. -/
theorem mem_of_forall_agree {C : Set (ℕ → ℂ)} (hC : IsClosed C) {x : ℕ → ℂ}
    (h : ∀ n, ∃ y ∈ C, ∀ i < n, y i = x i) : x ∈ C := by
  choose y hyC hy using h
  have hT : Tendsto y atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (hy n i hn).symm
  exact hC.mem_of_tendsto hT (Eventually.of_forall hyC)

/-- An occurrence of an infix inside a list read off a sequence. -/
theorem exists_occurrence_of_infix {z : ℕ → ℂ} {L U : List ℂ}
    (hU : ∀ i (h : i < U.length), z i = U[i]) (hLU : L <:+: U) :
    ∃ pos, ∀ i (h : i < L.length), z (pos + i) = L[i] := by
  obtain ⟨s, t, rfl⟩ := hLU
  refine ⟨s.length, fun i hi => ?_⟩
  have h1 : s.length + i < (s ++ L ++ t).length := by simp; omega
  rw [hU _ h1]
  simp [List.getElem_append_right, List.getElem_append_left, hi]

namespace MorphicPresentation

variable (P : MorphicPresentation)

theorem seqShift_iterate_mem {x : ℕ → ℂ} (hx : x ∈ P.orbitClosure) (m : ℕ) :
    seqShift^[m] x ∈ P.orbitClosure := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact P.seqShift_mapsTo ih

theorem orbitClosure_subset_of_word_mem {P' : MorphicPresentation}
    (h : P'.word ∈ P.orbitClosure) : P'.orbitClosure ⊆ P.orbitClosure := by
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨m, rfl⟩
  exact P.seqShift_iterate_mem h m

theorem word_eq_getElem {n k : ℕ} (hk : n < (P.outWord k).length) :
    P.word n = (P.outWord k)[n] := by
  rw [P.word_eq_getD hk, List.getD_eq_getElem]

/-- Every coordinate of a point of the orbit closure is a value of the word. -/
theorem exists_word_eq_of_mem {x : ℕ → ℂ} (hx : x ∈ P.orbitClosure) (i : ℕ) :
    ∃ m, x i = P.word m := by
  have hfin : (Set.range P.word).Finite :=
    P.outputAlphabet.finite_toSet.subset fun _ ⟨m, hm⟩ => hm ▸ P.word_mem_outputAlphabet m
  have hcont : Continuous fun y : ℕ → ℂ => y i := continuous_apply i
  have hsub : (fun y : ℕ → ℂ => y i) '' P.orbitClosure ⊆ Set.range P.word := by
    refine (image_closure_subset_closure_image hcont).trans ?_
    rw [hfin.isClosed.closure_subset_iff]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨i + m, ?_⟩
    show P.word (i + m) = (seqShift^[m] P.word) i
    rw [seqShift_iterate]
  obtain ⟨m, hm⟩ := hsub ⟨x, hx, rfl⟩
  exact ⟨m, hm.symm⟩

/-- A letter of positive slot mass occurs in some iterate of the start letter. -/
theorem exists_mem_iter_of_mass (hD : P.Decorated) (ν : Measure P.OrbitClosure) {a : P.Letter}
    (h : 0 < P.letterMass ν a) : ∃ j, a ∈ P.letterIter j P.start := by
  by_contra hno
  push Not at hno
  apply h.ne'
  unfold letterMass
  convert measure_empty (μ := ν)
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨m, hm⟩ := P.exists_word_eq_of_mem x.2 0
  obtain ⟨k, hk⟩ := P.exists_outWord_length_gt m
  rw [hm, P.word_eq_getElem hk] at hx
  have hmem : (P.outWord k)[m] ∈ (P.iter k).flatMap P.out := List.getElem_mem hk
  obtain ⟨c, hc, hcout⟩ := List.mem_flatMap.mp hmem
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨i', hi', hie'⟩ := List.mem_iff_getElem.mp hcout
  have := (hD.2.2 a c i i' hi hi' (by rw [hie, hie'])).1
  subst this
  exact hno k hc

/-- The tiles of a letter occurring in `σ^j(a_*)` occur in the word. -/
theorem tile_infix_outWord {a : P.Letter} {j : ℕ} (ha : a ∈ P.letterIter j P.start) (m : ℕ) :
    P.tile m a <:+: P.outWord (m + j) := by
  unfold tile outWord
  have h1 : P.letterIter m a <:+: P.iter (m + j) := by
    show P.letterIter m a <:+: P.letterIter (m + j) P.start
    rw [P.letterIter_add m j]
    exact infix_flatMap_of_mem ha
  exact h1.flatMap _

theorem ae_cyl_ne_zero (ν : Measure P.OrbitClosure) :
    ∀ᵐ z ∂ν, ∀ n, ν (P.cyl n fun i => z.1 i) ≠ 0 := by
  rw [ae_all_iff]
  intro n
  set S : Set (Fin n → ℂ) := {w | (∀ i, w i ∈ P.outputAlphabet) ∧ ν (P.cyl n w) = 0} with hS
  have hSfin : S.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin n => (P.outputAlphabet : Set ℂ))
      fun _ => P.outputAlphabet.finite_toSet).subset ?_
    intro w hw i _
    exact hw.1 i
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ w ∈ S, P.cyl n w) ?_
    ((measure_biUnion_null_iff hSfin.countable).mpr fun w hw => hw.2)
  intro z hz
  simp only [Set.mem_ofPred_eq, not_not] at hz
  have hS' : (fun i : Fin n => z.1 i) ∈ S :=
    ⟨fun i => P.mem_outputAlphabet_of_mem_orbitClosure z.2 i, hz⟩
  exact Set.mem_biUnion hS' (fun i => rfl)

end MorphicPresentation

/-- Statement, proved by `returnWordSystem_of` (`RecodingPower.lean`) from the case
`χ(a₀) = a₀`, `ReturnWordSystemFixed`. Paper, Proposition d:return-recoding, combinatorial and
algebraic part: with
an active letter `a₀` of a decorated presentation, the Perron value `Λ` of its component Pisot,
the trace relation `𝓡 M^{i₀} f_Λ(M) u = 0`, and at most `K` passive letters between consecutive
active occurrences in legal words, the return-word recoding (`τ₀`, names `ι`, outputs `π' = φ ∘ π ι`
for a letter map `φ`, after a power for "`χ(a) = a`, possible by idempotence" and a prolongable
name) is a primitive nonerasing presentation `P'` whose word has the same factors as the images
`φ(U_m(a₀))` of the tiles of `a₀` (by (d:return-conjugacy) and active primitivity), with Perron
root `Λ^k` and the length relation (d:recoded-length) for `f_{Λ^k}` ("A power to
obtain a prolongable letter preserves (d:recoded-length): `f_Λ(X) ∣ f_e(X^e)`"). -/
def ReturnWordSystem : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated → ∀ φ : ℂ → ℂ, ∀ a₀ : D.Letter, D.Active a₀ a₀ →
    D.Growing a₀ → ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → IsPisot Λ → ∀ i0 : ℕ,
    D.ReturnAnnihilates a₀ (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ)) →
    ∀ K : ℕ, (∀ (a b : D.Letter) (s : List D.Letter), D.Active a₀ a → D.Active a₀ b →
      (∀ x ∈ s, ¬ D.Active a₀ x) → D.Legal a₀ (a :: s ++ [b]) → s.length ≤ K) →
    ∃ P' : MorphicPresentation, P'.Nonerasing ∧ P'.Primitive ∧
      (∀ m, ∃ n, (D.tile m a₀).map φ <:+: P'.outWord n) ∧
      (∀ n, ∃ m, P'.outWord n <:+: (D.tile m a₀).map φ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ P'.PerronRoot (Λ ^ k) ∧
        ∃ i0' : ℕ, P'.LengthRelation (minpoly ℤ (Λ ^ k)) i0'

open MorphicPresentation in
/-- `ReturnRecodingGaps`, proved from the combinatorial part `ReturnWordSystem`, the
proved d:tile-frequencies, the support argument described in the module docstring, and
`IsPisot.pow` (a positive power of a Pisot number is Pisot). -/
theorem returnRecodingGaps_of (hW : ReturnWordSystem) : ReturnRecodingGaps := by
  intro P μ _ hμ D π hD hπc hπs hπT φ hπφ ν hprob herg hνμ a₀ hgr hmass hpred Λ hCP hP i0 hann
    K hK
  have hT := herg.toMeasurePreserving
  have hG := D.ae_noPred ν hT a₀ hpred
  have ha₀ := D.active_self_of_mass hD ν hT hG hmass
  obtain ⟨P', hne', hprim', hC1, hC2, k, hk, hPer, i0', hLen⟩ :=
    hW D hD φ a₀ ha₀ hgr Λ hCP hP i0 hann K hK
  have hPk : IsPisot (Λ ^ k) := hP.pow hk
  -- the word of `P'` lies in `X_w`
  have hφword : (fun n => φ (D.word n)) ∈ P.orbitClosure := by
    have h1 := (π D.wordPoint).2
    have heq : (π D.wordPoint).1 = fun n => φ (D.word n) := funext fun n => hπφ D.wordPoint n
    rw [heq] at h1
    exact h1
  obtain ⟨j, hj⟩ := D.exists_mem_iter_of_mass hD ν hmass
  have hword : P'.word ∈ P.orbitClosure := by
    refine mem_of_forall_agree isClosed_closure fun n => ?_
    obtain ⟨N, hN⟩ := P'.exists_outWord_length_gt n
    obtain ⟨m, hm⟩ := hC2 N
    have hinf : P'.outWord N <:+: (D.outWord (m + j)).map φ :=
      hm.trans ((D.tile_infix_outWord hj m).map φ)
    have hU : ∀ i (h : i < ((D.outWord (m + j)).map φ).length),
        φ (D.word i) = ((D.outWord (m + j)).map φ)[i] := by
      intro i h
      rw [List.getElem_map, D.word_eq_getElem (n := i) (k := m + j) (by simpa using h)]
    obtain ⟨pos, hpos⟩ := exists_occurrence_of_infix (z := fun i => φ (D.word i)) hU hinf
    refine ⟨seqShift^[pos] (fun i => φ (D.word i)), P.seqShift_iterate_mem hφword pos,
      fun i hi => ?_⟩
    rw [seqShift_iterate]
    show φ (D.word (i + pos)) = P'.word i
    have h1 := hpos i (by omega)
    rw [add_comm i pos, h1, P'.word_eq_getElem (n := i) (k := N) (by omega)]
  have hsub : P'.orbitClosure ⊆ P.orbitClosure := P.orbitClosure_subset_of_word_mem hword
  set e : P'.OrbitClosure → P.OrbitClosure := fun x => ⟨x.1, hsub x.2⟩ with he
  have hec : Continuous e := continuous_subtype_val.subtype_mk _
  have hei : Function.Injective e := fun x y h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  have heT : ∀ x, e (P'.orbitShift x) = P.orbitShift (e x) := fun x => rfl
  -- `μ`-almost every point lies in the orbit closure of `P'`
  have hmeasY : MeasurableSet {y : P.OrbitClosure | y.1 ∈ P'.orbitClosure} :=
    (isClosed_closure.preimage continuous_subtype_val).measurableSet
  have hY : ∀ᵐ y ∂μ, y.1 ∈ P'.orbitClosure := by
    rw [← hνμ, ae_map_iff hπc.measurable.aemeasurable hmeasY]
    filter_upwards [D.ae_cyl_ne_zero ν] with z hz
    refine mem_of_forall_agree isClosed_closure fun n => ?_
    have hfreq := tileFrequencies_of D hD ν herg a₀ hgr hmass hpred n (fun i => z.1 i)
    have hpos : 0 < ν.real (D.cyl n fun i => z.1 i) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hz n) (measure_ne_top ν _)
    obtain ⟨m, hm⟩ := (hfreq.eventually (lt_mem_nhds hpos)).exists
    have hcount : 0 < MorphicPresentation.wordCount (fun i : Fin n => z.1 i) (D.tile m a₀) := by
      by_contra h0
      have h00 : MorphicPresentation.wordCount (fun i : Fin n => z.1 i) (D.tile m a₀) = 0 := by
        omega
      rw [h00] at hm
      simp at hm
    unfold MorphicPresentation.wordCount at hcount
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcount
    rw [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨N, hN⟩ := hC1 m
    have hU : ∀ i (h : i < (P'.outWord N).length), P'.word i = (P'.outWord N)[i] :=
      fun i h => P'.word_eq_getElem h
    obtain ⟨pos, hpos⟩ := exists_occurrence_of_infix hU hN
    refine ⟨seqShift^[pos + p] P'.word, P'.seqShift_iterate_mem P'.word_mem_orbitClosure _,
      fun i hi => ?_⟩
    rw [seqShift_iterate]
    show P'.word (i + (pos + p)) = (π z).1 i
    have hlt : p + i < (D.tile m a₀).length := by omega
    have h1 := hpos (p + i) (by simpa using hlt)
    rw [show i + (pos + p) = pos + (p + i) by ring, h1, List.getElem_map, hπφ]
    have h2 : (D.tile m a₀).getD (p + i) 0 = z.1 i := hp2 ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ hlt] at h2
    exact congrArg φ h2
  -- the restriction of `μ` to the orbit closure of `P'`
  have hcl : Topology.IsClosedEmbedding e := hec.isClosedEmbedding hei
  have hme : MeasurableEmbedding e := hcl.measurableEmbedding
  set ν' : Measure P'.OrbitClosure := μ.comap e with hν'
  have hrange : ∀ᵐ y ∂μ, y ∈ Set.range e := by
    filter_upwards [hY] with y hy
    exact ⟨⟨y.1, hy⟩, rfl⟩
  have hmap : ν'.map e = μ := by
    rw [hν', hme.map_comap, Measure.restrict_eq_self_of_ae_mem hrange]
  have hprob' : IsProbabilityMeasure ν' := by
    constructor
    have h1 := congrArg (fun ρ : Measure P.OrbitClosure => ρ Set.univ) hmap
    rw [Measure.map_apply hme.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := μ)] at h1
    exact h1
  have hpres : MeasurePreserving P'.orbitShift ν' ν' := by
    refine ⟨P'.continuous_orbitShift.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply P'.continuous_orbitShift.measurable hs, hν',
      hme.comap_apply, hme.comap_apply]
    have himg : e '' (P'.orbitShift ⁻¹' s) = P.orbitShift ⁻¹' (e '' s) ∩ Set.range e := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨P'.orbitShift x, hx, heT x⟩, ⟨x, rfl⟩⟩
      · rintro ⟨⟨x', hx', hxy⟩, ⟨x, rfl⟩⟩
        refine ⟨x, ?_, rfl⟩
        have : P'.orbitShift x = x' := hei (by rw [heT, hxy])
        rw [Set.mem_preimage, this]
        exact hx'
    rw [himg, measure_inter_conull (ae_iff.mp hrange)]
    exact hμ.toMeasurePreserving.measure_preimage (hme.measurableSet_image' hs).nullMeasurableSet
  exact ⟨P', e, ν', hne', hprim', hec, hei, heT, hprob', hpres, hmap, k, hk, hPk, hPer, i0', hLen⟩

end

end GelfondSarnak.Morphic
