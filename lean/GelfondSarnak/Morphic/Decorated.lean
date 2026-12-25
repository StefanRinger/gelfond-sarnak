import GelfondSarnak.Morphic.Erasure
import GelfondSarnak.Morphic.RationalPrimesTagged
import GelfondSarnak.MorphicInputs.ErgodicLift

/-!
# The decorated slot system and its factor map onto `X_w`

Paper, Appendix E, `d:components`: "Replace the output of `a` by the distinct
slots `(a,0), …, (a,u_a-1)`, where `u_a = |π(a)| ≥ 1`. The letter map from slots to the
original output recovers `w`. Let `X` be the … language subshift of the decorated word.
Every one-sided point of `X_w` lifts to the one-sided decorated closure by compactness along
the same shifts."

Formalization: the slots are encoded injectively as complex numbers, so the decorated word
is again a morphic word, of a *decorated* presentation (nonerasing, transitively closed
occurrence relation after the power normalization of `d:erasure`, pairwise distinct slot
letters). The coordinatewise letter map is a continuous, surjective, shift-commuting map of
the one-sided orbit closures. The appendix states its results about invariant measures on
the decorated system; with the standard lifting of ergodic measures through factors
(`MorphicInputs.ErgodicLift`) they transfer to `X_w`. This file proves the transfers of
`FinitelyManyErgodic` and `RationalPrimesX`.

The paper uses the two-sided decorated subshift; we use its one-sided version (the
one-sided orbit closure of the decorated word), consistently with `X_w`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-! ### Values of points of the orbit closure -/

theorem mem_outputAlphabet_of_mem_orbitClosure {x : ℕ → ℂ} (hx : x ∈ P.orbitClosure)
    (n : ℕ) : x n ∈ P.outputAlphabet := by
  have hK : IsClosed (Set.univ.pi fun _ : ℕ => (P.outputAlphabet : Set ℂ)) :=
    (isCompact_univ_pi fun _ => P.outputAlphabet.finite_toSet.isCompact).isClosed
  have hsub : P.orbitClosure ⊆ Set.univ.pi fun _ : ℕ => (P.outputAlphabet : Set ℂ) := by
    refine closure_minimal ?_ hK
    rintro _ ⟨m, rfl⟩
    intro k _
    show (seqShift^[m] P.word) k ∈ (P.outputAlphabet : Set ℂ)
    rw [seqShift_iterate]
    exact P.word_mem_outputAlphabet _
  exact hsub hx n (Set.mem_univ n)

/-! ### One-block factor maps between orbit closures -/

/-- A letter map `φ` carrying the word of `D` to the word of `P` induces a continuous map of
the orbit closures (continuity only uses `φ` on the finite alphabet of `D`). -/
theorem continuousOn_comp_orbitClosure (D : MorphicPresentation) (φ : ℂ → ℂ) :
    ContinuousOn (fun x : ℕ → ℂ => φ ∘ x) D.orbitClosure := by
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_pi fun n => ?_
  let c : D.orbitClosure → (D.outputAlphabet : Set ℂ) := fun x =>
    ⟨x.1 n, D.mem_outputAlphabet_of_mem_orbitClosure x.2 n⟩
  have hc : Continuous c :=
    ((continuous_apply n).comp continuous_subtype_val).subtype_mk _
  have hφ : Continuous fun z : (D.outputAlphabet : Set ℂ) => φ z.1 :=
    continuous_of_discreteTopology
  exact hφ.comp hc

theorem seqShift_comp (φ : ℂ → ℂ) (x : ℕ → ℂ) : seqShift (φ ∘ x) = φ ∘ seqShift x := rfl

theorem iterate_seqShift_comp (φ : ℂ → ℂ) (x : ℕ → ℂ) (m : ℕ) :
    seqShift^[m] (φ ∘ x) = φ ∘ seqShift^[m] x := by
  rw [seqShift_iterate, seqShift_iterate]; rfl

theorem image_orbitClosure_eq (D : MorphicPresentation) (φ : ℂ → ℂ)
    (hφ : ∀ n, φ (D.word n) = P.word n) :
    (fun x : ℕ → ℂ => φ ∘ x) '' D.orbitClosure = P.orbitClosure := by
  have hw : φ ∘ D.word = P.word := funext hφ
  have horb : (fun x : ℕ → ℂ => φ ∘ x) '' Set.range (fun m : ℕ => seqShift^[m] D.word) =
      Set.range fun m : ℕ => seqShift^[m] P.word := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, by rw [← hw, iterate_seqShift_comp]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨_, ⟨m, rfl⟩, by rw [← hw, iterate_seqShift_comp]⟩
  have hcont := D.continuousOn_comp_orbitClosure φ
  apply le_antisymm
  · have := hcont.image_closure (s := Set.range fun m : ℕ => seqShift^[m] D.word)
    rw [horb] at this
    exact this
  · have hcpt : IsCompact ((fun x : ℕ → ℂ => φ ∘ x) '' D.orbitClosure) :=
      D.isCompact_orbitClosure.image_of_continuousOn hcont
    refine closure_minimal ?_ hcpt.isClosed
    rw [← horb]
    exact Set.image_mono subset_closure

/-- The factor map `D.OrbitClosure → P.OrbitClosure` induced by a letter map. -/
def factorMap (D : MorphicPresentation) (φ : ℂ → ℂ) (hφ : ∀ n, φ (D.word n) = P.word n)
    (x : D.OrbitClosure) : P.OrbitClosure :=
  ⟨φ ∘ x.1, by rw [← P.image_orbitClosure_eq D φ hφ]; exact ⟨x.1, x.2, rfl⟩⟩

theorem continuous_factorMap (D : MorphicPresentation) (φ : ℂ → ℂ)
    (hφ : ∀ n, φ (D.word n) = P.word n) : Continuous (P.factorMap D φ hφ) :=
  ((continuousOn_iff_continuous_restrict.mp (D.continuousOn_comp_orbitClosure φ))).subtype_mk _

theorem surjective_factorMap (D : MorphicPresentation) (φ : ℂ → ℂ)
    (hφ : ∀ n, φ (D.word n) = P.word n) : Function.Surjective (P.factorMap D φ hφ) := by
  intro y
  have hy : y.1 ∈ (fun x : ℕ → ℂ => φ ∘ x) '' D.orbitClosure := by
    rw [P.image_orbitClosure_eq D φ hφ]; exact y.2
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem factorMap_shift (D : MorphicPresentation) (φ : ℂ → ℂ)
    (hφ : ∀ n, φ (D.word n) = P.word n) (x : D.OrbitClosure) :
    P.factorMap D φ hφ (D.orbitShift x) = P.orbitShift (P.factorMap D φ hφ x) := rfl

/-! ### The slot presentation -/

/-- Pairwise distinct slot letters: equal output letters come from the same slot. -/
def SlotOutputs : Prop :=
  ∀ (a a' : P.Letter) (i i' : ℕ) (hi : i < (P.out a).length) (hi' : i' < (P.out a').length),
    (P.out a)[i] = (P.out a')[i'] → a = a' ∧ i = i'

/-- A decorated presentation: nonerasing, transitively closed occurrence relation (the
power normalization of `d:erasure`), and pairwise distinct slot letters. -/
def Decorated : Prop := P.Nonerasing ∧ P.OccurrenceClosed ∧ P.SlotOutputs

/-- The complex code of the slot `(a, i)`. -/
def slotCode (a : P.Letter) (i : ℕ) : ℂ :=
  (((Fintype.equivFin P.Letter a : ℕ) + Fintype.card P.Letter * i : ℕ) : ℂ)

theorem slotCode_inj {a a' : P.Letter} {i i' : ℕ} (h : P.slotCode a i = P.slotCode a' i') :
    a = a' ∧ i = i' := by
  unfold slotCode at h
  have h' := Nat.cast_injective (R := ℂ) h
  set c := Fintype.card P.Letter
  have hlt : ((Fintype.equivFin P.Letter a : ℕ)) < c := (Fintype.equivFin P.Letter a).2
  have hlt' : ((Fintype.equivFin P.Letter a' : ℕ)) < c := (Fintype.equivFin P.Letter a').2
  have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hmod : ((Fintype.equivFin P.Letter a : ℕ) + c * i) % c =
      ((Fintype.equivFin P.Letter a' : ℕ) + c * i') % c := by rw [h']
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt hlt'] at hmod
  have ha : a = a' := (Fintype.equivFin P.Letter).injective (Fin.ext hmod)
  subst ha
  refine ⟨rfl, ?_⟩
  have : c * i = c * i' := Nat.add_left_cancel h'
  exact Nat.eq_of_mul_eq_mul_left hc this

/-- The slot presentation: same substitution, the output of `a` replaced by its slots. -/
def slotted : MorphicPresentation where
  Letter := P.Letter
  subst := P.subst
  out := fun a => (List.range (P.out a).length).map (P.slotCode a)
  start := P.start
  tail := P.tail
  subst_start := P.subst_start
  unbounded := by
    refine P.unbounded.congr fun k => ?_
    simp only [List.length_flatMap, List.length_map, List.length_range]

theorem slotted_iter (k : ℕ) : P.slotted.iter k = P.iter k := rfl

theorem slotted_out_length (a : P.Letter) :
    (P.slotted.out a).length = (P.out a).length := by
  simp [slotted]

/-- The slots as a finite type. -/
abbrev Slot : Type := (a : P.Letter) × Fin (P.out a).length

/-- The output letter of a slot. -/
def slotVal (s : P.Slot) : ℂ := (P.out s.1)[s.2]

theorem slotCode_injective : Function.Injective fun s : P.Slot => P.slotCode s.1 s.2 := by
  rintro ⟨b, j⟩ ⟨b', j'⟩ h
  obtain ⟨hb, hj⟩ := P.slotCode_inj h
  dsimp only at hb hj
  subst hb
  have : j = j' := Fin.ext hj
  subst this
  rfl

/-- The letter map from slot codes to output letters. -/
def slotValue (z : ℂ) : ℂ :=
  open Classical in
  if h : ∃ s : P.Slot, P.slotCode s.1 s.2 = z then P.slotVal (Classical.choose h) else 0

theorem slotValue_slot (s : P.Slot) : P.slotValue (P.slotCode s.1 s.2) = P.slotVal s := by
  unfold slotValue
  split_ifs with h
  · exact congrArg P.slotVal (P.slotCode_injective (Classical.choose_spec h))
  · exact absurd ⟨s, rfl⟩ h

theorem slotValue_slotCode (a : P.Letter) (i : ℕ) (hi : i < (P.out a).length) :
    P.slotValue (P.slotCode a i) = (P.out a)[i] :=
  P.slotValue_slot ⟨a, ⟨i, hi⟩⟩

theorem map_slotValue_out (a : P.Letter) : (P.slotted.out a).map P.slotValue = P.out a := by
  refine List.ext_getElem (by simp [slotted]) fun i h1 h2 => ?_
  simp only [slotted, List.getElem_map, List.getElem_range]
  exact P.slotValue_slotCode a i h2

theorem map_slotValue_outWord (k : ℕ) :
    (P.slotted.outWord k).map P.slotValue = P.outWord k := by
  unfold outWord
  rw [List.map_flatMap, slotted_iter]
  congr 1
  funext a
  exact P.map_slotValue_out a

theorem slotValue_word (n : ℕ) : P.slotValue (P.slotted.word n) = P.word n := by
  obtain ⟨k, hk⟩ := P.slotted.exists_outWord_length_gt n
  have hk' : n < (P.outWord k).length := by
    rw [← P.map_slotValue_outWord k, List.length_map]; exact hk
  rw [P.slotted.word_eq_getD hk, P.word_eq_getD hk', List.getD_eq_getElem _ _ hk,
    List.getD_eq_getElem _ _ hk']
  simp only [← P.map_slotValue_outWord k, List.getElem_map]

theorem slotted_slotOutputs : P.slotted.SlotOutputs := by
  intro a a' i i' hi hi' h
  simp only [slotted, List.getElem_map, List.getElem_range] at h
  exact P.slotCode_inj h

theorem slotted_nonerasing (h : P.Nonerasing) : P.slotted.Nonerasing := by
  exact ⟨h.1, fun a hnil => h.2 a (by simpa [slotted] using hnil)⟩

theorem slotted_occurrenceClosed (h : P.OccurrenceClosed) : P.slotted.OccurrenceClosed := h

/-- Paper, `d:components`: every morphic word is the image under a letter map of the
word of a decorated presentation; the induced map of one-sided orbit closures is a
continuous, surjective factor map commuting with the shift. -/
theorem exists_decorated_factor :
    ∃ (D : MorphicPresentation) (π : D.OrbitClosure → P.OrbitClosure), D.Decorated ∧
      Continuous π ∧ Function.Surjective π ∧ ∀ x, π (D.orbitShift x) = P.orbitShift (π x) := by
  obtain ⟨Q, hQ, hw, hcl⟩ := P.exists_nonerasing_closed
  have hφ : ∀ n, Q.slotValue (Q.slotted.word n) = P.word n := fun n => by
    rw [Q.slotValue_word, hw]
  exact ⟨Q.slotted, P.factorMap Q.slotted Q.slotValue hφ,
    ⟨Q.slotted_nonerasing hQ, Q.slotted_occurrenceClosed hcl, Q.slotted_slotOutputs⟩,
    P.continuous_factorMap _ _ hφ, P.surjective_factorMap _ _ hφ, P.factorMap_shift _ _ hφ⟩

/-- `exists_decorated_factor` with the letter map made explicit: the factor map acts
coordinatewise, `(π x)(n) = φ(x(n))` (Paper, d:components: "the image under a letter map"). -/
theorem exists_decorated_letter_factor :
    ∃ (D : MorphicPresentation) (π : D.OrbitClosure → P.OrbitClosure) (φ : ℂ → ℂ),
      D.Decorated ∧ Continuous π ∧ Function.Surjective π ∧
      (∀ x, π (D.orbitShift x) = P.orbitShift (π x)) ∧ ∀ x n, (π x).1 n = φ (x.1 n) := by
  obtain ⟨Q, hQ, hw, hcl⟩ := P.exists_nonerasing_closed
  have hφ : ∀ n, Q.slotValue (Q.slotted.word n) = P.word n := fun n => by
    rw [Q.slotValue_word, hw]
  exact ⟨Q.slotted, P.factorMap Q.slotted Q.slotValue hφ, Q.slotValue,
    ⟨Q.slotted_nonerasing hQ, Q.slotted_occurrenceClosed hcl, Q.slotted_slotOutputs⟩,
    P.continuous_factorMap _ _ hφ, P.surjective_factorMap _ _ hφ, P.factorMap_shift _ _ hφ,
    fun _ _ => rfl⟩

end MorphicPresentation

/-! ### Transfer of the statements about ergodic measures -/

/-- Statement, proved (`finitelyManyErgodicDecorated_of`, from `TileFrequencies` and
`BoundedComponents`).
Paper: d:dominant-component, d:bounded-components and the second
sentence of d:tile-frequencies ("There are finitely many ergodic invariant probabilities on
`X`"), on the one-sided decorated system. -/
def FinitelyManyErgodicDecorated : Prop :=
  ∀ D : MorphicPresentation, D.Decorated →
    ∃ S : Set (Measure D.OrbitClosure), S.Finite ∧
      ∀ μ : Measure D.OrbitClosure, IsProbabilityMeasure μ → Ergodic D.orbitShift μ → μ ∈ S

/-- Statement, proved (`rationalPrimesDecorated_of`, from `BoundedComponents` and
`RecurrentCopies`).
Paper: d:rational-primes (second sentence of Lemma "Interior
occurrences and rational primes"), on the one-sided decorated system: for each ergodic
invariant probability only finitely many primes divide the orders of its root-of-unity
eigenvalues. -/
def RationalPrimesDecorated : Prop :=
  ∀ D : MorphicPresentation, D.Decorated →
  ∀ (μ : Measure D.OrbitClosure) [IsProbabilityMeasure μ],
    Ergodic D.orbitShift μ →
    ∃ E : Finset ℕ, ∀ (f : D.OrbitClosure → ℂ) (ζ : ℂ), MemLp f 2 μ →
      (∃ q : ℕ, 1 ≤ q ∧ ζ ^ q = 1) →
      (∀ᵐ x ∂μ, f (D.orbitShift x) = ζ * f x) → ¬ (f =ᵐ[μ] 0) →
        ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → p ∈ E

/-- Paper, `d:components` and the second sentence of `d:tile-frequencies`, transferred
from the decorated system to `X_w`: proves `FinitelyManyErgodic` from
`FinitelyManyErgodicDecorated` and the standard lifting of ergodic measures. -/
theorem finitelyManyErgodic_of (hL : MorphicInputs.ErgodicLift)
    (hD : FinitelyManyErgodicDecorated) : FinitelyManyErgodic := by
  intro P
  obtain ⟨D, π, hDec, hπc, hπs, hπT⟩ := P.exists_decorated_factor
  obtain ⟨S, hSfin, hS⟩ := hD D hDec
  refine ⟨(fun ν => ν.map π) '' S, hSfin.image _, fun μ hμ herg => ?_⟩
  obtain ⟨ν, hν, hνerg, hνμ⟩ := hL D.OrbitClosure P.OrbitClosure D.orbitShift P.orbitShift π
    D.continuous_orbitShift P.continuous_orbitShift hπc hπs hπT μ hμ herg
  exact ⟨ν, hS ν hν hνerg, hνμ⟩

/-- Paper, `d:rational-primes`, transferred from the decorated system to `X_w`
(eigenfunctions of a factor lift): proves `RationalPrimesX` from `RationalPrimesDecorated`
and the standard lifting of ergodic measures. -/
theorem rationalPrimesX_of (hL : MorphicInputs.ErgodicLift) (hD : RationalPrimesDecorated) :
    RationalPrimesX := by
  intro P μ _ herg
  obtain ⟨D, π, hDec, hπc, hπs, hπT⟩ := P.exists_decorated_factor
  obtain ⟨ν, hν, hνerg, hνμ⟩ := hL D.OrbitClosure P.OrbitClosure D.orbitShift P.orbitShift π
    D.continuous_orbitShift P.continuous_orbitShift hπc hπs hπT μ inferInstance herg
  obtain ⟨E, hE⟩ := hD D hDec ν hνerg
  refine ⟨E, fun f ζ hf hζ heig hne p hp hpd => ?_⟩
  have hπm : Measurable π := hπc.measurable
  have hmp : MeasurePreserving π ν μ := ⟨hπm, hνμ⟩
  have hgm : MemLp (f ∘ π) 2 ν := hf.comp_measurePreserving hmp
  have hgeig : ∀ᵐ y ∂ν, (f ∘ π) (D.orbitShift y) = ζ * (f ∘ π) y := by
    have := hmp.quasiMeasurePreserving.ae heig
    filter_upwards [this] with y hy
    simp only [Function.comp_apply, hπT]
    exact hy
  have hgne : ¬ ((f ∘ π) =ᵐ[ν] 0) := by
    intro h0
    apply hne
    have hfa := hf.aestronglyMeasurable
    set g := hfa.mk f with hgdef
    have hfg : f =ᵐ[μ] g := hfa.ae_eq_mk
    have hgmeas : Measurable g := hfa.stronglyMeasurable_mk.measurable
    have hcomp : f ∘ π =ᵐ[ν] g ∘ π := by
      rw [← hνμ] at hfg
      exact ae_eq_comp hπm.aemeasurable hfg
    have h1 : ∀ᵐ y ∂ν, g (π y) = 0 := by
      filter_upwards [hcomp, h0] with y hy1 hy2
      simp only [Function.comp_apply, Pi.zero_apply] at hy1 hy2
      rw [← hy1, hy2]
    have h2 : ∀ᵐ x ∂μ, g x = 0 := by
      rw [← hνμ]
      exact (ae_map_iff hπm.aemeasurable (measurableSet_eq_fun hgmeas measurable_const)).mpr h1
    filter_upwards [hfg, h2] with x hx1 hx2
    rw [hx1, hx2]
    rfl
  exact hE (f ∘ π) ζ hgm hζ hgeig hgne p hp hpd

end

end GelfondSarnak.Morphic
