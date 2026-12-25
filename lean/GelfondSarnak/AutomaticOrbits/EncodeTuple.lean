import GelfondSarnak.AutomaticOrbits.OrbitIntConv
import GelfondSarnak.PisotNumeration.CFOrbDensity

/-!
# Faithfulness of the scalar encoding of a tuple

Paper, §`b:automatic-statements` (encoding of the tuple `a = (a_1, …, a_t)` used in the Lean
statements): for an encoding `ι` injective on the finite joint alphabet, `x ↦ ι ∘ x` is a
homeomorphism of the tuple orbit closure onto the orbit closure of `ι ∘ a`. Proof: the joint
alphabet `A` is finite, so `ι` is continuous on `A`, the tuple orbit closure is compact and
contained in `A^ℕ`, the map is injective there and its image is compact and contains every shift
of `ι ∘ a`; a continuous bijection from a compact space onto a Hausdorff space is a
homeomorphism.

* `autTupleEncoding_holds : AutTupleEncodingStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration OrbitIntConv

/-- Paper: §`b:automatic-statements`, faithfulness of the encoding. -/
theorem autTupleEncoding_holds : AutTupleEncodingStatement := by
  intro t pres ι hinj
  set τ := tupleSeq pres with hτ
  set A := Set.range τ with hA
  have hfin : A.Finite := tupleSeq_range_finite pres
  set K := tupleOrbClosure τ with hK
  set a : ℕ → ℂ := fun n => ι (τ n) with ha
  set Φ : (ℕ → Fin t → ℂ) → (ℕ → ℂ) := fun x i => ι (x i) with hΦ
  -- points of the closure take values in `A`
  have hval : ∀ x ∈ K, ∀ i, x i ∈ A := by
    intro x hx i
    obtain ⟨b, hb⟩ := tuple_prefix hfin hx (i + 1)
    exact ⟨b + i, (hb i (by omega)).symm⟩
  have hcont : ContinuousOn Φ K := by
    apply continuousOn_pi.2
    intro i
    exact (hfin.continuousOn ι).comp (continuous_apply i).continuousOn (fun x hx => hval x hx i)
  have hKc : IsCompact K := by
    have hP : IsCompact (Set.pi Set.univ fun _ : ℕ => A) :=
      isCompact_univ_pi fun _ => hfin.isCompact
    exact hP.of_isClosed_subset isClosed_closure fun x hx i _ => hval x hx i
  have hrange : Φ '' Set.range (fun b : ℕ => fun i : ℕ => τ (b + i)) =
      Set.range fun b : ℕ => cfOrbShift b a := by
    ext y
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨_, ⟨b, rfl⟩, rfl⟩
  have hmaps : Set.MapsTo Φ K (cfOrbClosure a) := by
    intro x hx
    have := hcont.image_closure ⟨x, hx, rfl⟩
    rw [hrange] at this
    exact this
  have hsurj : Set.SurjOn Φ K (cfOrbClosure a) := by
    have himc : IsClosed (Φ '' K) := (hKc.image_of_continuousOn hcont).isClosed
    have hsub : Set.range (fun b : ℕ => cfOrbShift b a) ⊆ Φ '' K := by
      rw [← hrange]
      exact Set.image_mono subset_closure
    exact closure_minimal hsub himc
  have hinjK : Set.InjOn Φ K := by
    intro x hx y hy hxy
    funext i
    have h := congrFun hxy i
    exact hinj (hval x hx i) (hval y hy i) h
  -- the homeomorphism
  let f : K → cfOrbClosure a := fun x => ⟨Φ x, hmaps x.2⟩
  have hfc : Continuous f :=
    (continuousOn_iff_continuous_restrict.mp hcont).subtype_mk _
  have hfbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinjK x.2 y.2 (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨x, hx, hxy⟩ := hsurj y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hfc' : Continuous (Equiv.ofBijective f hfbij) := hfc
  refine ⟨hfc'.homeoOfEquivCompactToT2, ?_⟩
  intro x
  rfl

end GelfondSarnak.AutomaticOrbits
