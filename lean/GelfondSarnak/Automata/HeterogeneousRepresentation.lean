import GelfondSarnak.Automata.NormalCenteredRepresentation
import GelfondSarnak.Automata.SimultaneousKernelIsolation

/-!
# The actual unitary representation for heterogeneous machines

Every machine retains its own frame base and transition group. The
complete finite state set is their dependent product over cube vertices.
The isolated main carry kernel acts only on the single full main vertex.
Its explicit centered subspace has a strict block gap for the actual
distinct numerical control choices and common outgoing data.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- A subgroup supported only at one coordinate of the main factor. -/
def supportedMainKernel {I G H : Type*} [Group G] [Group H]
    (K : Subgroup G) (i : I) : Subgroup ((I → G) × H) where
  carrier := {g | ∃ k ∈ K, g = (Pi.mulSingle i k, 1)}
  one_mem' := ⟨1, K.one_mem, by simp only [Pi.mulSingle_one]; rfl⟩
  mul_mem' := by
    rintro g h ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
    exact ⟨k * l, K.mul_mem hk hl, by simp [Pi.mulSingle_mul]⟩
  inv_mem' := by
    rintro g ⟨k, hk, rfl⟩
    exact ⟨k⁻¹, K.inv_mem hk, by simp [Pi.mulSingle_inv]⟩

/-- Paper: b:finite-window. A normal carry kernel remains normal
when supported at one coordinate and trivial on all foreign factors. -/
instance supportedMainKernel_normal {I G H : Type*} [Group G] [Group H]
    (K : Subgroup G) [K.Normal] (i : I) : (supportedMainKernel (H := H) K i).Normal where
  conj_mem := by
    rintro n ⟨k, hk, rfl⟩ g
    refine ⟨g.1 i * k * (g.1 i)⁻¹, (inferInstance : K.Normal).conj_mem k hk (g.1 i), ?_⟩
    apply Prod.ext
    · funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Pi.mulSingle_eq_of_ne hji]
    · simp

/-- Paper: b:finite-window. Main-supported kernel isolation is
exactly inclusion of the supported normal subgroup in the full actual
left-quotient closure. -/
theorem supportedMainKernel_le_choice_group {I C G H : Type*} [Group G] [Group H]
    (K : Subgroup G) (i : I) (action : C → (I → G) × H)
    (hisolated : ∀ k ∈ K, Pi.mulSingle i k ∈ mainChoiceComparisonGroup action) :
    supportedMainKernel K i ≤ choiceComparisonGroup action := by
  rintro g ⟨k, hk, rfl⟩
  exact hisolated k hk

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- The actual main and foreign transition arrays at all cube vertices. -/
abbrev FramedControlGroup (a : ℕ) :=
  (CubeVertex a → F.transitionGroup) × ((o : O) → CubeVertex a → (Ff o).transitionGroup)

/-- The actual heterogeneous product of frame-base state coordinates. -/
abbrev FramedControlStates (a : ℕ) :=
  (CubeVertex a → F.base) × ((o : O) → CubeVertex a → (Ff o).base)

/-- The literal coordinate permutation of the heterogeneous product state set. -/
def framedControlActionHom (a : ℕ) :
    F.FramedControlGroup Ff a →* Equiv.Perm (F.FramedControlStates Ff a) where
  toFun g := Equiv.prodCongr
    (Equiv.piCongrRight fun vertex => (g.1 vertex).val)
    (Equiv.piCongrRight fun o => Equiv.piCongrRight fun vertex => (g.2 o vertex).val)
  map_one' := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · funext vertex; rfl
    · funext o vertex; rfl
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · funext vertex; rfl
    · funext o vertex; rfl

variable [Fintype O]

/-- The actual finite-dimensional unitary representation of the arrays. -/
def framedControlL2 (a : ℕ) : F.FramedControlGroup Ff a →*
    (EuclideanSpace ℂ (F.FramedControlStates Ff a) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (F.FramedControlStates Ff a)) :=
  permutationL2Hom.comp (F.framedControlActionHom Ff a)

/-- The supported main carry kernel used by the original window argument. -/
def framedControlKernel (hq : 2 ≤ q) (a : ℕ) : Subgroup (F.FramedControlGroup Ff a) :=
  supportedMainKernel (F.carryKernel hq) (Finset.univ : CubeVertex a)

instance framedControlKernel_normal (hq : 2 ≤ q) (a : ℕ) :
    (F.framedControlKernel Ff hq a).Normal := inferInstanceAs
      (supportedMainKernel (H := (o : O) → CubeVertex a → (Ff o).transitionGroup)
        (F.carryKernel hq) (Finset.univ : CubeVertex a)).Normal

/-- The actual centered product-state Hilbert space for these machines. -/
abbrev FramedCenteredSpace (hq : 2 ≤ q) (a : ℕ) :=
  normalCenteredSpace (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)

namespace ControlGeometry

variable {F} {a : ℕ} {epsilon : ℝ} (geometry : F.ControlGeometry a epsilon)

/-- Paper: b:finite-window. On the actual heterogeneous product
state space, the actual distinct numerical control choices contract
every backward row with common outgoing data. The representation and
the kernel-isolation premise are fully constructed here; the common
outgoing-data premise is the preceding literal-family theorem. -/
theorem heterogeneous_control_block_strict_gap {T : Type*}
    (hq : 2 ≤ q) (ha : 1 ≤ a) (hepsilon : 0 < epsilon)
    (b m L : ℕ) (hLm : L ≤ m) (delta : ℝ) (hdelta : 0 < delta)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hscale : epsilon * (q ^ L : ℕ) ≤ delta)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (incoming : CubeVertex a → Image (M := M))
    (incomingf : (o : O) → CubeVertex a → Image (M := Mf o))
    (offset : O → Fin (q ^ b)) (carry : CubeVertex a → Fin (a + 2))
    (carryf : O → CubeVertex a → Fin (a + 2))
    (hgood : ∀ o test,
      (geometry.originalTests hq b m L delta geometry.middleBudget hblock test).Good
        (by omega) (Ff o).resetDigits (offset o))
    (outgoing : CarryInput a (q ^ b) → T) (target : T)
    (hout : ∀ choice ∈ distinctBlockChoices
      (geometry.canonicalControlFamily hq ha b m L delta geometry.middleBudget hblock).choice,
        outgoing choice = target) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ (row : T → F.FramedCenteredSpace Ff hq a) (B : ℝ), 0 ≤ B →
        (∀ t, ‖row t‖ ≤ B) →
          ‖blockRowAverage (fun choice =>
            normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
              (geometry.numericalControlActions Ff hq b incoming incomingf offset carry carryf choice))
              outgoing row‖ ≤ c * B := by
  let data := geometry.canonicalControlFamily hq ha b m L delta geometry.middleBudget hblock
  have hP : (distinctBlockChoices data.choice).Nonempty := by
    let chosen : geometry.Choice := Sum.inr (⟨0, by omega⟩, 1, false, false)
    exact ⟨_, (mem_distinctBlockChoices _ _).mpr ⟨chosen, rfl⟩⟩
  apply normal_centered_block_strict_gap (F.framedControlL2 Ff a)
    (F.framedControlKernel Ff hq a)
    (geometry.numericalControlActions Ff hq b incoming incomingf offset carry carryf)
    outgoing (distinctBlockChoices data.choice) hP target hout
  apply supportedMainKernel_le_choice_group
  intro k hk
  convert geometry.carryKernel_mem_distinct_choice_group Ff hq ha hepsilon b m L hLm delta hdelta
    hblock hscale hpadding incoming incomingf offset carry carryf hgood hk using 1
  funext j
  by_cases hj : j = Finset.univ <;> simp [hj]

end ControlGeometry
end ResetFrame
end
end GelfondSarnak.Automata
