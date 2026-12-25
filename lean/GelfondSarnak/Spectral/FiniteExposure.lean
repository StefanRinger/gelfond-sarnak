import GelfondSarnak.Spectral.ExposedFourierCoefficients
import GelfondSarnak.Spectral.IntegerFrequencySeparation

/-!
# Exposing finite frequency sets

A small integral separating perturbation preserves every strict order
of a prescribed additive functional and removes all ties on a finite
set. This supplies simultaneous exposing functionals for the original
polynomials, while retaining a previously chosen exposed frequency.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Topology
open Filter

/-- Paper: e:scalar, exposed-vertex step. An original frequency
is exposed by some real additive functional on the integral lattice. -/
def IsFrequencyVertex {d : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin d → ℤ) : Prop :=
  ∃ ell : (Fin d → ℤ) →+ ℝ, IsExposedFrequency S ell k

/-- Paper: e:scalar, exposed-vertex step. An arbitrarily small
separating perturbation can preserve all strict comparisons of an
original exposing functional on one prescribed finite frequency set. -/
theorem exists_frequency_exposing_refinement {d : ℕ}
    (S : Finset (Fin d → ℤ)) (ell₀ : (Fin d → ℤ) →+ ℝ) :
    ∃ ell : (Fin d → ℤ) →+ ℝ,
      Set.InjOn ell (↑S : Set _) ∧
      ∀ a ∈ S, ∀ b ∈ S, ell₀ a < ell₀ b → ell a < ell b := by
  classical
  obtain ⟨v, hv⟩ := exists_integer_frequency_separator S
  let integerEll : (Fin d → ℤ) →+ ℤ :=
    { toFun := fun k => ∑ i, k i * v i
      map_zero' := by simp
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib] }
  let ell₁ : (Fin d → ℤ) →+ ℝ := (Int.castAddHom ℝ).comp integerEll
  have hinj : Set.InjOn ell₁ (↑S : Set _) := by
    intro a ha b hb he
    apply hv ha hb
    change ((∑ i, a i * v i : ℤ) : ℝ) = ((∑ i, b i * v i : ℤ) : ℝ) at he
    exact_mod_cast he
  have hevent : ∀ᶠ t : ℝ in 𝓝 0,
      ∀ a ∈ S, ∀ b ∈ S, ell₀ a < ell₀ b →
        ell₀ a + t * ell₁ a < ell₀ b + t * ell₁ b := by
    apply (Finset.eventually_all S).mpr
    intro a ha
    apply (Finset.eventually_all S).mpr
    intro b hb
    by_cases hab : ell₀ a < ell₀ b
    · have ht := (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_lt
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
        (show ell₀ a + (0 : ℝ) * ell₁ a < ell₀ b + 0 * ell₁ b by simpa using hab)
      exact ht.mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ h => (hab h).elim)
  have hevent' : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ a ∈ S, ∀ b ∈ S, ell₀ a < ell₀ b →
        ell₀ a + t * ell₁ a < ell₀ b + t * ell₁ b :=
    hevent.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hcomp⟩ := (hpos.and hevent').exists
  have htpos : 0 < t := ht
  refine ⟨ell₀ + t • ell₁, ?_, ?_⟩
  · intro a ha b hb he
    change ell₀ a + t * ell₁ a = ell₀ b + t * ell₁ b at he
    by_cases hab : ell₀ a = ell₀ b
    · apply hinj ha hb
      nlinarith
    · obtain hab | hba := lt_or_gt_of_ne hab
      · exact ((ne_of_lt (hcomp a ha b hb hab)) he).elim
      · exact ((ne_of_lt (hcomp b hb a ha hba)) he.symm).elim
  · intro a ha b hb hab
    exact hcomp a ha b hb hab

/-- Paper: e:scalar, exposed-vertex step. An injective functional
on a nonempty finite original support exposes its unique maximum. -/
theorem exists_exposed_frequency_of_injOn {d : ℕ}
    (S : Finset (Fin d → ℤ)) (hS : S.Nonempty)
    (ell : (Fin d → ℤ) →+ ℝ) (hinj : Set.InjOn ell (↑S : Set _)) :
    ∃ k, IsExposedFrequency S ell k := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image S ell hS
  refine ⟨k, hk, fun a ha => ⟨hmax a ha, ?_⟩⟩
  intro hrev
  exact hinj ha hk (le_antisymm (hmax a ha) hrev)

/-- Paper: e:scalar, exposed-vertex step. Every nonempty finite
original support has an exposed frequency. -/
theorem exists_frequency_vertex {d : ℕ}
    (S : Finset (Fin d → ℤ)) (hS : S.Nonempty) :
    ∃ k, IsFrequencyVertex S k := by
  obtain ⟨ell, hinj, _⟩ := exists_frequency_exposing_refinement S 0
  obtain ⟨k, hk⟩ := exists_exposed_frequency_of_injOn S hS ell hinj
  exact ⟨k, ell, hk⟩

/-- Paper: e:scalar, exposed-vertex step. A refinement preserving
all strict comparisons retains every previously exposed frequency on
any subset of the common finite set. -/
theorem isExposedFrequency_of_refinement {d : ℕ}
    (S T : Finset (Fin d → ℤ)) (hTS : T ⊆ S)
    (ell₀ ell : (Fin d → ℤ) →+ ℝ)
    (href : ∀ a ∈ S, ∀ b ∈ S, ell₀ a < ell₀ b → ell a < ell b)
    (k : Fin d → ℤ) (hk : IsExposedFrequency T ell₀ k) :
    IsExposedFrequency T ell k := by
  refine ⟨hk.1, ?_⟩
  intro a ha
  by_cases he : a = k
  · subst a
    exact ⟨le_rfl, fun _ => rfl⟩
  · have hlt : ell₀ a < ell₀ k :=
      lt_of_le_of_ne (hk.2 a ha).1 (fun h => he ((hk.2 a ha).2 h.ge))
    have hlt' := href a (hTS ha) k (hTS hk.1) hlt
    exact ⟨hlt'.le, fun h => ((not_le_of_gt hlt') h).elim⟩

/-- Paper: e:scalar, exposed-vertex step. Among the exposed
frequencies of an original nonzero polynomial, one has maximal
coefficient norm; its coefficient is strictly nonzero. -/
theorem exists_maximal_exposed_coefficient {d : ℕ}
    (S : Finset (Fin d → ℤ)) (hS : S.Nonempty)
    (c : (Fin d → ℤ) → ℂ) (hc : ∀ k ∈ S, c k ≠ 0) :
    ∃ k, IsFrequencyVertex S k ∧ 0 < ‖c k‖ ∧
      ∀ j, IsFrequencyVertex S j → ‖c j‖ ≤ ‖c k‖ := by
  classical
  let V := S.filter (IsFrequencyVertex S)
  have hV : V.Nonempty := by
    obtain ⟨k, ell, hk⟩ := exists_frequency_vertex S hS
    exact ⟨k, Finset.mem_filter.mpr ⟨hk.1, ell, hk⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image V (fun k => ‖c k‖) hV
  have hk' := Finset.mem_filter.mp hk
  refine ⟨k, hk'.2, norm_pos_iff.mpr (hc k hk'.1), ?_⟩
  intro j hj
  obtain ⟨ell, hjell⟩ := hj
  exact hmax j (Finset.mem_filter.mpr ⟨hjell.1, ell, hjell⟩)

end GelfondSarnak.Spectral
