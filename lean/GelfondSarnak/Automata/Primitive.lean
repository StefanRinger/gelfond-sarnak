import GelfondSarnak.Automata.Expectation
import GelfondSarnak.Automata.ResidueStable
import GelfondSarnak.Automata.ProgressionMeans
import GelfondSarnak.Automata.MarkovConvergence

/-!
# Primitive automatic means on every progression

All inputs below refer to the transition graph and the actual output.
The proof constructs the residue product, its common positive transition
power, the uniform finite Markov limit, the arbitrary interval limit, and
the actual progression denominator.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace Automaton

noncomputable section
open Classical
open scoped BigOperators Topology
open Filter

variable {q : ℕ} {S : Type*} [Fintype S] (M : Automaton q S)

/-- Paper: b:aut-primitive-means. A primitive presentation has its
ordinary mean along every initial interval. All mixing data are derived
from its finite transition graph. -/
theorem PrimitivePresentation.prefix_mean (hM : M.PrimitivePresentation)
    (o : S → ℂ) :
    ∃ c : ℂ, Tendsto (prefixMean (M.msdOutput hM.base_ge_two o)) atTop (nhds c) := by
  letI : Nonempty S := ⟨M.initial⟩
  let B : ℝ := ∑ s : S, ‖o s‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ => norm_nonneg (o s)
  have ho : ∀ s : S, ‖o s‖ ≤ B := fun s =>
    Finset.single_le_sum (fun t _ => norm_nonneg (o t)) (Finset.mem_univ s)
  obtain ⟨b, hb, ε, hε, hminor⟩ := hM.digitKernel_minorization M
  have hqpos : 0 < q := by have := hM.base_ge_two; omega
  obtain ⟨c, hc⟩ := markov_primitive_uniform_convergence M.digitKernel
    (M.digitKernel_stochastic hqpos) b hb ε hε hminor o B ho
  refine ⟨c, tendsto_prefixMean_of_uniform_blocks
    (M.msdOutput hM.base_ge_two o) B hB (fun n => ho _) c ?_⟩
  intro δ hδ
  obtain ⟨n, hn⟩ := hc δ hδ
  refine ⟨q ^ n, pow_pos hqpos n, ?_⟩
  intro m
  exact M.complete_block_centered_bound hM.base_ge_two hM.zero_loop o c δ n
    (fun s => (hn n le_rfl s).le) m

/-- Paper: b:aut-primitive-means. Every primitive automatic output
has a mean on every fixed arithmetic progression, with the actual
progression count as denominator. The modulus need not be coprime to
the input base. -/
theorem PrimitivePresentation.progression_means (hM : M.PrimitivePresentation)
    (o : S → ℂ) (R : ℕ) (hR : 0 < R) (r : ZMod R) :
    HasProgressionMean (M.msdOutput hM.base_ge_two o) R r := by
  letI : NeZero R := ⟨hR.ne'⟩
  let P := (M.residueProduct R).reachablePart
  let out : {x : S × ZMod R // (M.residueProduct R).Reachable x} → ℂ :=
    fun x => if x.val.2 = r then o x.val.1 else 0
  have hP : P.PrimitivePresentation := M.residueProduct_reachablePart_primitive_general (R := R) hM
  obtain ⟨c, hc⟩ := hP.prefix_mean P out
  have hsequence : P.msdOutput hP.base_ge_two out =
      progressionRestricted (M.msdOutput hM.base_ge_two o) R r := by
    funext n
    unfold msdOutput progressionRestricted out
    have hstate := (M.residueProduct R).reachablePart_msdState_val hM.base_ge_two n
    rw [M.residueProduct_msdState hM.base_ge_two R n] at hstate
    change (if (P.msdState hP.base_ge_two n).val.2 = r then
      o (P.msdState hP.base_ge_two n).val.1 else 0) = _
    rw [hstate]
  refine ⟨c / (R : ℂ)⁻¹, progressionMean_tendsto_of_prefix
    (M.msdOutput hM.base_ge_two o) R r c ?_⟩
  simpa only [hsequence] using hc

end
end Automaton
end GelfondSarnak.Automata
