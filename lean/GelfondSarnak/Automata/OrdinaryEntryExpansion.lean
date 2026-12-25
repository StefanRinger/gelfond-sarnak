import GelfondSarnak.Automata.ComparisonProducts
import GelfondSarnak.Automata.CenteredEntry

/-!
# Removing only ordinary transition entries

An actual ordinary transition entry is zero or one. Its affine sign has
modulus exactly one. Expanding a specified finite set of these entries
introduces the expected powerset of signs with total absolute coefficient
mass one. Every retained factor stays in place throughout the identity.
In particular, this expansion never separates a centered retained table
into a difference of new window factors.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The unit-modulus affine sign of an ordinary zero-or-one entry. -/
def ordinaryRemovalSign (entry : ℂ) : ℂ := 2 * entry - 1

/-- The common coefficient of every term in the removable-entry expansion. -/
def ordinaryRemovalCoefficient (r : ℕ) : ℂ := ((2 : ℂ)⁻¹) ^ r

/-- The product of precisely the selected removable signs. -/
def ordinaryRemovalTerm {I : Type*} (entry : I → ℂ) (active : Finset I) : ℂ :=
  ∏ i ∈ active, ordinaryRemovalSign (entry i)

/-- Paper: b:aut-comparison. The removable sign of each
original zero-or-one transition entry has modulus exactly one. -/
theorem norm_ordinaryRemovalSign {entry : ℂ} (hentry : entry = 0 ∨ entry = 1) :
    ‖ordinaryRemovalSign entry‖ = 1 := by
  rcases hentry with rfl | rfl <;> norm_num [ordinaryRemovalSign]

/-- Paper: b:aut-comparison. The common expansion coefficient
has exactly the reciprocal power-of-two absolute value. -/
theorem norm_ordinaryRemovalCoefficient (r : ℕ) :
    ‖ordinaryRemovalCoefficient r‖ = ((2 : ℝ) ^ r)⁻¹ := by
  unfold ordinaryRemovalCoefficient
  rw [norm_pow, norm_inv]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo, inv_pow]

/-- Paper: b:aut-comparison. Expanding the prescribed ordinary
entries introduces exactly one subset choice per removable original label. -/
theorem prod_ordinaryRemoval_expansion {I : Type*} (entry : I → ℂ)
    (removable : Finset I) :
    (∏ i ∈ removable, entry i) =
      ∑ active ∈ removable.powerset,
        ordinaryRemovalCoefficient removable.card * ordinaryRemovalTerm entry active := by
  have hentry (i : I) : entry i = (2 : ℂ)⁻¹ * (1 + ordinaryRemovalSign (entry i)) := by
    unfold ordinaryRemovalSign
    ring
  calc
    _ = ∏ i ∈ removable, (2 : ℂ)⁻¹ * (1 + ordinaryRemovalSign (entry i)) :=
      Finset.prod_congr rfl fun i _ => hentry i
    _ = ordinaryRemovalCoefficient removable.card *
        ∑ active ∈ removable.powerset, ordinaryRemovalTerm entry active := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_one_add]
      rfl
    _ = _ := by rw [Finset.mul_sum]

/-- Paper: b:aut-comparison. The removable expansion has
exactly two to the number of original removable labels many terms. -/
theorem card_ordinaryRemovalTerms {I : Type*} (removable : Finset I) :
    removable.powerset.card = 2 ^ removable.card := Finset.card_powerset removable

/-- Paper: b:aut-comparison. All removable-entry coefficients
have total absolute mass one, independently of the original cell values. -/
theorem ordinaryRemovalCoefficient_absolute_mass {I : Type*} (removable : Finset I) :
    (∑ _active ∈ removable.powerset,
      ‖ordinaryRemovalCoefficient removable.card‖) = 1 := by
  rw [norm_ordinaryRemovalCoefficient]
  simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))

/-- Paper: b:aut-comparison. Every removable sign product
retains the unit bound on the same original labels. -/
theorem norm_ordinaryRemovalTerm_le_one {I : Type*} (entry : I → ℂ)
    (hentry : ∀ i, entry i = 0 ∨ entry i = 1) (active : Finset I) :
    ‖ordinaryRemovalTerm entry active‖ ≤ 1 := by
  rw [ordinaryRemovalTerm, norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    (fun i _ => le_of_eq (norm_ordinaryRemovalSign (hentry i)))

/-- Paper: b:aut-comparison. Every retained ordinary or
centered factor remains literally unchanged while only the prescribed
ordinary removable entries are expanded. -/
theorem retained_mul_ordinaryRemoval_expansion {I : Type*} (retained : ℂ)
    (entry : I → ℂ) (removable : Finset I) :
    retained * (∏ i ∈ removable, entry i) =
      ∑ active ∈ removable.powerset,
        ordinaryRemovalCoefficient removable.card *
          (retained * ordinaryRemovalTerm entry active) := by
  rw [prod_ordinaryRemoval_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro active _
  ring

/-- Paper: b:aut-comparison. The retained product and each
removable sign product together still obey the original unit bound. -/
theorem norm_retained_mul_ordinaryRemovalTerm_le_one {I : Type*} (retained : ℂ)
    (hretained : ‖retained‖ ≤ 1) (entry : I → ℂ)
    (hentry : ∀ i, entry i = 0 ∨ entry i = 1) (active : Finset I) :
    ‖retained * ordinaryRemovalTerm entry active‖ ≤ 1 := by
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul hretained
    (norm_ordinaryRemovalTerm_le_one entry hentry active) (norm_nonneg _) zero_le_one

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper: b:aut-comparison. The original combined image/state
entry is literally zero or one; centering the terminal row never changes it. -/
theorem ordinaryWindowEntry_zero_or_one (incoming outgoing : ImageState (S := S))
    (word : List (Fin q)) :
    M.ordinaryWindowEntry incoming outgoing word = 0 ∨
      M.ordinaryWindowEntry incoming outgoing word = 1 := by
  rw [M.ordinaryWindowEntry_eq_indicator]
  split_ifs <;> simp

/-- Paper: b:aut-comparison. The actual removable transition
sign has unit modulus, including when a balanced terminal row is used. -/
theorem norm_ordinaryWindowEntry_removalSign (incoming outgoing : ImageState (S := S))
    (word : List (Fin q)) :
    ‖ordinaryRemovalSign (M.ordinaryWindowEntry incoming outgoing word)‖ = 1 :=
  norm_ordinaryRemovalSign (M.ordinaryWindowEntry_zero_or_one incoming outgoing word)

end Automaton
end
end GelfondSarnak.Automata
