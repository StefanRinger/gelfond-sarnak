import GelfondSarnak.GRH.NonunitArithmetic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exact division of progression prefixes

The multiplication map is a genuine bijection of finite sets. Its cutoff
is explicit, including short prefixes and the class of zero residues.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. The exact prefix cutoff after factoring
a positive divisor; no endpoint is rounded away. -/
theorem divisor_prefix_cutoff_iff {divisor N m : ℕ} (hdivisor : 0 < divisor)
    (hN : 0 < N) : m < (N - 1) / divisor + 1 ↔ divisor * m < N := by
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hdivisor]
  rw [Nat.mul_comm m divisor]
  omega

/-- Paper: a:grh-progression. Dividing a positive prefix cannot
increase its number of possible indices. -/
theorem divisor_prefix_cutoff_le {divisor N : ℕ} (hN : 0 < N) :
    (N - 1) / divisor + 1 ≤ N := by
  have h := Nat.div_le_self (N - 1) divisor
  omega

/-- Paper: a:grh-progression. Exact finite reindexing after a fixed
divisor has been proved to divide every admissible original index. -/
theorem sum_prefix_divisor (coefficients : ℕ → ℂ) (predicate : ℕ → Prop)
    {divisor N : ℕ} (hdivisor : 0 < divisor) (hN : 0 < N)
    (hdivides : ∀ n : ℕ, n < N → predicate n → divisor ∣ n) :
    (∑ n ∈ (Finset.range N).filter predicate, coefficients n) =
      ∑ m ∈ (Finset.range ((N - 1) / divisor + 1)).filter
        (fun m => predicate (divisor * m)), coefficients (divisor * m) := by
  apply Finset.sum_bij (fun n _ => n / divisor)
  · intro n hn
    obtain ⟨hnN, hpredicate⟩ := Finset.mem_filter.mp hn
    have hnlt : n < N := Finset.mem_range.mp hnN
    have hcancel := Nat.mul_div_cancel' (hdivides n hnlt hpredicate)
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      apply (divisor_prefix_cutoff_iff hdivisor hN).mpr
      simpa only [hcancel] using hnlt
    · simpa only [hcancel] using hpredicate
  · intro n hn m hm heq
    obtain ⟨hnN, hpn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hmN, hpm⟩ := Finset.mem_filter.mp hm
    calc
      n = divisor * (n / divisor) := (Nat.mul_div_cancel' (hdivides n (Finset.mem_range.mp hnN) hpn)).symm
      _ = divisor * (m / divisor) := congrArg (fun k : ℕ => divisor * k) heq
      _ = m := Nat.mul_div_cancel' (hdivides m (Finset.mem_range.mp hmN) hpm)
  · intro m hm
    obtain ⟨hmN, hpm⟩ := Finset.mem_filter.mp hm
    refine ⟨divisor * m, Finset.mem_filter.mpr ⟨?_, hpm⟩, ?_⟩
    · exact Finset.mem_range.mpr ((divisor_prefix_cutoff_iff hdivisor hN).mp
        (Finset.mem_range.mp hmN))
    · exact Nat.mul_div_cancel_left m hdivisor
  · intro n hn
    obtain ⟨hnN, hpn⟩ := Finset.mem_filter.mp hn
    rw [Nat.mul_div_cancel' (hdivides n (Finset.mem_range.mp hnN) hpn)]

/-- Paper: a:grh-progression. Cancelling a common divisor gives the
exact reduced progression modulus and residue. -/
theorem multiplied_residue_iff {divisor modulus residue m : ℕ}
    (hdivisor : divisor ≠ 0) (hmodulus : divisor ∣ modulus) (hresidue : divisor ∣ residue) :
    ((divisor * m : ℕ) : ZMod modulus) = (residue : ZMod modulus) ↔
      (m : ZMod (modulus / divisor)) = ((residue / divisor : ℕ) : ZMod (modulus / divisor)) := by
  simp only [ZMod.natCast_eq_natCast_iff]
  simpa only [Nat.mul_div_cancel' hmodulus, Nat.mul_div_cancel' hresidue] using
    (Nat.ModEq.mul_left_cancel_iff' (a := m) (b := residue / divisor)
      (c := divisor) (m := modulus / divisor) hdivisor)

/-- Paper: a:grh-progression. After dividing a residue and its
modulus by their gcd, the reduced class is a unit. -/
theorem reduced_residue_isUnit {modulus : ℕ} (hmodulus : 0 < modulus) (residue : ℕ) :
    IsUnit (((residue / Nat.gcd residue modulus : ℕ) :
      ZMod (modulus / Nat.gcd residue modulus))) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right residue hmodulus)

end

end GelfondSarnak.GRH
