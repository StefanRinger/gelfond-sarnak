import GelfondSarnak.Automata.PadicInterpolation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting highly divisible polynomial values

The interpolation obstruction bounds the number of occupied residue
classes. An explicit quotient coordinate then counts representatives in
a finite interval, with the endpoint error retained.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

open scoped Classical

/-- Residue classes which contain an integer whose polynomial value is
divisible by the specified prime power. -/
def PrimePowerRootClass (polynomial : Polynomial ℤ) (prime height precision : ℕ)
    (residue : ZMod (prime ^ precision)) : Prop :=
  ∃ input : ℤ, (input : ZMod (prime ^ precision)) = residue ∧
    (prime : ℤ) ^ height ∣ polynomial.eval input

/-- Paper: thm:automatic-prime. Under the exact interpolation
threshold, at most `degree` residue classes can contain highly divisible
values of the integer polynomial. -/
theorem prime_power_root_classes_card_le (polynomial : Polynomial ℤ)
    (prime height precision : ℕ) (hprime : prime.Prime) (hprecision : 1 ≤ precision)
    (hthreshold : (prime : ℚ) ^ (-(height : ℤ)) /
        ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ polynomial.natDegree <
      padicNorm prime (polynomial.leadingCoeff : ℚ)) :
    Nat.card {r : ZMod (prime ^ precision) //
      PrimePowerRootClass polynomial prime height precision r} ≤ polynomial.natDegree := by
  letI : NeZero (prime ^ precision) := ⟨pow_ne_zero _ hprime.ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  by_contra hcount
  have hcard : Fintype.card (Fin (polynomial.natDegree + 1)) ≤
      Fintype.card {r : ZMod (prime ^ precision) //
        PrimePowerRootClass polynomial prime height precision r} := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le hcard
  let point : Fin (polynomial.natDegree + 1) → ℤ :=
    fun i => Classical.choose (index i).2
  have hpoint (i : Fin (polynomial.natDegree + 1)) :
      (point i : ZMod (prime ^ precision)) = (index i).1 ∧
        (prime : ℤ) ^ height ∣ polynomial.eval (point i) :=
    Classical.choose_spec (index i).2
  have hinjective : Function.Injective point := by
    intro i j hij
    apply index.injective
    apply Subtype.ext
    rw [← (hpoint i).1, ← (hpoint j).1, hij]
  let nodes : Finset ℤ := Finset.univ.image point
  have hnodes : nodes.card = polynomial.natDegree + 1 := by
    simp only [nodes, Finset.card_image_of_injective _ hinjective, Finset.card_univ,
      Fintype.card_fin]
  have hroots : ∀ x ∈ nodes, (prime : ℤ) ^ height ∣ polynomial.eval x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hpoint i).2
  have hseparated : ∀ x ∈ nodes, ∀ y ∈ nodes, y ≠ x →
      ¬ (prime : ℤ) ^ precision ∣ x - y := by
    intro x hx y hy hxy hdivides
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hcast : (point i : ZMod (prime ^ precision)) =
        (point j : ZMod (prime ^ precision)) := by
      apply sub_eq_zero.mp
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd
        (point i - point j) (prime ^ precision)).mpr
        (by simpa only [Nat.cast_pow] using hdivides)
      simpa only [Int.cast_sub] using hz
    have hij : index i = index j := by
      apply Subtype.ext
      exact (hpoint i).1.symm.trans (hcast.trans (hpoint j).1)
    exact hxy (congrArg point (index.injective hij)).symm
  have hbound := prime_power_root_interpolation_obstruction polynomial prime height precision
    hprime hprecision nodes hnodes hroots hseparated
  exact (not_lt_of_ge hbound) hthreshold

/-- Paper: thm:automatic-prime. The residue class and a bounded
quotient give a finite interval count, including the endpoint error. -/
theorem prime_power_root_interval_card_le (polynomial : Polynomial ℤ)
    (prime height precision length : ℕ) (hprime : prime.Prime) (hprecision : 1 ≤ precision)
    (hthreshold : (prime : ℚ) ^ (-(height : ℤ)) /
        ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ polynomial.natDegree <
      padicNorm prime (polynomial.leadingCoeff : ℚ)) :
    Fintype.card {n : Fin length // (prime : ℤ) ^ height ∣ polynomial.eval (n.val : ℤ)} ≤
      polynomial.natDegree * (length / prime ^ precision + 1) := by
  letI : NeZero (prime ^ precision) := ⟨pow_ne_zero _ hprime.ne_zero⟩
  let rootClasses := {r : ZMod (prime ^ precision) //
    PrimePowerRootClass polynomial prime height precision r}
  let e : {n : Fin length // (prime : ℤ) ^ height ∣ polynomial.eval (n.val : ℤ)} →
      rootClasses × Fin (length / prime ^ precision + 1) :=
    fun n => (⟨(n.1.val : ZMod (prime ^ precision)),
        ⟨(n.1.val : ℤ), by simp, n.2⟩⟩,
      ⟨n.1.val / prime ^ precision, by
        have h : n.1.val / prime ^ precision ≤ length / prime ^ precision :=
          Nat.div_le_div_right (Nat.le_of_lt n.1.isLt)
        omega⟩)
  have hinjective : Function.Injective e := by
    intro x y hxy
    have hr := congrArg (fun z : rootClasses × Fin (length / prime ^ precision + 1) => z.1.1) hxy
    have hq := congrArg (fun z : rootClasses × Fin (length / prime ^ precision + 1) => z.2.val) hxy
    change (x.1.val : ZMod (prime ^ precision)) =
      (y.1.val : ZMod (prime ^ precision)) at hr
    change x.1.val / prime ^ precision = y.1.val / prime ^ precision at hq
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hr
    have hx := Nat.mod_add_div x.1.val (prime ^ precision)
    have hy := Nat.mod_add_div y.1.val (prime ^ precision)
    rw [hmod, hq] at hx
    apply Subtype.ext
    apply Fin.ext
    omega
  have hcount := Fintype.card_le_of_injective e hinjective
  rw [Fintype.card_prod, Fintype.card_fin] at hcount
  have hclasses : Fintype.card rootClasses ≤ polynomial.natDegree := by
    simpa only [rootClasses, Nat.card_eq_fintype_card] using
      prime_power_root_classes_card_le polynomial prime height precision hprime hprecision hthreshold
  exact hcount.trans (Nat.mul_le_mul_right _ hclasses)

end

end GelfondSarnak.Automata
