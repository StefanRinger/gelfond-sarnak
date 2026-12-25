import GelfondSarnak.Automata.PolynomialReset
import GelfondSarnak.Automata.AffineReset

/-!
# Finite polynomial fibres with good derivatives

The low and high input digits form a finite auxiliary coordinate. Together
with the polynomial residue they determine every derivative-good input.
Consequently a bad target set has at most `q^(2*h)` preimages per target,
apart from the explicitly counted bad derivative inputs.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

open scoped Classical

/-- The actual reduction of an integer polynomial modulo the specified modulus. -/
def polynomialResidue (polynomial : Polynomial ℤ) (modulus : ℕ)
    (input : Fin modulus) : ZMod modulus :=
  (polynomial.map (Int.castRingHom (ZMod modulus))).eval (input.val : ZMod modulus)

/-- Paper: thm:automatic-prime. Polynomial reduction agrees with
integer evaluation followed by reduction. -/
theorem polynomialResidue_eq_intCast (polynomial : Polynomial ℤ) (modulus : ℕ)
    (input : Fin modulus) :
    polynomialResidue polynomial modulus input =
      (↑(polynomial.eval (input.val : ℤ)) : ZMod modulus) := by
  simpa only [polynomialResidue, Int.coe_castRingHom, Int.cast_natCast] using
    Polynomial.eval_map_apply (p := polynomial) (f := Int.castRingHom (ZMod modulus))
      (input.val : ℤ)

/-- The low `height` digits and the high `height` digits of an input. -/
def polynomialLowHigh (base height length : ℕ) (hbase : 0 < base)
    (hlength : height ≤ length) (input : Fin (base ^ length)) :
    Fin (base ^ height) × Fin (base ^ height) :=
  (⟨input.val % base ^ height, Nat.mod_lt _ (pow_pos hbase _)⟩,
   ⟨input.val / base ^ (length - height), by
      apply (Nat.div_lt_iff_lt_mul (pow_pos hbase _)).mpr
      calc
        _ < base ^ length := input.isLt
        _ = base ^ height * base ^ (length - height) := by
          rw [← pow_add, Nat.add_sub_of_le hlength]⟩)

/-- Paper: thm:automatic-prime. The polynomial value together with
the two endpoint digit blocks determines every good-derivative input. -/
theorem polynomial_residue_lowHigh_injective (polynomial : Polynomial ℤ)
    (base height length : ℕ) (hbase : 0 < base) (hlength : height ≤ length) :
    Function.Injective (fun input :
        {n : Fin (base ^ length) // HasGoodDerivative polynomial base height (n.val : ℤ)} =>
      (polynomialResidue polynomial (base ^ length) input.1,
        polynomialLowHigh base height length hbase hlength input.1)) := by
  intro x y hxy
  have houtput := congrArg (fun z : ZMod (base ^ length) ×
      (Fin (base ^ height) × Fin (base ^ height)) => z.1) hxy
  have hlow := congrArg (fun z : ZMod (base ^ length) ×
      (Fin (base ^ height) × Fin (base ^ height)) => z.2.1.val) hxy
  have hhigh := congrArg (fun z : ZMod (base ^ length) ×
      (Fin (base ^ height) × Fin (base ^ height)) => z.2.2.val) hxy
  change x.1.val % base ^ height = y.1.val % base ^ height at hlow
  change x.1.val / base ^ (length - height) =
    y.1.val / base ^ (length - height) at hhigh
  have hlowCast : (x.1.val : ZMod (base ^ height)) =
      (y.1.val : ZMod (base ^ height)) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hlow
  have hinputDivides : (base : ℤ) ^ height ∣ (x.1.val : ℤ) - (y.1.val : ℤ) := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Int.cast_sub, Int.cast_natCast] using sub_eq_zero.mpr hlowCast
  have houtputDivides : (base : ℤ) ^ length ∣
      polynomial.eval (x.1.val : ℤ) - polynomial.eval (y.1.val : ℤ) := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub]
    apply sub_eq_zero.mpr
    simpa only [polynomialResidue_eq_intCast] using houtput
  have hseparation := good_derivative_base_power_separation polynomial base height length
    hbase hlength (x.1.val : ℤ) (y.1.val : ℤ) y.2 hinputDivides houtputDivides
  have hfullCast : (x.1.val : ZMod (base ^ (length - height))) =
      (y.1.val : ZMod (base ^ (length - height))) := by
    apply sub_eq_zero.mp
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd
      ((x.1.val : ℤ) - (y.1.val : ℤ)) (base ^ (length - height))).mpr
      (by simpa only [Nat.cast_pow] using hseparation)
    simpa only [Int.cast_sub, Int.cast_natCast] using hz
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hfullCast
  have hx := Nat.mod_add_div x.1.val (base ^ (length - height))
  have hy := Nat.mod_add_div y.1.val (base ^ (length - height))
  rw [hmod, hhigh] at hx
  apply Subtype.ext
  apply Fin.ext
  omega

/-- Paper: thm:automatic-prime. Every target predicate has at most
`q^(2*h)` derivative-good inputs for each target residue. -/
theorem polynomial_good_preimage_card_le (polynomial : Polynomial ℤ)
    (base height length : ℕ) (hbase : 0 < base) (hlength : height ≤ length)
    (bad : ZMod (base ^ length) → Prop) :
    Fintype.card {input :
      {n : Fin (base ^ length) // HasGoodDerivative polynomial base height (n.val : ℤ)} //
        bad (polynomialResidue polynomial (base ^ length) input.1)} ≤
      Nat.card {y : ZMod (base ^ length) // bad y} * base ^ (2 * height) := by
  letI : NeZero (base ^ length) := ⟨pow_ne_zero _ hbase.ne'⟩
  have h := finite_preimage_card_le
    (fun input : {n : Fin (base ^ length) //
        HasGoodDerivative polynomial base height (n.val : ℤ)} =>
      polynomialResidue polynomial (base ^ length) input.1)
    (fun input => polynomialLowHigh base height length hbase hlength input.1)
    (polynomial_residue_lowHigh_injective polynomial base height length hbase hlength) bad
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ← pow_add, ← two_mul] using h

/-- Paper: thm:automatic-prime. Splitting off the actual bad derivative
inputs gives the finite polynomial reset interface for an arbitrary bad
set of target residues. -/
theorem polynomial_preimage_card_le (polynomial : Polynomial ℤ)
    (base height length : ℕ) (hbase : 0 < base) (hlength : height ≤ length)
    (bad : ZMod (base ^ length) → Prop) :
    Fintype.card {n : Fin (base ^ length) // bad (polynomialResidue polynomial (base ^ length) n)} ≤
      Fintype.card {n : Fin (base ^ length) //
        ¬ HasGoodDerivative polynomial base height (n.val : ℤ)} +
      Nat.card {y : ZMod (base ^ length) // bad y} * base ^ (2 * height) := by
  letI : NeZero (base ^ length) := ⟨pow_ne_zero _ hbase.ne'⟩
  let good : Fin (base ^ length) → Prop :=
    fun n => HasGoodDerivative polynomial base height (n.val : ℤ)
  let e : {n : Fin (base ^ length) // bad (polynomialResidue polynomial (base ^ length) n)} →
      {n : Fin (base ^ length) // ¬ good n} ⊕
      {n : {n : Fin (base ^ length) // good n} //
        bad (polynomialResidue polynomial (base ^ length) n.1)} :=
    fun n => if h : good n.1 then Sum.inr ⟨⟨n.1, h⟩, n.2⟩ else Sum.inl ⟨n.1, h⟩
  have hinjective : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    by_cases hx : good x.1 <;> by_cases hy : good y.1
    · simpa only [e, dif_pos hx, dif_pos hy, Sum.inr.injEq, Subtype.mk.injEq] using hxy
    · simp only [e, dif_pos hx, dif_neg hy, Sum.inr_ne_inl] at hxy
    · simp only [e, dif_neg hx, dif_pos hy, Sum.inl_ne_inr] at hxy
    · simpa only [e, dif_neg hx, dif_neg hy, Sum.inl.injEq, Subtype.mk.injEq] using hxy
  have hsplit := Fintype.card_le_of_injective e hinjective
  rw [Fintype.card_sum] at hsplit
  exact hsplit.trans (Nat.add_le_add_left
    (polynomial_good_preimage_card_le polynomial base height length hbase hlength bad) _)

end

end GelfondSarnak.Automata
