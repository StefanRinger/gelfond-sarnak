import GelfondSarnak.Targets.Global
import GelfondSarnak.Transfer.PolynomialSignPartition

/-! # Exact rational affine residues and their original digital phases

The rational slope is used exactly. Restricting the original index to `B*t+r` produces an integer
slope and a fixed integer floor offset. The digital phase retains its original negative-input guard
and the actual affine substitution of its twist. One fixed initial cutoff works for the original
input and every nonnegative residue class.

The exponential-sum estimate for rational affine inputs is proved in
`Transfer/RationalAffineCorollary.lean`.
-/

set_option autoImplicit false
noncomputable section
open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- The actual polynomial with rational slope and the supplied real offset. -/
def rationalAffinePolynomial (A : ℤ) (B : ℕ) (beta : ℝ) : Polynomial ℝ :=
  C ((A : ℝ) / (B : ℝ)) * X + C beta

/-- Paper: b:affine-models, b:rational-affine. Evaluation keeps
the rational slope and the original real offset exactly. -/
theorem rationalAffinePolynomial_eval (A : ℤ) (B : ℕ) (beta x : ℝ) :
    (rationalAffinePolynomial A B beta).eval x = (A : ℝ) / (B : ℝ) * x + beta := by
  simp only [rationalAffinePolynomial, eval_add, eval_mul, eval_C, eval_X]

/-- The fixed integer offset belonging to one original residue class. -/
def rationalAffineResidueOffset (A : ℤ) (B : ℕ) (beta : ℝ) (r : ℤ) : ℤ :=
  Int.floor ((A : ℝ) / (B : ℝ) * (r : ℝ) + beta)

/-- The actual integer affine polynomial on one fixed residue class. -/
def rationalAffineResiduePolynomial (A : ℤ) (B : ℕ) (beta : ℝ) (r : ℤ) :
    Polynomial ℝ :=
  C (A : ℝ) * X + C (rationalAffineResidueOffset A B beta r : ℝ)

/-- Paper: b:affine-models, b:rational-affine. The original floor
at `B*t+r` is exactly an integer affine expression, even for negative
integer indices and negative original digital arguments. -/
theorem rationalAffine_floor_on_class (A : ℤ) {B : ℕ} (hB : 0 < B)
    (beta : ℝ) (r t : ℤ) :
    Int.floor ((rationalAffinePolynomial A B beta).eval
      (((B : ℤ) * t + r : ℤ) : ℝ)) =
        A * t + rationalAffineResidueOffset A B beta r := by
  have hBreal : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hargument : (rationalAffinePolynomial A B beta).eval
      (((B : ℤ) * t + r : ℤ) : ℝ) =
        ((A : ℝ) / (B : ℝ) * (r : ℝ) + beta) - ((-(A * t) : ℤ) : ℝ) := by
    rw [rationalAffinePolynomial_eval]
    push_cast
    field_simp [hBreal]
    <;> ring
  rw [hargument, Int.floor_sub_intCast]
  unfold rationalAffineResidueOffset
  ring

/-- Paper: b:affine-models, b:rational-affine. The residue
polynomial evaluates to the literal original integer affine value. -/
theorem rationalAffineResiduePolynomial_eval_int (A : ℤ) (B : ℕ)
    (beta : ℝ) (r t : ℤ) :
    (rationalAffineResiduePolynomial A B beta r).eval (t : ℝ) =
      ((A * t + rationalAffineResidueOffset A B beta r : ℤ) : ℝ) := by
  simp only [rationalAffineResiduePolynomial, eval_add, eval_mul, eval_C, eval_X,
    Int.cast_add, Int.cast_mul]

/-- Paper: b:affine-models, b:rational-affine. On the original
natural residue class, the two integer floors agree before any digit
readout, nonnegativity test, Fourier mode or arithmetic weight is applied. -/
theorem rationalAffine_floor_eq_residuePolynomial (A : ℤ) {B : ℕ}
    (hB : 0 < B) (beta : ℝ) (r t : ℕ) :
    Int.floor ((rationalAffinePolynomial A B beta).eval ((B * t + r : ℕ) : ℝ)) =
      Int.floor ((rationalAffineResiduePolynomial A B beta (r : ℤ)).eval (t : ℝ)) := by
  have hfloor := rationalAffine_floor_on_class A hB beta (r : ℤ) (t : ℤ)
  have hvalue := rationalAffineResiduePolynomial_eval_int A B beta (r : ℤ) (t : ℤ)
  simp only [Int.cast_natCast] at hvalue
  rw [hvalue]
  have hfloor' : Int.floor ((rationalAffinePolynomial A B beta).eval ((B * t + r : ℕ) : ℝ)) =
      A * (t : ℤ) + rationalAffineResidueOffset A B beta (r : ℤ) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hfloor
  rw [hfloor', Int.floor_intCast]

/-- Paper: b:affine-models, b:rational-affine. The digital phase on an original residue class equals
the integer affine phase with its exact substituted twist. All labels use the one original position
zero, and the common negative-input guard is preserved exactly. -/
theorem rationalAffine_globalPhase_on_class (data : GlobalData) (A : ℤ) {B : ℕ}
    (hB : 0 < B) (beta : ℝ) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (r t : ℕ) :
    globalPhase data (rationalAffinePolynomial A B beta).eval (fun _ _ => 0)
      frequency twist (B * t + r) =
        globalPhase data (rationalAffineResiduePolynomial A B beta (r : ℤ)).eval
          (fun _ _ => 0) frequency
          (originalAffinePolynomial twist (B : ℝ) (r : ℝ)) t := by
  have hfloor := rationalAffine_floor_eq_residuePolynomial A hB beta r t
  have htwist : (originalAffinePolynomial twist (B : ℝ) (r : ℝ)).eval (t : ℝ) =
      twist.eval ((B * t + r : ℕ) : ℝ) := by
    simp only [originalAffinePolynomial_eval, Nat.cast_add, Nat.cast_mul]
  simp only [globalPhase, nonnegativeArgument, floorDigitSum, Nat.add_zero, hfloor, htwist]

/-- Paper: b:affine-models. The exact original affine model has
zero Taylor residual on the whole real line. The common slope is
precisely `alpha*m*L`; no congruence approximation is used. -/
theorem rationalAffine_model_increment (A : ℤ) (B : ℕ) (beta m origin L z t : ℝ) :
    (rationalAffinePolynomial A B beta).eval (m * (origin + L * (z + t))) =
      (rationalAffinePolynomial A B beta).eval (m * (origin + L * z)) +
        ((A : ℝ) / (B : ℝ) * m * L) * t := by
  simp only [rationalAffinePolynomial_eval]
  ring

/-- Paper: b:affine-models. The actual small-modulus test has
the exact rational denominator identity used in the preparation.
This is only an identity, and assumes no denominator-size estimate. -/
theorem rationalAffine_denominator_identity (A : ℤ) {B : ℕ} (hB : 0 < B)
    (m : ℝ) {U T : ℝ} (hU : U ≠ 0) (hT : T ≠ 0) (k l : ℤ) (selected : Bool) :
    (B : ℝ) * U * ((A : ℝ) / (B : ℝ) * m *
      ((l : ℝ) / T + if selected then (k : ℝ) / U else 0)) =
        (A : ℝ) * m * (if selected then (k : ℝ) else 0) +
          (A : ℝ) * m * (l : ℝ) * U / T := by
  have hBreal : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  cases selected <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  <;> field_simp [hBreal, hU, hT]
  <;> ring

/-- A fixed original-index cutoff, independent of every residue class. -/
def rationalAffinePrefix (A : ℤ) (B : ℕ) (beta : ℝ) : ℕ :=
  ⌈-beta / ((A : ℝ) / (B : ℝ))⌉₊

/-- Paper: b:rational-affine. Only a fixed original prefix can
have negative input. Its explicit endpoint depends solely on the fixed
rational slope and offset, before any scale, residue word or prime flag. -/
theorem rationalAffine_nonnegative_after_prefix {A : ℤ} {B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (beta : ℝ) (n : ℕ)
    (hn : rationalAffinePrefix A B beta ≤ n) :
    nonnegativeArgument (rationalAffinePolynomial A B beta).eval n := by
  have hslope : 0 < (A : ℝ) / (B : ℝ) :=
    div_pos (by exact_mod_cast hA) (by exact_mod_cast hB)
  have hceil : -beta / ((A : ℝ) / (B : ℝ)) ≤
      (rationalAffinePrefix A B beta : ℝ) := Nat.le_ceil _
  have hbound : -beta / ((A : ℝ) / (B : ℝ)) ≤ (n : ℝ) :=
    hceil.trans (by exact_mod_cast hn)
  have hproduct := (div_le_iff₀ hslope).mp hbound
  apply Int.floor_nonneg.mpr
  dsimp only
  rw [rationalAffinePolynomial_eval]
  nlinarith

/-- Paper: b:rational-affine. The same fixed prefix works for
every actual residue polynomial. No residue-dependent tail omission or
new sample normalization is introduced. -/
theorem rationalAffine_residue_nonnegative_after_prefix {A : ℤ} {B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (beta : ℝ) (r : Fin B) (t : ℕ)
    (ht : rationalAffinePrefix A B beta ≤ t) :
    nonnegativeArgument
      (rationalAffineResiduePolynomial A B beta (r.val : ℤ)).eval t := by
  have hproduct : t ≤ B * t := by
    calc
      t = 1 * t := by simp
      _ ≤ B * t := Nat.mul_le_mul_right t (by omega : 1 ≤ B)
  have horiginal : rationalAffinePrefix A B beta ≤ B * t + r.val :=
    ht.trans (hproduct.trans (Nat.le_add_right _ _))
  have hnonnegative := rationalAffine_nonnegative_after_prefix hA hB beta
    (B * t + r.val) horiginal
  unfold nonnegativeArgument at hnonnegative ⊢
  rwa [rationalAffine_floor_eq_residuePolynomial A hB beta r.val t] at hnonnegative

end GelfondSarnak.Transfer
