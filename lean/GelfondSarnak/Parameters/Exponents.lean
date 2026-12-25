module

public import GelfondSarnak.Targets.Local
public import GelfondSarnak.Recurrence.Parameters

@[expose] public section

/-! # Exact internal and leaf exponents of the local parameter tree -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Targets

/-- Paper: `b:window-tree`, the coefficient count depends only on the already pending nodes. -/
def coefficientCount (positions pending degree order : ℕ) : ℕ :=
  positions * (1 + pending + degree - order).choose (degree - order)

/-- Paper: `b:window-tree`, the contraction exponent with the prescribed simultaneous-return
exponent. -/
def nodeGamma (kappa nu : ℝ) (coefficients order : ℕ) : ℝ :=
  kappa * nu / (1000 * ((Recurrence.returnExponent coefficients order : ℝ) + 1))

/-- Paper: `b:window-tree`, the next processed node's scale exponent. -/
def nextNu (degree : ℕ) (previousGamma : ℝ) : ℝ :=
  previousGamma / (1000 * (degree : ℝ) ^ 2)

/-- Paper: `b:window-tree`, the Weyl scale parameter is positive. -/
theorem lambdaStar_pos {shape : LocalShape} (fixed : LocalFixed shape) : 0 < fixed.lambdaStar := by
  have hs : (0 : ℝ) < shape.degree := by exact_mod_cast shape.degree_pos
  exact div_pos fixed.testPower_pos (mul_pos (by norm_num) hs)

/-- Paper: `b:window-tree`, the shared exponent `κ` is positive. -/
theorem kappa_pos {shape : LocalShape} (fixed : LocalFixed shape) : 0 < fixed.kappa :=
  div_pos (lambdaStar_pos fixed) (by positivity)

/-- Paper: `b:window-tree`, the shared exponent is at most one, uniformly in the data. -/
theorem kappa_le_one {shape : LocalShape} (fixed : LocalFixed shape) : fixed.kappa ≤ 1 := by
  have hs : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  have hLam : fixed.lambdaStar ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 100 * (shape.degree : ℝ))).2
    linarith [fixed.testPower_le]
  apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ shape.degree)).2
  exact hLam.trans (one_le_pow₀ (by norm_num))

/-- Paper: `b:window-tree`, every positive internal scale gives a positive contraction exponent. -/
theorem nodeGamma_pos {kappa nu : ℝ} (hκ : 0 < kappa) (hν : 0 < nu)
    (b k : ℕ) : 0 < nodeGamma kappa nu b k := by
  unfold nodeGamma
  positivity

/-- Paper: `b:window-tree`, the new contraction exponent is at most one thousandth of its scale
exponent. -/
theorem nodeGamma_le {kappa nu : ℝ} (hκ : kappa ≤ 1) (hν : 0 ≤ nu)
    (b k : ℕ) : nodeGamma kappa nu b k ≤ nu / 1000 := by
  have hden : 0 < 1000 * ((Recurrence.returnExponent b k : ℝ) + 1) := by positivity
  apply (div_le_iff₀ hden).2
  have hR : (0 : ℝ) ≤ Recurrence.returnExponent b k := Nat.cast_nonneg _
  nlinarith

/-- Paper: `b:window-tree`, the immediately subsequent internal scale remains positive. -/
theorem nextNu_pos {s : ℕ} (hs : 1 ≤ s) {gamma : ℝ} (hγ : 0 < gamma) : 0 < nextNu s gamma := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  unfold nextNu
  positivity

/-- Paper: `b:window-tree`, subsequent scale exponents decrease by at least a factor one thousand.
-/
theorem nextNu_le {s : ℕ} (hs : 1 ≤ s) {gamma : ℝ} (hγ : 0 ≤ gamma) :
    nextNu s gamma ≤ gamma / 1000 := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hden : (0 : ℝ) < 1000 * (s : ℝ) ^ 2 := by positivity
  apply (div_le_iff₀ hden).2
  nlinarith [sq_nonneg ((s : ℝ) - 1)]

/-- Paper: `b:window-tree`, processing later nodes shrinks the contraction exponent strongly enough
for every child band. -/
theorem nodeGamma_next_le {s : ℕ} (hs : 1 ≤ s) {kappa gamma : ℝ}
    (hκ : kappa ≤ 1) (hγ : 0 < gamma) (b k : ℕ) :
    nodeGamma kappa (nextNu s gamma) b k ≤ gamma / 1000000 := by
  have hν := (nextNu_pos hs hγ).le
  have h₁ := nodeGamma_le hκ hν b k
  have h₂ := nextNu_le hs hγ.le
  have hh := div_le_div_of_nonneg_right h₂ (by norm_num : (0 : ℝ) ≤ 1000)
  exact h₁.trans (by convert hh using 1 <;> ring)

/-- Paper: `b:window-tree`, the exact integer multiplier in the backward leaf recursion. -/
def leafMultiplier (degree leaves : ℕ) : ℕ :=
  1000000 * degree ^ 2 * 2 ^ degree * (leaves + degree + 5) ^ degree

/-- The leaf exponents in reverse creation order; zero is the final `T=Q^300` slot. -/
def reverseLeafExponent (degree leaves : ℕ) : ℕ → ℕ
  | 0 => 300
  | n + 1 => 10 * leafMultiplier degree leaves * (reverseLeafExponent degree leaves n + 10)

/-- `E_e`, indexed from zero for the first leaf, and with the terminal slot at `e=K`. -/
def leafExponent (degree leaves e : ℕ) : ℕ := reverseLeafExponent degree leaves (leaves - e)

/-- `F_e`, with zero-based leaf index. -/
def leafDifferenceExponent (degree leaves e : ℕ) : ℕ :=
  leafMultiplier degree leaves * (leafExponent degree leaves (e + 1) + 10)

/-- Paper: `b:window-tree`, the large backward multiplier is positive. -/
theorem leafMultiplier_pos {s : ℕ} (hs : 1 ≤ s) (K : ℕ) : 0 < leafMultiplier s K := by
  unfold leafMultiplier
  positivity

/-- Paper: `b:window-tree`, all backward exponents are positive. -/
theorem reverseLeafExponent_pos {s : ℕ} (hs : 1 ≤ s) (K n : ℕ) :
    0 < reverseLeafExponent s K n := by
  induction n with
  | zero => norm_num [reverseLeafExponent]
  | succ n ih =>
    simp only [reverseLeafExponent]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (leafMultiplier_pos hs K)) (by omega)

/-- Paper: `b:window-tree`, the backward sequence is strictly increasing. -/
theorem reverseLeafExponent_strictMono {s : ℕ} (hs : 1 ≤ s) (K : ℕ) :
    StrictMono (reverseLeafExponent s K) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hM : 1 ≤ leafMultiplier s K := leafMultiplier_pos hs K
  simp only [reverseLeafExponent]
  nlinarith

/-- Paper: `b:window-tree`, the terminal exponent is exactly 300. -/
theorem leafExponent_terminal (s K : ℕ) : leafExponent s K K = 300 := by
  simp [leafExponent, reverseLeafExponent]

/-- Paper: `b:window-tree`, the exact recurrence `E_e=10F_e`. -/
theorem leafExponent_eq_ten_difference (s K : ℕ) {e : ℕ} (he : e < K) :
    leafExponent s K e = 10 * leafDifferenceExponent s K e := by
  have hsub : K - e = (K - (e + 1)) + 1 := by omega
  simp only [leafExponent, hsub, reverseLeafExponent, leafDifferenceExponent]
  ring

/-- Paper: `b:window-tree`, each difference exponent is positive. -/
theorem leafDifferenceExponent_pos {s : ℕ} (hs : 1 ≤ s) (K e : ℕ) :
    0 < leafDifferenceExponent s K e := by
  unfold leafDifferenceExponent
  exact Nat.mul_pos (leafMultiplier_pos hs K) (by omega)

/-- Paper: `b:window-tree`, the leaf exponents decrease in creation order. -/
theorem leafExponent_antitone {s : ℕ} (hs : 1 ≤ s) (K : ℕ) :
    Antitone (leafExponent s K) := by
  intro i j hij
  exact (reverseLeafExponent_strictMono hs K).monotone (Nat.sub_le_sub_left hij K)

/-- Paper: `b:window-tree`, the first leaf exponent dominates every later leaf and difference scale.
-/
theorem leafDifferenceExponent_le_first {s : ℕ} (hs : 1 ≤ s) (K : ℕ) {e : ℕ} (he : e < K) :
    2 * leafDifferenceExponent s K e ≤ leafExponent s K 0 := by
  have hmono := leafExponent_antitone hs K (Nat.zero_le e)
  rw [leafExponent_eq_ten_difference s K he] at hmono
  omega

/-- Paper: `b:window-tree`, every leaf interval has the margin required by window stability. -/
theorem leaf_stability_exponent_margin {s : ℕ} (hs : 1 ≤ s) (K : ℕ) {e : ℕ} (he : e < K) :
    6 + 2 * leafDifferenceExponent s K e ≤ leafExponent s K e := by
  rw [leafExponent_eq_ten_difference s K he]
  have hF := leafDifferenceExponent_pos hs K e
  omega

/-- Paper: `b:window-tree`, the exact powers `B_e` and `Y_e` satisfy `Q^6 B_e≤Y_e`. -/
theorem leaf_stability_scale_margin {s : ℕ} (hs : 1 ≤ s) (K : ℕ) {e : ℕ} (he : e < K)
    {Q : ℝ} (hQ : 1 ≤ Q) :
    Q ^ 6 * Q ^ (2 * leafDifferenceExponent s K e) ≤ Q ^ leafExponent s K e := by
  rw [← pow_add]
  exact pow_le_pow_right₀ hQ (leaf_stability_exponent_margin hs K he)

end GelfondSarnak.Parameters
