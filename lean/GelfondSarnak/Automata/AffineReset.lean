import GelfondSarnak.Automata.ResetProbability
import Mathlib.Algebra.BigOperators.Fin

/-!
# Low reset exceptions for affine integer inputs

This elementary case does not assume that the leading coefficient is coprime
to the base. The nonlinear polynomial case requires a separate derivative and
prime-power argument and is not asserted here.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped Classical Topology
open Filter

/-- Paper: thm:automatic-prime. A finite auxiliary coordinate which makes
a map injective gives a uniform bound on the size of every inverse image. -/
theorem finite_preimage_card_le {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (f : α → β) (g : α → γ)
    (hinj : Function.Injective fun x => (f x, g x)) (p : β → Prop) :
    Fintype.card {x : α // p (f x)} ≤
      Fintype.card {y : β // p y} * Fintype.card γ := by
  let e : {x : α // p (f x)} → {y : β // p y} × γ :=
    fun x => (⟨f x.1, x.2⟩, g x.1)
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply hinj
    have h₁ := congrArg (fun z : {y : β // p y} × γ => z.1.1) h
    have h₂ := congrArg (fun z : {y : β // p y} × γ => z.2) h
    exact Prod.ext h₁ h₂
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective e he

/-- The residue of an affine integer input, after reducing its constant term. -/
def affineResidue (M : ℕ) (hM : 0 < M) (a b : ℕ) (n : Fin M) : Fin M :=
  ⟨(a * n.val + b % M) % M, Nat.mod_lt _ hM⟩

/-- The quotient coordinate has a bound independent of the modulus. -/
def affineQuotient (M : ℕ) (hM : 0 < M) (a b : ℕ) (n : Fin M) : Fin (a + 1) :=
  ⟨(a * n.val + b % M) / M, by
    apply (Nat.div_lt_iff_lt_mul hM).2
    have hn := n.isLt
    have hb := Nat.mod_lt b hM
    nlinarith⟩

/-- Paper: thm:automatic-prime. Remainder and bounded quotient determine
the original input even when the coefficient and modulus have a common factor. -/
theorem affine_residue_quotient_injective (M : ℕ) (hM : 0 < M)
    (a b : ℕ) (ha : 0 < a) :
    Function.Injective fun n : Fin M =>
      (affineResidue M hM a b n, affineQuotient M hM a b n) := by
  intro n m h
  have hr := congrArg (fun z : Fin M × Fin (a + 1) => z.1.val) h
  have hq := congrArg (fun z : Fin M × Fin (a + 1) => z.2.val) h
  change (a * n.val + b % M) % M = (a * m.val + b % M) % M at hr
  change (a * n.val + b % M) / M = (a * m.val + b % M) / M at hq
  have hn := Nat.mod_add_div (a * n.val + b % M) M
  have hm := Nat.mod_add_div (a * m.val + b % M) M
  rw [hr, hq] at hn
  apply Fin.ext
  nlinarith

/-- Paper: thm:automatic-prime. Every exceptional residue set has at most
`a + 1` times as many preimages under a positive affine input. -/
theorem affine_preimage_card_le (M : ℕ) (hM : 0 < M)
    (a b : ℕ) (ha : 0 < a) (p : Fin M → Prop) :
    Fintype.card {n : Fin M // p (affineResidue M hM a b n)} ≤
      Fintype.card {y : Fin M // p y} * (a + 1) := by
  simpa only [Fintype.card_fin] using finite_preimage_card_le
    (affineResidue M hM a b) (affineQuotient M hM a b)
    (affine_residue_quotient_injective M hM a b ha) p

/-- The padded base-`q` word of the affine residue modulo `q ^ L`. -/
def affineDigitWord {q : ℕ} (hq : 1 ≤ q) (L a b : ℕ) (n : Fin (q ^ L)) :
    DigitBlock q L :=
  finFunctionFinEquiv.symm
    (affineResidue (q ^ L) (pow_pos (lt_of_lt_of_le Nat.zero_lt_one hq) L) a b n)

/-- Paper: thm:automatic-prime. The affine case has an explicit reset
failure bound with no coprimality assumption. -/
theorem affine_reset_fraction_le {q r : ℕ} (hq : 1 ≤ q)
    (z : DigitBlock q r) (a b : ℕ) (ha : 0 < a) (L : ℕ) :
    (Fintype.card {n : Fin (q ^ L) // AvoidsReset z (affineDigitWord hq L a b n)} : ℝ)
      / (q : ℝ) ^ L ≤ (a + 1 : ℝ) * resetProbability q r L := by
  let hM : 0 < q ^ L := pow_pos (lt_of_lt_of_le Nat.zero_lt_one hq) L
  let p : Fin (q ^ L) → Prop := fun y => AvoidsReset z (finFunctionFinEquiv.symm y)
  have he : Fintype.card {y : Fin (q ^ L) // p y} =
      Fintype.card {w : DigitBlock q L // AvoidsReset z w} := by
    exact Fintype.card_congr (Equiv.subtypeEquivOfSubtype
      (p := fun w : DigitBlock q L => AvoidsReset z w)
      (finFunctionFinEquiv.symm : Fin (q ^ L) ≃ DigitBlock q L))
  have hcount := affine_preimage_card_le (q ^ L) hM a b ha p
  rw [he] at hcount
  have hcountR :
      (Fintype.card {n : Fin (q ^ L) // AvoidsReset z (affineDigitWord hq L a b n)} : ℝ) ≤
      (Fintype.card {w : DigitBlock q L // AvoidsReset z w} : ℝ) * (a + 1 : ℝ) := by
    exact_mod_cast hcount
  calc
    _ ≤ ((Fintype.card {w : DigitBlock q L // AvoidsReset z w} : ℝ) * (a + 1 : ℝ)) /
        (q : ℝ) ^ L := div_le_div_of_nonneg_right hcountR (block_card_pos hq L).le
    _ = (a + 1 : ℝ) *
        ((Fintype.card {w : DigitBlock q L // AvoidsReset z w} : ℝ) / (q : ℝ) ^ L) := by ring
    _ ≤ (a + 1 : ℝ) * resetProbability q r L :=
      mul_le_mul_of_nonneg_left (avoidsReset_fraction_le hq z L) (by positivity)

/-- Paper: thm:automatic-prime. The proportion of low reset exceptions
for every positive affine input tends to zero as the window grows. -/
theorem affine_reset_fraction_tendsto_zero {q r : ℕ} (hq : 1 ≤ q) (hr : 0 < r)
    (z : DigitBlock q r) (a b : ℕ) (ha : 0 < a) :
    Tendsto (fun L : ℕ =>
      (Fintype.card {n : Fin (q ^ L) // AvoidsReset z (affineDigitWord hq L a b n)} : ℝ)
        / (q : ℝ) ^ L) atTop (𝓝 0) := by
  apply squeeze_zero (fun L => div_nonneg (Nat.cast_nonneg _) (block_card_pos hq L).le)
    (fun L => affine_reset_fraction_le hq z a b ha L)
  simpa using tendsto_const_nhds.mul (resetProbability_tendsto_zero hq hr)

end GelfondSarnak.Automata
