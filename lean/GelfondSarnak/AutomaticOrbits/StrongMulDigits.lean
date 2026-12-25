import GelfondSarnak.AutomaticOrbits.AperiodicStatements
import GelfondSarnak.Foundation.Defect

/-!
# Digit tools for strongly `q`-multiplicative sequences

Paper: proof of `b:z1-one-a` ("Unless `g` is identically zero, `g(0) = 1` and `g(n)` is the
product of the weights of its digits. Repeating one digit shows `|g(d)| ≤ 1`.").

* `smd_zero_cases`, `smd_eq_zero_of`: `g(0) ∈ {0, 1}`, and `g(0) = 0` forces `g ≡ 0`.
* `smd_pow_mul_add`: `g(q^l Y + r) = g(Y) g(r)` for `r < q^l` (the carry decomposition).
* `smd_norm_le_one`: `|g| ≤ 1` for bounded `g` (repeating one digit).
* `smd_sum_norm_le`: `∑_{r < q^l} |g(r)| ≤ (∑_{d < q} |g(d)|)^l`.
* `smd_norm_eq_one`, `smd_eq_digitCharacter`: unimodular digit weights give a digit character.
* Monomials in the coordinates and their conjugates: `smd_monomial_mul`, `smd_monomial_norm_le`,
  `smd_monomial_norm_le_coord`, `smd_monomial_congr`; the scalar monomial `smdPhi k α`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.PisotNumeration
open scoped ComplexConjugate

/-! ## Strongly `q`-multiplicative sequences -/

section SQM

variable {q : ℕ} {g : ℕ → ℂ}

/-- `g(0) = g(0)^2`, so `g(0) ∈ {0, 1}`. -/
theorem smd_zero_cases (hsm : StronglyQMultiplicative q g) (hq : 2 ≤ q) :
    g 0 = 0 ∨ g 0 = 1 := by
  have h := hsm 0 0 (by omega)
  simp only [mul_zero, add_zero] at h
  rcases eq_or_ne (g 0) 0 with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (mul_left_cancel₀ h0 (h.symm.trans (mul_one (g 0)).symm))

/-- `g(0) = 0` forces `g ≡ 0`. -/
theorem smd_eq_zero_of (hsm : StronglyQMultiplicative q g) (hq : 2 ≤ q) (h0 : g 0 = 0)
    (n : ℕ) : g n = 0 := by
  have hd : g (n % q) = 0 := by
    have := hsm 0 (n % q) (Nat.mod_lt _ (by omega))
    simpa only [mul_zero, zero_add, h0, zero_mul] using this
  have := hsm (n / q) (n % q) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod] at this
  rw [this, hd, mul_zero]

/-- Paper: proof of `b:z1-one-a` (carry decomposition): `g(q^l Y + r) = g(Y) g(r)` for
`r < q^l`. -/
theorem smd_pow_mul_add (hsm : StronglyQMultiplicative q g) (hq : 2 ≤ q) :
    ∀ (l Y r : ℕ), r < q ^ l → g (q ^ l * Y + r) = g Y * g r := by
  intro l
  induction l with
  | zero =>
    intro Y r hr
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp only [pow_zero, one_mul, add_zero]
    rcases smd_zero_cases hsm hq with h0 | h1
    · rw [smd_eq_zero_of hsm hq h0 Y, zero_mul]
    · rw [h1, mul_one]
  | succ l ih =>
    intro Y r hr
    have hq0 : 0 < q := by omega
    have hrq : r / q < q ^ l := by
      rw [Nat.div_lt_iff_lt_mul hq0, ← pow_succ]; exact hr
    have e1 : q * (q ^ l * Y + r / q) + r % q = q ^ (l + 1) * Y + (q * (r / q) + r % q) := by
      rw [pow_succ]; ring
    rw [Nat.div_add_mod] at e1
    rw [← e1, hsm _ _ (Nat.mod_lt _ hq0), ih Y _ hrq, mul_assoc, ← hsm _ _ (Nat.mod_lt _ hq0),
      Nat.div_add_mod]

/-- The integer with `L` base-`q` digits `d`. -/
def smdRep (q d : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => q * smdRep q d L + d

theorem smd_rep (hsm : StronglyQMultiplicative q g) {d : ℕ} (hd : d < q) (L : ℕ) :
    g (smdRep q d L) = g 0 * g d ^ L := by
  induction L with
  | zero => simp [smdRep]
  | succ L ih => rw [smdRep, hsm _ _ hd, ih, pow_succ, mul_assoc]

/-- Paper: proof of `b:z1-one-a` ("Repeating one digit shows `|g(d)| ≤ 1`"). -/
theorem smd_norm_le_one (hsm : StronglyQMultiplicative q g) (hq : 2 ≤ q)
    (hg : Morphic.BoundedSeq g) (n : ℕ) : ‖g n‖ ≤ 1 := by
  rcases smd_zero_cases hsm hq with h0 | h1
  · rw [smd_eq_zero_of hsm hq h0 n, norm_zero]; exact zero_le_one
  have hdig : ∀ d, d < q → ‖g d‖ ≤ 1 := by
    intro d hd
    by_contra hlt
    push Not at hlt
    obtain ⟨C, hC⟩ := hg
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt C hlt
    have := hC (smdRep q d L)
    rw [smd_rep hsm hd, h1, one_mul, norm_pow] at this
    linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h1, norm_one]
    · have := hsm (n / q) (n % q) (Nat.mod_lt _ (by omega))
      rw [Nat.div_add_mod] at this
      rw [this, norm_mul]
      calc ‖g (n / q)‖ * ‖g (n % q)‖ ≤ 1 * 1 :=
            mul_le_mul (ih _ (Nat.div_lt_self hn (by omega))) (hdig _ (Nat.mod_lt _ (by omega)))
              (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- `∑_{r < ab} f(r) = ∑_{i < b} ∑_{j < a} f(ai + j)`. -/
theorem smd_sum_range_mul (f : ℕ → ℝ) (a b : ℕ) :
    ∑ r ∈ Finset.range (a * b), f r = ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range a, f (a * i + j) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Paper: proof of `b:z1-one-a` (Markov for a contracting digit): the total mass of `|g|` on
a full residue system modulo `q^l` is at most `(∑_{d < q} |g(d)|)^l`. -/
theorem smd_sum_norm_le (hsm : StronglyQMultiplicative q g) (hq : 2 ≤ q)
    (hg : Morphic.BoundedSeq g) (l : ℕ) :
    ∑ r ∈ Finset.range (q ^ l), ‖g r‖ ≤ (∑ d ∈ Finset.range q, ‖g d‖) ^ l := by
  induction l with
  | zero =>
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
    exact smd_norm_le_one hsm hq hg 0
  | succ l ih =>
    rw [pow_succ, smd_sum_range_mul, pow_succ]
    have hrw : ∀ i ∈ Finset.range q, ∑ j ∈ Finset.range (q ^ l), ‖g (q ^ l * i + j)‖ =
        ‖g i‖ * ∑ j ∈ Finset.range (q ^ l), ‖g j‖ := by
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [smd_pow_mul_add hsm hq l i j (Finset.mem_range.mp hj), norm_mul]
    rw [Finset.sum_congr rfl hrw, ← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Unimodular digit weights make `g` unimodular. -/
theorem smd_norm_eq_one (hsm : StronglyQMultiplicative q g) (hq : 2 ≤ q)
    (hunit : ∀ d, d < q → ‖g d‖ = 1) (n : ℕ) : ‖g n‖ = 1 := by
  have h1 : g 0 = 1 := by
    rcases smd_zero_cases hsm hq with h0 | h1
    · have := hunit 0 (by omega); rw [h0, norm_zero] at this; exact absurd this zero_ne_one
    · exact h1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h1, norm_one]
    · have := hsm (n / q) (n % q) (Nat.mod_lt _ (by omega))
      rw [Nat.div_add_mod] at this
      rw [this, norm_mul, ih _ (Nat.div_lt_self hn (by omega)),
        hunit _ (Nat.mod_lt _ (by omega)), one_mul]

/-- `e(arg z / 2π) = z` for `|z| = 1`. -/
theorem smd_e_arg {z : ℂ} (hz : ‖z‖ = 1) : e (Complex.arg z / (2 * Real.pi)) = z := by
  rw [e_eq_exp]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpi]
  exact h

/-- Paper: proof of `b:z1-one-a` ("`g(n)` is the product of the weights of its digits"): a
unimodular strongly `q`-multiplicative sequence is a digit character `χ_W` with `W(0) = 0`. -/
theorem smd_eq_digitCharacter (hsm : StronglyQMultiplicative q g) (hq : 2 ≤ q)
    (hunit : ∀ n, ‖g n‖ = 1) :
    ∃ W : ℕ → ℝ, W 0 = 0 ∧ ∀ n, g n = digitCharacter q W n := by
  have h1 : g 0 = 1 := by
    rcases smd_zero_cases hsm hq with h0 | h1
    · have := hunit 0; rw [h0, norm_zero] at this; exact absurd this zero_ne_one
    · exact h1
  refine ⟨fun d => Complex.arg (g d) / (2 * Real.pi), by simp [h1], fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [digitCharacter, h1]
    · have hsplit := hsm (n / q) (n % q) (Nat.mod_lt _ (by omega))
      rw [Nat.div_add_mod] at hsplit
      rw [hsplit, digitCharacter, weightedDigitSum_mod_div hq _ (by simp [h1]), e_add,
        smd_e_arg (hunit _), ih _ (Nat.div_lt_self hn (by omega)), digitCharacter, mul_comm]

/-- Paper: the digit character `χ_W` (`W(0) = 0`) is strongly `q`-multiplicative. -/
theorem smd_digitCharacter_sqm (hq : 2 ≤ q) {W : ℕ → ℝ} (hW : W 0 = 0) :
    StronglyQMultiplicative q (digitCharacter q W) := by
  intro n d hd
  have hq0 : 0 < q := by omega
  rw [digitCharacter, weightedDigitSum_mod_div hq W hW, e_add, digitCharacter,
    digitCharacter, weightedDigitSum_of_lt W hW hd]
  have h1 : (q * n + d) % q = d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have h2 : (q * n + d) / q = n := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt hd, zero_add]
  rw [h1, h2, mul_comm]

end SQM

/-! ## Monomials in the coordinates and their conjugates -/

section Monomial

variable {h : ℕ}

/-- The value `y_j` or `conj y_j` of one variable of the observable. -/
def smdVar (y : ℕ → ℂ) : Fin h ⊕ Fin h → ℂ :=
  Sum.elim (fun j : Fin h => y j) (fun j : Fin h => conj (y j))

theorem smd_monomial_eval (k : Fin h ⊕ Fin h →₀ ℕ) (y : ℕ → ℂ) :
    smObs (MvPolynomial.monomial k 1) y = ∏ v ∈ k.support, smdVar y v ^ k v := by
  unfold smObs
  rw [MvPolynomial.eval_monomial, one_mul]
  rfl

theorem smd_var_mul (y y' : ℕ → ℂ) (v : Fin h ⊕ Fin h) :
    smdVar (fun i => y i * y' i) v = smdVar y v * smdVar y' v := by
  cases v with
  | inl j => rfl
  | inr j => simp [smdVar, map_mul]

theorem smd_var_norm (y : ℕ → ℂ) (v : Fin h ⊕ Fin h) :
    ‖smdVar y v‖ = ‖y (Sum.elim (fun j : Fin h => (j : ℕ)) (fun j : Fin h => (j : ℕ)) v)‖ := by
  cases v with
  | inl j => rfl
  | inr j => simp [smdVar]

/-- A monomial is multiplicative in pointwise products. -/
theorem smd_monomial_mul (k : Fin h ⊕ Fin h →₀ ℕ) (y y' : ℕ → ℂ) :
    smObs (MvPolynomial.monomial k 1) (fun i => y i * y' i) =
      smObs (MvPolynomial.monomial k 1) y * smObs (MvPolynomial.monomial k 1) y' := by
  simp only [smd_monomial_eval, smd_var_mul, mul_pow, Finset.prod_mul_distrib]

/-- A monomial depends only on the positions `< h`. -/
theorem smd_monomial_congr (k : Fin h ⊕ Fin h →₀ ℕ) {y y' : ℕ → ℂ}
    (hy : ∀ j : ℕ, j < h → y j = y' j) :
    smObs (MvPolynomial.monomial k 1) y = smObs (MvPolynomial.monomial k 1) y' := by
  simp only [smd_monomial_eval]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v with
  | inl j => simp [smdVar, hy j j.isLt]
  | inr j => simp [smdVar, hy j j.isLt]

/-- `|monomial| ≤ 1` when the coordinates `< h` have modulus at most one. -/
theorem smd_monomial_norm_le (k : Fin h ⊕ Fin h →₀ ℕ) {y : ℕ → ℂ}
    (hy : ∀ j : ℕ, j < h → ‖y j‖ ≤ 1) :
    ‖smObs (MvPolynomial.monomial k 1) y‖ ≤ 1 := by
  rw [smd_monomial_eval, Complex.norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  rw [norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  cases v with
  | inl j => exact hy j j.isLt
  | inr j => simpa [smdVar] using hy j j.isLt

/-- At a used position the monomial is bounded by that coordinate (coordinates of modulus at
most one). -/
theorem smd_monomial_norm_le_coord (k : Fin h ⊕ Fin h →₀ ℕ) {y : ℕ → ℂ}
    (hy : ∀ j : ℕ, j < h → ‖y j‖ ≤ 1) {v₀ : Fin h ⊕ Fin h} (hv₀ : k v₀ ≠ 0) :
    ‖smObs (MvPolynomial.monomial k 1) y‖ ≤ ‖smdVar y v₀‖ := by
  have hle : ∀ v : Fin h ⊕ Fin h, ‖smdVar y v‖ ≤ 1 := by
    intro v
    cases v with
    | inl j => exact hy j j.isLt
    | inr j => simpa [smdVar] using hy j j.isLt
  have hmem : v₀ ∈ k.support := Finsupp.mem_support_iff.mpr hv₀
  rw [smd_monomial_eval, Complex.norm_prod, ← Finset.mul_prod_erase _ _ hmem]
  have hrest : ∏ v ∈ k.support.erase v₀, ‖smdVar y v ^ k v‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hle v)
  have hfirst : ‖smdVar y v₀ ^ k v₀‖ ≤ ‖smdVar y v₀‖ := by
    rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) (hle v₀) hv₀
  calc ‖smdVar y v₀ ^ k v₀‖ * ∏ v ∈ k.support.erase v₀, ‖smdVar y v ^ k v‖
      ≤ ‖smdVar y v₀‖ * 1 :=
        mul_le_mul hfirst hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    _ = ‖smdVar y v₀‖ := mul_one _

/-- The scalar monomial `α^A conj(α)^B` (the monomial at the constant sequence `α`). -/
def smdPhi (k : Fin h ⊕ Fin h →₀ ℕ) (α : ℂ) : ℂ :=
  smObs (MvPolynomial.monomial k 1) (fun _ => α)

theorem smd_phi_mul (k : Fin h ⊕ Fin h →₀ ℕ) (α β : ℂ) :
    smdPhi k (α * β) = smdPhi k α * smdPhi k β :=
  smd_monomial_mul k (fun _ => α) (fun _ => β)

theorem smd_phi_one (k : Fin h ⊕ Fin h →₀ ℕ) : smdPhi k 1 = 1 := by
  unfold smdPhi
  rw [smd_monomial_eval]
  refine Finset.prod_eq_one fun v _ => ?_
  cases v with
  | inl j => simp [smdVar]
  | inr j => simp [smdVar]

theorem smd_phi_norm (k : Fin h ⊕ Fin h →₀ ℕ) {α : ℂ} (hα : ‖α‖ = 1) : ‖smdPhi k α‖ = 1 := by
  unfold smdPhi
  rw [smd_monomial_eval, Complex.norm_prod]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [norm_pow]
  cases v with
  | inl j => simp [smdVar, hα]
  | inr j => simp [smdVar, hα]

/-- `smdPhi k ∘ g` is strongly `q`-multiplicative. -/
theorem smd_phi_sqm (k : Fin h ⊕ Fin h →₀ ℕ) {q : ℕ} {g : ℕ → ℂ}
    (hsm : StronglyQMultiplicative q g) : StronglyQMultiplicative q (fun n => smdPhi k (g n)) := by
  intro n d hd
  simp only [hsm n d hd, smd_phi_mul]

end Monomial

end GelfondSarnak.AutomaticOrbits
