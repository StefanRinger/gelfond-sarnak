import GelfondSarnak.ArithmeticTools.TwoSlopesScalarPair
import GelfondSarnak.ArithmeticTools.TwoSlopesGapMesh
import GelfondSarnak.Carry.GoodBlocks

/-!
# The parameters of the scalar block gap

Paper, proof of Lemma `b:two-slopes`, scalar case: "Use no reset tests, retaining the same
safety margins, and take `G` trivial for planning the number of families and word lengths."

With the block length `b = ℓ + (c + 3) + R` the scalar carry family works for every good block:

* the margin of a foreign label of slope `c` holds for every residue choice `k` once its offset
  digit avoids the bad set `{D : D mod q^ℓ < X ∨ q^ℓ ≤ D mod q^ℓ + c + λ}` (proportion at most
  `(X + c + λ)/q^ℓ ≤ 1/(8J)`), `X = c(a+3)a`, `λ = X + (a+2)c`;
* the margins of the labels of slope `d` hold for one common `k < c`: each of them excludes at most
  one `k`, and `c > p₀ = J'`;
* the top tests of all labels hold for one common `v < q^R`: each excludes at most one `v`.

The threshold `p₀ = J'` depends only on the number of labels; the weights come after `p₀`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata

/-- The residue count of `card_mod_filter` for an arbitrary presentation of the modulus. -/
theorem card_fin_mod_filter {N Z H : ℕ} (hZ : 0 < Z) (hN : N = Z * H) (p : ℕ → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun d : Fin N => p (d.val % Z)).card =
      H * (Finset.univ.filter fun r : Fin Z => p r.val).card := by
  subst hN
  exact card_mod_filter hZ p

/-- The bad residues of a label of the reference slope: too low or too close to the top. -/
theorem card_scalar_bad_residues (Z X M : ℕ) :
    (Finset.univ.filter fun r : Fin Z => r.val < X ∨ Z ≤ r.val + M).card ≤ X + M := by
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (add_le_add (card_fin_lt_le Z X) (card_fin_tail_le Z M))

/-- Paper, proof of `b:two-slopes`: one residue choice `k < c` passes the margins of all labels
of the other slope, as soon as there are fewer such labels than `c`. -/
theorem exists_scalar_residue {O : Type*} [Fintype O] {Z c d : ℕ} (hZ : 0 < Z) (hc : 0 < c)
    (hcd : Nat.Coprime d c) (B lam : ℕ) (hlam : c * lam + d * c < Z) (hO : Fintype.card O < c)
    (D : O → ℕ) :
    ∃ k, k < c ∧ ∀ o, (D o + d * tsCeil Z c B k) % Z + lam < Z := by
  let bad : O → Finset ℕ := fun o => (Finset.range c).filter (fun k =>
    Z - lam ≤ (D o + d * tsCeil Z c B k) % Z ∧ (D o + d * tsCeil Z c B k) % Z < Z - lam + lam)
  have hbad (o : O) : (bad o).card ≤ 1 := by
    have h := card_residue_interval hZ hc hcd B (D o) (Z - lam) lam
    rwa [Nat.div_eq_of_lt hlam, zero_add] at h
  have hunion : (Finset.univ.biUnion bad).card < (Finset.range c).card := by
    calc (Finset.univ.biUnion bad).card ≤ ∑ o, (bad o).card := Finset.card_biUnion_le
      _ ≤ ∑ _o : O, 1 := Finset.sum_le_sum fun o _ => hbad o
      _ = Fintype.card O := by simp
      _ < c := hO
      _ = (Finset.range c).card := (Finset.card_range c).symm
  obtain ⟨k, hk, hknot⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  refine ⟨k, Finset.mem_range.mp hk, fun o => ?_⟩
  have hko : k ∉ bad o := fun h => hknot (Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, h⟩)
  have hlt := Nat.mod_lt (D o + d * tsCeil Z c B k) hZ
  by_contra hcon
  apply hko
  refine Finset.mem_filter.mpr ⟨hk, by omega, by omega⟩

/-- Paper, proof of `b:two-slopes`: one top choice `v < q^R` passes the top tests of all labels
of slopes prime to `q`, as soon as there are fewer labels than `q^R`. -/
theorem exists_scalar_top {O : Type*} [Fintype O] {Q : ℕ} (hQ : 0 < Q) (e : O → ℕ)
    (he : ∀ o, Nat.Coprime (e o) Q) (H : O → ℕ) (hO : Fintype.card O < Q) :
    ∃ v, v < Q ∧ ∀ o, (H o + e o * v) % Q + 1 < Q := by
  let bad : O → Finset ℕ := fun o => (Finset.range Q).filter (fun v => Q ≤ (H o + e o * v) % Q + 1)
  have hbad (o : O) : (bad o).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    have hxQ := Finset.mem_range.mp hx1
    have hyQ := Finset.mem_range.mp hy1
    have h1 := Nat.mod_lt (H o + e o * x) hQ
    have h2 := Nat.mod_lt (H o + e o * y) hQ
    have hmod : H o + e o * x ≡ H o + e o * y [MOD Q] := by
      unfold Nat.ModEq
      omega
    have hc := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm (he o))
      (Nat.ModEq.add_left_cancel' (H o) hmod)
    unfold Nat.ModEq at hc
    rwa [Nat.mod_eq_of_lt hxQ, Nat.mod_eq_of_lt hyQ] at hc
  have hunion : (Finset.univ.biUnion bad).card < (Finset.range Q).card := by
    calc (Finset.univ.biUnion bad).card ≤ ∑ o, (bad o).card := Finset.card_biUnion_le
      _ ≤ ∑ _o : O, 1 := Finset.sum_le_sum fun o _ => hbad o
      _ = Fintype.card O := by simp
      _ < Q := hO
      _ = (Finset.range Q).card := (Finset.card_range Q).symm
  obtain ⟨v, hv, hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  refine ⟨v, Finset.mem_range.mp hv, fun o => ?_⟩
  have hvo : v ∉ bad o := fun h => hvnot (Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, h⟩)
  by_contra hcon
  exact hvo (Finset.mem_filter.mpr ⟨hv, by omega⟩)

/-- The margin of a label of the reference slope outside its bad set holds for every residue
choice. -/
theorem ts_scalar_margin_of_good {Z X lam c A k h e₀ D : ℕ} (hA : A + X = Z)
    (he₀ : c * e₀ = A + Z * k + h) (hh : h < c) (hX : X ≤ D % Z)
    (hgood : D % Z + (c + lam) < Z) :
    (D + c * e₀) % Z + lam < Z := by
  have hZ : 0 < Z := by omega
  have hD := Nat.div_add_mod D Z
  have hrep : D + c * e₀ = (D % Z - X + h) + Z * (D / Z + k + 1) := by
    rw [he₀]
    have : Z * (D / Z + k + 1) = Z * (D / Z) + Z * k + Z := by ring
    rw [this]
    omega
  rw [hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The phase quotient of the carry family is not one at an active digit. -/
theorem ts_scalar_phase_ne {q a : ℕ} (w : ℕ → ℝ) {j : ℕ} (hj : e (defectIncrement q w j) ≠ 1)
    (θ₀ θ₁ : ℝ) (hθ : θ₁ - θ₀ = (-1 : ℝ) ^ a * defectIncrement q w j) : e θ₁ ≠ e θ₀ := by
  intro heq
  have h1 : e θ₁ = e θ₀ * e ((-1 : ℝ) ^ a * defectIncrement q w j) := by
    rw [← e_add, ← hθ]
    ring_nf
  rw [heq] at h1
  have h2 : e ((-1 : ℝ) ^ a * defectIncrement q w j) = 1 := by
    have hne : e θ₀ ≠ 0 := by
      intro h0
      have := norm_e θ₀
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have := mul_left_cancel₀ hne (h1.symm.trans (mul_one _).symm)
    exact this
  rcases neg_one_pow_eq_or ℝ a with ha | ha
  · rw [ha, one_mul] at h2
    exact hj h2
  · rw [ha, neg_one_mul, e_neg] at h2
    apply hj
    have := congrArg (starRingEnd ℂ) h2
    simpa using this

end GelfondSarnak.ArithmeticTools
