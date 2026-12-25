import GelfondSarnak.Automata.SlopeIsolation

/-!
# Templates of the comparison families (two slopes)

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraphs "Control words with assigned
residue" and "Comparison families": the controls of a family receive appended identity loops so
that both control values are `≡ k (mod c)`; the lower data are `A = Z x_{n'-|S|}`,
`P_i = 1_{i∈S} Z t` (edge families) and `A = Z - aP + 4C_0`, `P_i = P` (carry families).

* `ResetFrame.residueIndex`: the choice of the switched super-blocks for a residue;
* `SlopeFamily.ofHead`: a family from two heads, its lower data and the residue `k`;
* `image_low_error`: the floor and carry error of an edge family is at most `5(c+1)` (`a = 2`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S} (F : ResetFrame M)

/-- The number of switched super-blocks realizing the residue `k` after `head`. -/
def residueIndex (hq : 2 ≤ q) (c : ℕ) (head : List (Fin q)) (k : ℕ) : ℕ :=
  if h : ∃ s, s < c ∧ lsdWordValue (head ++ F.residueWord hq c s) % c = k % c then
    Classical.choose h else 0

theorem residueIndex_le (hq : 2 ≤ q) (c : ℕ) (head : List (Fin q)) (k : ℕ) :
    F.residueIndex hq c head k ≤ c := by
  unfold residueIndex
  split_ifs with h
  · exact (Classical.choose_spec h).1.le
  · exact Nat.zero_le c

theorem residueIndex_spec (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c) (hcq : Nat.Coprime q c)
    (hgap : Nat.Coprime F.residueGap c) (head : List (Fin q)) (k : ℕ) :
    lsdWordValue (head ++ F.residueWord hq c (F.residueIndex hq c head k)) % c = k % c := by
  have h := F.exists_residueWord hq hc hcq hgap head k
  unfold residueIndex
  rw [dif_pos h]
  exact (Classical.choose_spec h).2

end ResetFrame

namespace SlopeFamily

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S}

/-- The family with heads `head s`, appended residue loops for the residue `k`, the lower point
`A` and the increments `inc`. -/
def ofHead {a : ℕ} (F : ResetFrame M) (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c) (ell hlen : ℕ)
    (head : Bool → List (Fin q)) (hhead : ∀ s, (head s).length = hlen) (k A : ℕ)
    (inc : Bool → Fin a → ℕ) : SlopeFamily q a where
  ell := ell
  len := hlen + F.residueLength c
  ctrl s := head s ++ F.residueWord hq c (F.residueIndex hq c (head s) k)
  ctrl_length s := by
    rw [List.length_append, hhead s, F.residueWord_length hq hc (F.residueIndex_le hq c _ k)]
  A := A
  inc := inc

theorem ofHead_u_mod {a : ℕ} (F : ResetFrame M) (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c)
    (hcq : Nat.Coprime q c) (hgap : Nat.Coprime F.residueGap c) (ell hlen : ℕ)
    (head : Bool → List (Fin q)) (hhead : ∀ s, (head s).length = hlen) {k : ℕ} (hk : k < c)
    (A : ℕ) (inc : Bool → Fin a → ℕ) (s : Bool) :
    (ofHead F hq hc ell hlen head hhead k A inc).u s % c = k := by
  unfold u
  change lsdWordValue (head s ++ F.residueWord hq c (F.residueIndex hq c (head s) k)) % c = k
  rw [F.residueIndex_spec hq hc hcq hgap (head s) k, Nat.mod_eq_of_lt hk]

theorem ofHead_ctrl {a : ℕ} (F : ResetFrame M) (hq : 2 ≤ q) {c : ℕ} (hc : 1 ≤ c) (ell hlen : ℕ)
    (head : Bool → List (Fin q)) (hhead : ∀ s, (head s).length = hlen) (k A : ℕ)
    (inc : Bool → Fin a → ℕ) (s : Bool) :
    (ofHead F hq hc ell hlen head hhead k A inc).ctrl s =
      head s ++ F.residueWord hq c (F.residueIndex hq c (head s) k) := rfl

end SlopeFamily

/-- Paper: b:two-slopes ("In slope-`c` units the floor and incoming carry error has
absolute value at most `2 C_0`"). For `a = 2`: the reference lower value of an edge family is
within `5(c+1)` of `Z (x_0 + m t)`. -/
theorem image_low_error {c : ℕ} (hc : 1 ≤ c) (Z : ℕ) (x₀ t : ℝ) (hx₀ : 0 ≤ x₀) (ht : 0 ≤ t)
    (A' : ℕ) (hA'lo : ⌊(Z : ℝ) * x₀⌋₊ ≤ A') (hA'hi : A' < ⌊(Z : ℝ) * x₀⌋₊ + c) (m : ℕ) (hm : m ≤ 2)
    (r : ℕ) (hr : r ≤ 4 * c) :
    |((A' + c * (m * (⌊(Z : ℝ) * t⌋₊ / c)) + r : ℕ) : ℝ) - (Z : ℝ) * (x₀ + m * t)| ≤
      5 * ((c : ℝ) + 1) := by
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have hZx : 0 ≤ (Z : ℝ) * x₀ := mul_nonneg hZ0 hx₀
  have hZt : 0 ≤ (Z : ℝ) * t := mul_nonneg hZ0 ht
  have f1 := Nat.floor_le hZx
  have f2 := Nat.lt_floor_add_one ((Z : ℝ) * x₀)
  have g1 := Nat.floor_le hZt
  have g2 := Nat.lt_floor_add_one ((Z : ℝ) * t)
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℕ, F2 = ⌊(Z : ℝ) * t⌋₊ := ⟨_, rfl⟩
  rw [← hF2] at g1 g2 ⊢
  have hd := Nat.div_add_mod F2 c
  have hdm := Nat.mod_lt F2 (show 0 < c by omega)
  have hτlo : c * (F2 / c) ≤ F2 := Nat.mul_div_le F2 c
  have hτhi : F2 < c * (F2 / c) + c := by omega
  have hτlo' : ((c * (F2 / c) : ℕ) : ℝ) ≤ F2 := by exact_mod_cast hτlo
  have hτhi' : (F2 : ℝ) < ((c * (F2 / c) : ℕ) : ℝ) + c := by exact_mod_cast hτhi
  have hA1 : ((⌊(Z : ℝ) * x₀⌋₊ : ℕ) : ℝ) ≤ A' := by exact_mod_cast hA'lo
  have hA2 : (A' : ℝ) < ((⌊(Z : ℝ) * x₀⌋₊ : ℕ) : ℝ) + c := by exact_mod_cast hA'hi
  have hr' : (r : ℝ) ≤ 4 * c := by exact_mod_cast hr
  have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hval : ((A' + c * (m * (F2 / c)) + r : ℕ) : ℝ) = A' + m * ((c * (F2 / c) : ℕ) : ℝ) + r := by
    push_cast
    ring
  rw [hval, abs_le]
  have e1 : (m : ℝ) * ((c * (F2 / c) : ℕ) : ℝ) ≤ m * ((Z : ℝ) * t) :=
    mul_le_mul_of_nonneg_left (hτlo'.trans g1) hm0
  have e2 : (m : ℝ) * ((Z : ℝ) * t - 1 - c) ≤ m * ((c * (F2 / c) : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  have e3 : (m : ℝ) * (1 + c) ≤ 2 * (1 + c) :=
    mul_le_mul_of_nonneg_right hm' (by positivity)
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  constructor
  · nlinarith
  · nlinarith

end

end GelfondSarnak.Automata
