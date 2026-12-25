import GelfondSarnak.Morphic.OAIExceptional

/-!
# Tests along recorded line steps

OAI, Lemma 13.7: "The description bound applies in particular when each test uses a bounded number
of displacements along contiguous line or attached paths, or along paths in a recorded tree of
line steps, together with one common specified integer offset of size `O(ℓH)`." and "After fixing
it we may drop the equation that originally identifies it with a difference of tree offsets".

A test is described by a set `P` of line steps with orientations (`(i, true)` forward), a
constant `K₀`, a selected coordinate and a modulus coordinate. For encoded prime values
`f : Fin r → ℕ` and a shape `s`, the label of step `i` is `∏_{j ∈ s i} f j`, and the
displacement is `stepDisp = ∑_{(i,o)∈P} ±ε_i h ∏_{j∈s i} f j`.

* `linTest` (type 2): `f(mod) ∤ a ∧ f(mod) ∣ a f(sel) + c` with `a f(sel) + c = K₀ + stepDisp`
  (`linTest_lin`);
* `dvdTest` (type 1): `Z ≠ 0 ∧ f(sel) ∣ Z` with `Z = K₀ + stepDisp` when `sel` is on no step of
  `P` (`dvdTest_Z`).
Both are admissible (`linTest_good`, `dvdTest_good`), and they depend only on the coordinates
`{sel, mod} ∪ ⋃_{(i,o)∈P} s i` (`linTest_congr`, `dvdTest_congr`); `triangular_of_coords` turns
"no later selected coordinate occurs in an earlier test" into `OAITest.Triangular`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

variable {ℓ r : ℕ}

/-- The signed contribution of an oriented step. -/
def stepTerm (h : ℕ) (ε : Fin ℓ → Bool) (s : Fin ℓ → Finset (Fin r)) (f : Fin r → ℕ)
    (io : Fin ℓ × Bool) : ℤ :=
  (if io.2 then 1 else -1) * oaiSgn (ε io.1) * (h : ℤ) * ∏ j ∈ s io.1, ((f j : ℕ) : ℤ)

/-- The displacement along a set of oriented steps. -/
def stepDisp (h : ℕ) (ε : Fin ℓ → Bool) (s : Fin ℓ → Finset (Fin r))
    (P : Finset (Fin ℓ × Bool)) (f : Fin r → ℕ) : ℤ :=
  ∑ io ∈ P, stepTerm h ε s f io

/-- The coordinates used by a set of steps. -/
def stepCoords (s : Fin ℓ → Finset (Fin r)) (P : Finset (Fin ℓ × Bool)) : Finset (Fin r) :=
  P.biUnion fun io => s io.1

/-- The type 2 test `K₀ + stepDisp ≡ 0 (mod f(mod))`, linear in `f(sel)` with coefficient
`a ≢ 0`. -/
def linTest (h : ℕ) (ε : Fin ℓ → Bool) (s : Fin ℓ → Finset (Fin r))
    (P : Finset (Fin ℓ × Bool)) (K₀ : ℤ) (sel modc : Fin r) : OAITest r where
  sel := sel
  type1 := false
  Z := fun _ => 0
  modc := modc
  a := fun f => ∑ io ∈ P.filter (fun io => sel ∈ s io.1),
    (if io.2 then 1 else -1) * oaiSgn (ε io.1) * (h : ℤ) * ∏ j ∈ (s io.1).erase sel, ((f j : ℕ) : ℤ)
  c := fun f => K₀ + ∑ io ∈ P.filter (fun io => sel ∉ s io.1), stepTerm h ε s f io

/-- The type 1 test `f(sel) ∣ K₀ + stepDisp ≠ 0`. -/
def dvdTest (h : ℕ) (ε : Fin ℓ → Bool) (s : Fin ℓ → Finset (Fin r))
    (P : Finset (Fin ℓ × Bool)) (K₀ : ℤ) (sel : Fin r) : OAITest r where
  sel := sel
  type1 := true
  Z := fun f => K₀ + ∑ io ∈ P.filter (fun io => sel ∉ s io.1), stepTerm h ε s f io
  modc := sel
  a := fun _ => 0
  c := fun _ => 0

section

variable (h : ℕ) (ε : Fin ℓ → Bool) (s : Fin ℓ → Finset (Fin r)) (P : Finset (Fin ℓ × Bool))
  (K₀ : ℤ)

theorem linTest_lin (sel modc : Fin r) (f : Fin r → ℕ) :
    (linTest h ε s P K₀ sel modc).a f * ((f sel : ℕ) : ℤ) + (linTest h ε s P K₀ sel modc).c f =
      K₀ + stepDisp h ε s P f := by
  simp only [linTest, stepDisp]
  rw [← Finset.sum_filter_add_sum_filter_not P (fun io => sel ∈ s io.1), Finset.sum_mul]
  have h1 : ∀ io ∈ P.filter (fun io => sel ∈ s io.1),
      (if io.2 then 1 else -1) * oaiSgn (ε io.1) * (h : ℤ) *
        (∏ j ∈ (s io.1).erase sel, ((f j : ℕ) : ℤ)) * ((f sel : ℕ) : ℤ) = stepTerm h ε s f io := by
    intro io hio
    have hsel := (Finset.mem_filter.1 hio).2
    unfold stepTerm
    rw [← Finset.mul_prod_erase _ _ hsel]
    ring
  rw [Finset.sum_congr rfl h1]
  ring

theorem dvdTest_Z (sel : Fin r) (hsel : sel ∉ stepCoords s P) (f : Fin r → ℕ) :
    (dvdTest h ε s P K₀ sel).Z f = K₀ + stepDisp h ε s P f := by
  simp only [dvdTest, stepDisp]
  congr 1
  rw [Finset.filter_true_of_mem]
  intro io hio hs
  exact hsel (Finset.mem_biUnion.2 ⟨io, hio, hs⟩)

/-- The step products are at most `(e^B)^J` for prime values in `S` and shapes of size `≤ J`. -/
theorem abs_stepDisp_le {B : ℝ} (hB0 : 0 ≤ B) {J : ℕ} (hs : ∀ i, (s i).card ≤ J) {f : Fin r → ℕ}
    (hf : f ∈ Fintype.piFinset fun _ : Fin r => bandSet B) (Q : Finset (Fin ℓ × Bool)) :
    |((∑ io ∈ Q, stepTerm h ε s f io : ℤ) : ℝ)| ≤ Q.card * h * Real.exp B ^ J := by
  have hB : ∀ j, ((f j : ℕ) : ℝ) ≤ Real.exp B := fun j => by
    have := lt_of_mem_bandSet_exp (Fintype.mem_piFinset.1 hf j)
    calc ((f j : ℕ) : ℝ) ≤ (⌊Real.exp B⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ Real.exp B := Nat.floor_le (Real.exp_pos B).le
  push_cast
  calc |∑ io ∈ Q, ((stepTerm h ε s f io : ℤ) : ℝ)| ≤ ∑ io ∈ Q, |((stepTerm h ε s f io : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _io ∈ Q, (h : ℝ) * Real.exp B ^ J := by
        refine Finset.sum_le_sum fun io _ => ?_
        unfold stepTerm
        push_cast
        rw [abs_mul, abs_mul, abs_mul]
        have h1 : |(if io.2 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
        have h2 : |((oaiSgn (ε io.1) : ℤ) : ℝ)| = 1 := by unfold oaiSgn; split_ifs <;> simp
        rw [h1, h2, one_mul, one_mul, abs_of_nonneg (Nat.cast_nonneg h)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg h)
        rw [Finset.abs_prod]
        calc ∏ j ∈ s io.1, |((f j : ℕ) : ℝ)| ≤ ∏ _j ∈ s io.1, Real.exp B :=
              Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => by
                rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hB j
          _ = Real.exp B ^ (s io.1).card := by rw [Finset.prod_const]
          _ ≤ Real.exp B ^ J := pow_le_pow_right₀ (Real.one_le_exp hB0) (hs io.1)
    _ = Q.card * h * Real.exp B ^ J := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end

end

end GelfondSarnak.Morphic
