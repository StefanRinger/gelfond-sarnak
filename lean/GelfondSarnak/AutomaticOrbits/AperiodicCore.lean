import GelfondSarnak.AutomaticOrbits.AperiodicStatements
import GelfondSarnak.AutomaticOrbits.OrbitCylAut

/-!
# The cylinder claim from single products

Paper: proof of `b:aperiodic-orbit` ("The cylinder is a finite linear combination of products
of one fixed automatic output per class: expand on the finite set of length-`H` words and read the
fixed consecutive positions by the simultaneous addition construction in the proof of Theorem
`thm:automatic-prime`").

* `aperCylOut`, `aper_cyl_lsdOutput`: the simultaneous addition automaton of `CylAut.cylMachine`,
  `AutomaticOrbits/OrbitCylAut.lean` with an output row in an arbitrary type (after
  `CylAut.cylMachine_lsdOutput`, which has scalar outputs).
* `aper_cyl_zero`: these output rows are invariant under a zero step at every state.
* `aperCore_of_product : AperProductStatement → AperCoreStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open CylAut

section CylOut

variable {q : ℕ} {S : Type}

/-- The output row of the simultaneous addition automaton for a window function `Ψ` of the
outputs `o` (finish the carries, then apply `Ψ`). -/
def aperCylOut (M : Automaton q S) (hq : 2 ≤ q) {α : Type} (o : S → α) {h : ℕ}
    (Ψ : (Fin h → α) → ℂ) (x : Fin h → S × Fin h) : ℂ :=
  Ψ fun j => o (M.run (lsdDigits hq (x j).2.val) (x j).1)

/-- Paper: proof of `thm:automatic-prime` (cylinder sequences are automatic), with outputs in
an arbitrary type. After `CylAut.cylMachine_lsdOutput`. -/
theorem aper_cyl_lsdOutput (M : Automaton q S) (hq : 2 ≤ q) {α : Type} (o : S → α)
    (hzero : ∀ s : S, o (M.step ⟨0, by omega⟩ s) = o s) {h : ℕ} (Ψ : (Fin h → α) → ℂ)
    (v : ℕ) :
    (cylMachine M hq h).lsdOutput hq (aperCylOut M hq o Ψ) v =
      Ψ (fun j => M.lsdOutput hq o (v + j)) := by
  have hpad : ∀ w : List (Fin q), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial) := by
    intro w
    rw [M.run_append, M.run_singleton]
    exact hzero _
  unfold Automaton.lsdOutput aperCylOut
  congr 1
  funext j
  rw [cylMachine_run_initial]
  obtain ⟨u, hulen, huval, hstate, hcarry⟩ := adder_run M hq j (lsdDigits hq v)
  rw [hstate, hcarry, ← M.run_append, M.output_eq_lsdOutput_value hq o hpad]
  congr 1
  have key : ∀ n, lsdWordValue (lsdDigits hq n) = n := lsdDigits_value hq
  rw [lsdWordValue_append, huval, hulen]
  simp only [key]
  exact Nat.mod_add_div _ _

/-- The output rows `aperCylOut` are invariant under a zero step at every state. -/
theorem aper_cyl_zero (M : Automaton q S) (hq : 2 ≤ q) {α : Type} (o : S → α)
    (hzero : ∀ s : S, o (M.step ⟨0, by omega⟩ s) = o s) {h : ℕ} (Ψ : (Fin h → α) → ℂ)
    (x : Fin h → S × Fin h) :
    aperCylOut M hq o Ψ ((cylMachine M hq h).step ⟨0, by omega⟩ x) = aperCylOut M hq o Ψ x := by
  unfold aperCylOut
  congr 1
  funext j
  show o (M.run (lsdDigits hq (adderStep M hq j ⟨0, by omega⟩ (x j)).2.val)
    (adderStep M hq j ⟨0, by omega⟩ (x j)).1) = o (M.run (lsdDigits hq (x j).2.val) (x j).1)
  rw [adderStep_fst, adderStep_snd_val]
  have hc := (x j).2.isLt
  set c := ((x j).2 : ℕ) with hcdef
  have hmin : min ((0 + c) / q) (h - 1) = c / q := by
    rw [zero_add, min_eq_left]
    have : c / q ≤ c := Nat.div_le_self c q
    omega
  rw [hmin]
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · have e1 : (⟨(0 + c) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [h0])
    rw [e1, h0, Nat.zero_div, lsdDigits_zero, Automaton.run_nil, Automaton.run_nil]
    exact hzero _
  · rw [NormalForm.lsdDigits_of_ne_zero hq (show c ≠ 0 by omega), Automaton.run_cons]
    congr 3
    exact Fin.ext (by simp)

end CylOut

/-- Paper: proof of `b:aperiodic-orbit`, the cylinder claim for the classes from the claim for
single products ("expand on the finite set of length-`H` words"). -/
theorem aperCore_of_product (hprod : AperProductStatement) : AperCoreStatement := by
  intro t t' Q hQ hind S _ _ M o hzero P hP hdeg hPn u hu hap H G hG Cb hCb ε hε
  -- the finite set of joint windows
  set K : ℕ := Fintype.card (∀ c, Fin H → Set.range (o c)) with hK
  have hKpos : (0 : ℝ) < K + 1 := by positivity
  -- the window indicators as automatic outputs
  let Ψ : (∀ c, Fin H → Set.range (o c)) → ∀ c, (Fin H → (Fin t → ℂ)) → ℂ := fun w c Z =>
    if Z = fun j => ((w c j : Set.range (o c)) : Fin t → ℂ) then 1 else 0
  let o' : (∀ c, Fin H → Set.range (o c)) → ∀ c, (Fin H → S c × Fin H) → ℂ := fun w c =>
    aperCylOut (M c) (hQ c) (o c) (Ψ w c)
  have hb' : ∀ w c x, ‖o' w c x‖ ≤ 1 := by
    intro w c x
    simp only [o', aperCylOut, Ψ]
    split_ifs <;> simp
  have hz' : ∀ w c x, o' w c ((cylMachine (M c) (hQ c) H).step ⟨0, by have := hQ c; omega⟩ x) =
      o' w c x := fun w c x => aper_cyl_zero (M c) (hQ c) (o c) (hzero c) (Ψ w c) x
  have hX := fun w => hprod t' Q hQ hind (fun c => Fin H → S c × Fin H)
    (fun c => cylMachine (M c) (hQ c) H) (o' w) (hb' w) (hz' w) P hP hdeg hPn u hu hap Cb hCb
    (ε / (K + 1)) (by positivity)
  choose X₀ hX₀ using hX
  refine ⟨∑ w, |X₀ w|, fun X hX b hb m₁ m₂ hm₁ hm₂ => ?_⟩
  -- the expansion at each `n`
  have hexp : ∀ n : ℕ, G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j)) =
      ∑ w, G (fun c j => ((w c j : Set.range (o c)) : Fin t → ℂ)) *
        ∏ c, (cylMachine (M c) (hQ c) H).lsdOutput (hQ c) (o' w c) ((intEval P n).toNat + b c) := by
    intro n
    set Y : ∀ c, Fin H → Fin t → ℂ :=
      fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j) with hY
    have hYmem : ∀ c j, Y c j ∈ Set.range (o c) := fun c j => ⟨_, rfl⟩
    set w₀ : ∀ c, Fin H → Set.range (o c) := fun c j => ⟨Y c j, hYmem c j⟩ with hw₀
    have hterm : ∀ w, ∏ c, (cylMachine (M c) (hQ c) H).lsdOutput (hQ c) (o' w c)
        ((intEval P n).toNat + b c) = if w = w₀ then 1 else 0 := by
      intro w
      have h1 : ∀ c, (cylMachine (M c) (hQ c) H).lsdOutput (hQ c) (o' w c)
          ((intEval P n).toNat + b c) =
          if Y c = (fun j => ((w c j : Set.range (o c)) : Fin t → ℂ)) then 1 else 0 := by
        intro c
        simp only [o']
        rw [aper_cyl_lsdOutput (M c) (hQ c) (o c) (hzero c) (Ψ w c)]
      simp_rw [h1]
      rw [Finset.prod_boole]
      congr 1
      apply propext
      constructor
      · intro hall
        funext c j
        apply Subtype.ext
        have := congrFun (hall c (Finset.mem_univ c)) j
        simp only [hw₀]
        exact this.symm
      · intro hw c _
        rw [hw]
    simp_rw [hterm, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ w₀]
    simp only [Finset.mem_univ, if_true, hw₀]
  have hsum : ∑ n ∈ Finset.Icc m₁ m₂, u n *
        G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j)) =
      ∑ w, G (fun c j => ((w c j : Set.range (o c)) : Fin t → ℂ)) *
        ∑ n ∈ Finset.Icc m₁ m₂, u n * ∏ c, (cylMachine (M c) (hQ c) H).lsdOutput (hQ c)
          (o' w c) ((intEval P n).toNat + b c) := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsum]
  have hbound : ∀ w, ‖G (fun c j => ((w c j : Set.range (o c)) : Fin t → ℂ)) *
      ∑ n ∈ Finset.Icc m₁ m₂, u n * ∏ c, (cylMachine (M c) (hQ c) H).lsdOutput (hQ c)
        (o' w c) ((intEval P n).toNat + b c)‖ ≤ ε / (K + 1) * X := by
    intro w
    have hXw : X₀ w ≤ X := by
      have : X₀ w ≤ ∑ w, |X₀ w| :=
        (le_abs_self _).trans (Finset.single_le_sum (fun w _ => abs_nonneg (X₀ w))
          (Finset.mem_univ w))
      linarith
    rw [norm_mul]
    calc _ ≤ 1 * (ε / (K + 1) * X) :=
          mul_le_mul (hG _) (hX₀ w X hXw b hb m₁ m₂ hm₁ hm₂) (norm_nonneg _) zero_le_one
      _ = ε / (K + 1) * X := one_mul _
  have hX0 : 0 ≤ X := by
    have := hm₂
    exact le_trans (Nat.cast_nonneg _) this
  calc _ ≤ ∑ w : (∀ c, Fin H → Set.range (o c)), ε / (K + 1) * X :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => hbound w)
    _ = K * (ε / (K + 1) * X) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ε * X := by
        have : (K : ℝ) * (ε / (K + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hKpos]; nlinarith
        nlinarith

end GelfondSarnak.AutomaticOrbits
