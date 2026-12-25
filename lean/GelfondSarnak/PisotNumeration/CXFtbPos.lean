import GelfondSarnak.PisotNumeration.CXFtbNegFrame

/-!
# The positive half of the projected output (`c:finite-tail`, `c = 1`)

Paper, proof of Theorem `c:full-automata`: "For the positive half the central reset determines
its incoming frame and state for each radix state. The upper word gives its final minimal image
and length modulo `ord(A_{0,+})`; the central cover gives its high value modulo `D₀𝒪`.
Equations (c:high-lift), (c:finite-tail-formula) and (c:quotient-formula) evaluate the projected
transition."

* `cxftb_negTab_zeros`: the negative terminal table ignores the zero map of the positive
  low-first machine (it reads `T` only at the initial state, which ignores leading zeros);
* `cxftb_projAt_reset`: on a positive reset `0^{g₀}z` at `[j, j₀)`, the projected output at a
  padded cut `W` is the orbit value at `V₀·w_W` of `g(V₀, w_W)` at the reset state
  (`Pisot.PisotFrame.orbitAvg_reset`);
* `cxftb_orbitVal_cut`: these orbit values do not depend on the cut
  (`cfOrbT_orbitVal_append_zeros`);
* `cxftbPosFrame_holds : CXFtbPosFrame` (with `cfOrbT_cls_reset` for (c:finite-tail-formula)).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The negative terminal table reads the positive state only at the initial state. -/
theorem cxftb_negTab_congr (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (v : ℕ) {T T' : S → S} (h : T M.initial = T' M.initial) :
    cxftbNegTab FrN rad o v T = cxftbNegTab FrN rad o v T' := by
  unfold cxftbNegTab
  rw [h]

/-- The negative terminal table ignores the zero map of the positive low-first machine. -/
theorem cxftb_negTab_zeros (hM0 : M.step 0 M.initial = M.initial)
    (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v k : ℕ) (X : S → S) :
    cxftbNegTab FrN rad o v ((lowFirst M).run (zeros (Nat.succ_pos _) k) X) =
      cxftbNegTab FrN rad o v X := by
  refine cxftb_negTab_congr FrN rad o v ?_
  rw [lowFirst_run]
  have h0' : M.step ⟨0, Nat.succ_pos _⟩ M.initial = M.initial := hM0
  have hrev : (zeros (Nat.succ_pos ⌊β⌋₊) k).reverse = zeros (Nat.succ_pos _) k := by
    unfold zeros; exact List.reverse_replicate
  rw [hrev, cfOrbT_run_replicate_zero _ M h0' k]

/-- The word of `v` from the reset end `j₀` to the cut `W`. -/
abbrev cxftbUp (β : ℝ) (v j₀ W : ℕ) : List (Dig β) := toLetters β (digitsLF β (v : ℝ) j₀ (W - j₀))

/-- The positive reset state lies in `V₀`. -/
theorem cxftb_posReset_mem (Fr : PisotFrame (lowFirst M) β) {v j : ℕ}
    (hreset : cTermResetAt β (cTermRho Fr) (v : ℝ) j) :
    (lowFirst M).run (toLetters β (digitsLF β (v : ℝ) 0 (j + (cTermRho Fr).length))) id ∈
      Fr.V0 := by
  have h := cfOrbT_run_reset_mem Fr (L := 0) (Nat.zero_le j) hreset
  simpa using h

/-- Paper: c:finite-tail (the reset step, positive half): on a positive reset the projected
output at a padded cut `W` is the orbit value at the terminal image `V₀·w_W` of `g(V₀, w_W)` at
the reset state. -/
theorem cxftb_projAt_reset (hP : IsPisot β) (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S)
    (o : S → ℝ → ℂ) {v j : ℕ} (hreset : cTermResetAt β (cTermRho FrP) (v : ℝ) j) {W : ℕ}
    (hW : topPlace β (v : ℝ) + g0 β ≤ W) (hjW : j + (cTermRho FrP).length + g0 β ≤ W) :
    cxftbProjAt FrP FrN rad o W v =
      FrP.orbitVal ((lowFirst M).image FrP.V0 (cxftbUp β v (j + (cTermRho FrP).length) W))
        (cxftbNegTab FrN rad o v) (FrP.cls FrP.V0 (cxftbUp β v (j + (cTermRho FrP).length) W))
        ⟨_, cxftb_posReset_mem FrP hreset⟩ := by
  have hβ : 1 < β := hP.2.1
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set j₀ := j + (cTermRho FrP).length with hj₀
  have hword := cfOrbT_word_reset FrP (L := 0) (Nat.zero_le j) hreset
  simp only [Nat.sub_zero] at hword
  rw [← hj₀] at hword
  have hsplit : cxftbPosLF β v W =
      (toLetters β (digitsLF β (v : ℝ) 0 j) ++ toLetters β (List.replicate (g0 β) 0)) ++ FrP.z ++
        cxftbUp β v j₀ W := by
    unfold cxftbPosLF cxftbUp
    have e : digitsLF β (v : ℝ) 0 W = digitsLF β (v : ℝ) 0 j₀ ++ digitsLF β (v : ℝ) j₀ (W - j₀) := by
      have h := digitsLF_add (β := β) (v : ℝ) 0 j₀ (W - j₀)
      rw [zero_add, show j₀ + (W - j₀) = W by omega] at h
      exact h
    rw [e, toLetters_append, hword]
  have hlegal : LegalLF β (cxftbPosLF β v W) := cfOrbT_legalLF_digitsLF hβ hx 0 W (by omega)
  have hpad : Padded β (cxftbUp β v j₀ W) := cfOrbT_padded_digitsLF hβ _ (by omega) (by omega)
  unfold cxftbProjAt
  rw [hsplit, FrP.orbitAvg_reset hP (hsplit ▸ hlegal) hpad]
  congr 1
  apply Subtype.ext
  simp only
  rw [hword]

/-- The orbit values on a positive reset do not depend on the padded cut. -/
theorem cxftb_orbitVal_cut (hP : IsPisot β) (hM0 : M.step 0 M.initial = M.initial)
    (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) {v j₀ C W : ℕ}
    (hC : topPlace β (v : ℝ) + g0 β ≤ C) (hjC : j₀ + g0 β ≤ C) (hCW : C ≤ W) (y : FrP.V0) :
    FrP.orbitVal ((lowFirst M).image FrP.V0 (cxftbUp β v j₀ W)) (cxftbNegTab FrN rad o v)
        (FrP.cls FrP.V0 (cxftbUp β v j₀ W)) y =
      FrP.orbitVal ((lowFirst M).image FrP.V0 (cxftbUp β v j₀ C)) (cxftbNegTab FrN rad o v)
        (FrP.cls FrP.V0 (cxftbUp β v j₀ C)) y := by
  have hβ : 1 < β := hP.2.1
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hW : cxftbUp β v j₀ W = cxftbUp β v j₀ C ++ zeros (Nat.succ_pos _) (W - C) := by
    unfold cxftbUp
    rw [show W - j₀ = (C - j₀) + (W - C) by omega, digitsLF_add, toLetters_append,
      show j₀ + (C - j₀) = C by omega,
      cfOrbT_toLetters_digitsLF_zero hβ (v : ℝ) (m := C) (by omega)]
  have hl : LegalLF β (cxftbUp β v j₀ C) := cfOrbT_legalLF_digitsLF hβ hx j₀ (C - j₀) (by omega)
  have hp : Padded β (cxftbUp β v j₀ C) := cfOrbT_padded_digitsLF hβ _ (by omega) (by omega)
  rw [hW]
  exact cfOrbT_orbitVal_append_zeros hP (Nat.succ_pos _) FrP (fullLegal_of_padded hP hl hp)
    (W - C) _ (cxftb_negTab_zeros hM0 FrN rad o v (W - C)) y

/-- The projected output does not depend on the padded cut `W` above a positive reset. -/
theorem cxftb_projAt_eq_proj (hP : IsPisot β) (hM0 : M.step 0 M.initial = M.initial)
    (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) {v j : ℕ}
    (hreset : cTermResetAt β (cTermRho FrP) (v : ℝ) j)
    (htp : j + (cTermRho FrP).length + g0 β ≤ topPlace β (v : ℝ)) {W : ℕ}
    (hW : cxftbCut β S v ≤ W) :
    cxftbProjAt FrP FrN rad o W v = cxftbProj FrP FrN rad o v := by
  have hcut : topPlace β (v : ℝ) + g0 β ≤ cxftbCut β S v := by unfold cxftbCut; omega
  unfold cxftbProj
  rw [cxftb_projAt_reset hP FrP FrN rad o hreset (hcut.trans hW) (by omega),
    cxftb_projAt_reset hP FrP FrN rad o hreset hcut (by omega)]
  exact cxftb_orbitVal_cut hP hM0 FrP FrN rad o hcut (by omega) hW _

/-- Paper: c:full-automata (positive half) with Lemma `c:finite-tail` for `c = 1`. -/
theorem cxftbPosFrame_holds : CXFtbPosFrame := by
  intro hWF β _ hP S _ _ M hM0 FrP FrN rad o v j hreset htp
  refine ⟨cxftb_posReset_mem FrP hreset, fun W hW l hl => ?_⟩
  have hcut : topPlace β (v : ℝ) + g0 β + 1 ≤ cxftbCut β S v := by
    unfold cxftbCut
    have : 0 < Fintype.card (S → S) := Fintype.card_pos_iff.mpr ⟨id⟩
    omega
  have hP1 := cxftb_projAt_eq_proj hP hM0 FrP FrN rad o hreset htp hW
  refine ⟨hP1, ?_⟩
  rw [← hP1, cxftb_projAt_reset hP FrP FrN rad o hreset (by omega) (by omega),
    cfOrbT_cls_reset hWF hP FrP (Nat.cast_nonneg v) hl htp (by omega)]

end GelfondSarnak.PisotNumeration
